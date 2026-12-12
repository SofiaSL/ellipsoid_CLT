import Mathlib
import Ellipsoid.Library.graph.offdiag.lift

/-! # Rotation invariance of a pair of independent standard Gaussian vectors -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EllipsoidFitting.Roadmap

/-- The rotation of the doubled coordinate space. -/
noncomputable def rotLin (n : ℕ) (a b : ℝ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) where
  toFun z := WithLp.toLp 2 (fun j => match j with
    | Sum.inl i => a * z (Sum.inl i) + b * z (Sum.inr i)
    | Sum.inr i => b * z (Sum.inl i) - a * z (Sum.inr i))
  map_add' x y := by ext j; rcases j with i | i <;> simp <;> ring
  map_smul' c x := by ext j; rcases j with i | i <;> simp <;> ring

theorem rotLin_rotLin (n : ℕ) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    rotLin n a b (rotLin n a b z) = z := by
  ext j; rcases j with i | i
  · simp [rotLin]; linear_combination (z (Sum.inl i)) * h
  · simp [rotLin]; linear_combination (z (Sum.inr i)) * h

theorem norm_rotLin (n : ℕ) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖rotLin n a b z‖ = ‖z‖ := by
  have key : ‖rotLin n a b z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [rotLin, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination ((z (Sum.inl i)) ^ 2 + (z (Sum.inr i)) ^ 2) * h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key

noncomputable def rotIso (n : ℕ) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  LinearIsometryEquiv.ofSurjective
    { rotLin n a b with norm_map' := norm_rotLin n a b h }
    (fun y => ⟨rotLin n a b y, rotLin_rotLin n a b h y⟩)

/-- The pair map `(x, y) ↦ (a x + b y, b x − a y)` on pairs of vectors. -/
def rotPair (n : ℕ) (a b : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (a • p.1 + b • p.2, b • p.1 - a • p.2)

theorem pi_sum_map_rot (n : ℕ) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (Measure.pi fun _ : Fin n ⊕ Fin n => gaussianReal 0 1).map
        (fun z : Fin n ⊕ Fin n → ℝ => fun j => match j with
          | Sum.inl i => a * z (Sum.inl i) + b * z (Sum.inr i)
          | Sum.inr i => b * z (Sum.inl i) - a * z (Sum.inr i)) =
      Measure.pi fun _ : Fin n ⊕ Fin n => gaussianReal 0 1 := by
  set P := Measure.pi fun _ : Fin n ⊕ Fin n => gaussianReal 0 1
  have h1 : P.map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    map_pi_eq_stdGaussian
  have h2 : (stdGaussian (EuclideanSpace ℝ (Fin n ⊕ Fin n))).map (WithLp.ofLp) = P := by
    rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have h3 := stdGaussian_map (rotIso n a b h)
  have e : (fun z : Fin n ⊕ Fin n → ℝ => fun j => match j with
          | Sum.inl i => a * z (Sum.inl i) + b * z (Sum.inr i)
          | Sum.inr i => b * z (Sum.inl i) - a * z (Sum.inr i)) =
      WithLp.ofLp ∘ (rotIso n a b h) ∘ WithLp.toLp 2 := by
    ext z j; rcases j with i | i <;> simp [rotIso, rotLin]
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) (by fun_prop),
    h1, h3, h2]

theorem rotPair_measurePreserving (n : ℕ) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (rotPair n a b) ((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) ((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) := by
  set P := Measure.pi fun _ : Fin n ⊕ Fin n => gaussianReal 0 1
  let R : (Fin n ⊕ Fin n → ℝ) → (Fin n ⊕ Fin n → ℝ) := fun z => fun j => match j with
    | Sum.inl i => a * z (Sum.inl i) + b * z (Sum.inr i)
    | Sum.inr i => b * z (Sum.inl i) - a * z (Sum.inr i)
  have hR : MeasurePreserving R P P := by
    refine ⟨?_, pi_sum_map_rot n a b h⟩
    refine measurable_pi_iff.2 fun j => ?_
    rcases j with i | i <;> simp only [R] <;> fun_prop
  have he : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)) P
      ((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) :=
    measurePreserving_sumPiEquivProdPi (fun _ => gaussianReal 0 1)
  have hs : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).symm
      ((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) P :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ => gaussianReal 0 1)
  have := he.comp (hR.comp hs)
  convert this using 1
  funext p
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp [rotPair, R, MeasurableEquiv.coe_sumPiEquivProdPi, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.sumPiEquivProdPi]

open Real in
/-- The Maurey–Pisier interpolation: `f x − f y` is the integral of the derivative of `f` along
the quarter circle from `y` to `x`. -/
theorem interpolation_identity (n : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 1 f)
    (x y : Fin n → ℝ) :
    f x - f y = ∫ θ in (0 : ℝ)..(π / 2),
      fderiv ℝ f (sin θ • x + cos θ • y) (cos θ • x - sin θ • y) := by
  have hγ : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => sin θ • x + cos θ • y)
      (cos θ • x - sin θ • y) θ := by
    intro θ
    have h1 := (Real.hasDerivAt_sin θ).smul_const x
    have h2 := (Real.hasDerivAt_cos θ).smul_const y
    convert h1.add h2 using 1
    simp [sub_eq_add_neg]
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (π / 2),
      HasDerivAt (fun θ : ℝ => f (sin θ • x + cos θ • y))
        (fderiv ℝ f (sin θ • x + cos θ • y) (cos θ • x - sin θ • y)) θ := by
    intro θ _
    exact (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt θ (hγ θ)
  have hcont : Continuous fun θ : ℝ =>
      fderiv ℝ f (sin θ • x + cos θ • y) (cos θ • x - sin θ • y) := by
    have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
    have : Continuous fun θ : ℝ => sin θ • x + cos θ • y := by fun_prop
    exact (hc.comp this).clm_apply (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  simp

theorem integral_exp_linear (n : ℕ) (c : Fin n → ℝ) :
    ∫ y, Real.exp (∑ i, c i * y i) ∂Graph.GaussianQuadratic.standardGaussian n = Real.exp ((∑ i, c i ^ 2) / 2) := by
  have h1 : ∀ y : Fin n → ℝ, Real.exp (∑ i, c i * y i) = ∏ i, Real.exp (c i * y i) := fun y =>
    Real.exp_sum _ _
  simp_rw [h1]
  unfold Graph.GaussianQuadratic.standardGaussian
  rw [integral_fintype_prod_eq_prod (fun i (t : ℝ) => Real.exp (c i * t))]
  have h2 : ∀ i, ∫ t, Real.exp (c i * t) ∂gaussianReal 0 1 = Real.exp (c i ^ 2 / 2) := by
    intro i
    have := mgf_id_gaussianReal (μ := 0) (v := 1)
    have h := congrFun this (c i)
    simp only [mgf, id] at h
    rw [show (fun t : ℝ => Real.exp (c i * t)) = fun t => Real.exp (c i * t) from rfl]
    simpa [mul_comm] using h
  simp_rw [h2]
  rw [← Real.exp_sum, Finset.sum_div]

theorem clm_eq_sum (n : ℕ) (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    ℓ v = ∑ i, v i * ℓ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ v]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ext j; simp [Pi.single_apply, eq_comm]

/-- A functional bounded by `L` in the Euclidean norm has `∑ c_i² ≤ L²`. -/
theorem sum_sq_le_of_bound (n : ℕ) (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (L : ℝ)
    (hL : ∀ v : Fin n → ℝ, |ℓ v| ≤ L * Real.sqrt (∑ i, v i ^ 2)) :
    ∑ i, ℓ (Pi.single i 1) ^ 2 ≤ L ^ 2 := by
  set c : Fin n → ℝ := fun i => ℓ (Pi.single i 1)
  have hlin : ∀ v : Fin n → ℝ, ℓ v = ∑ i, v i * c i := by
    intro v
    exact clm_eq_sum n ℓ v
  set S := ∑ i, c i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h := hL c
  rw [hlin c] at h
  have e : ∑ i, c i * c i = S := by simp [hS, sq]
  rw [e, abs_of_nonneg hS0] at h
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hr := Real.sqrt_pos.2 hpos
    have hsq := Real.sq_sqrt hS0
    have hc : ∑ i, c i ^ 2 = S := rfl
    have : Real.sqrt S ≤ L := by
      by_contra hlt
      push Not at hlt
      nlinarith [hsq]
    nlinarith [hsq]

theorem integral_exp_clm (n : ℕ) (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (L μ : ℝ)
    (hL : ∀ v : Fin n → ℝ, |ℓ v| ≤ L * Real.sqrt (∑ i, v i ^ 2)) :
    ∫ y, Real.exp (μ * ℓ y) ∂Graph.GaussianQuadratic.standardGaussian n ≤ Real.exp (μ ^ 2 * L ^ 2 / 2) := by
  set c : Fin n → ℝ := fun i => ℓ (Pi.single i 1)
  have hlin : ∀ v : Fin n → ℝ, ℓ v = ∑ i, v i * c i := by
    intro v
    exact clm_eq_sum n ℓ v
  have h1 : ∀ y, μ * ℓ y = ∑ i, (μ * c i) * y i := by
    intro y; rw [hlin, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h1]
  rw [integral_exp_linear]
  apply Real.exp_le_exp.2
  have := sum_sq_le_of_bound n ℓ L hL
  have e : ∑ i, (μ * c i) ^ 2 = μ ^ 2 * ∑ i, c i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have : μ ^ 2 * ∑ i, c i ^ 2 ≤ μ ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
  linarith

/-- The ℓ¹ norm. -/
def abs1 {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, |x i|

theorem abs1_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ abs1 x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sqrt_sum_sq_le_abs1 {n : ℕ} (v : Fin n → ℝ) : Real.sqrt (∑ i, v i ^ 2) ≤ abs1 v := by
  apply Real.sqrt_le_iff.2
  refine ⟨abs1_nonneg v, ?_⟩
  have : ∑ i, v i ^ 2 = ∑ i, |v i| ^ 2 := by simp
  rw [this]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

theorem abs1_comb_le {n : ℕ} (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : Fin n → ℝ) :
    abs1 (a • x + b • y) ≤ abs1 x + abs1 y := by
  unfold abs1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = |a| * |x i| + |b| * |y i| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |x i| + 1 * |y i| := by gcongr
    _ = _ := by ring

theorem integrable_exp_abs1 (n : ℕ) (c : ℝ) :
    Integrable (fun x : Fin n → ℝ => Real.exp (c * abs1 x)) (Graph.GaussianQuadratic.standardGaussian n) := by
  have hint : ∀ i : Fin n, Integrable (fun t : ℝ => Real.exp (c * t) + Real.exp (-c * t))
      (gaussianReal 0 1) := fun _ =>
    (integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))
  have hprod : Integrable (fun x : Fin n → ℝ => ∏ i, (Real.exp (c * x i) + Real.exp (-c * x i)))
      (Graph.GaussianQuadratic.standardGaussian n) :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) => Real.exp (c * t) + Real.exp (-c * t))
      (μ := fun _ => gaussianReal 0 1) hint
  refine hprod.mono' (Continuous.aestronglyMeasurable (by unfold abs1; fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs1, Finset.mul_sum, Real.exp_sum]
  gcongr with i _
  rcases abs_cases (x i) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; nlinarith [Real.exp_pos (-c * x i)]
  · rw [h]
    have : -c * x i = c * -x i := by ring
    rw [this]; nlinarith [Real.exp_pos (c * x i)]

section bounds
variable {n : ℕ} {f : (Fin n → ℝ) → ℝ} {L : ℝ}

theorem H_bound (hL0 : 0 ≤ L)
    (hL : ∀ z v : Fin n → ℝ, |fderiv ℝ f z v| ≤ L * Real.sqrt (∑ i, v i ^ 2))
    (θ : ℝ) (x y : Fin n → ℝ) :
    |fderiv ℝ f (Real.sin θ • x + Real.cos θ • y) (Real.cos θ • x - Real.sin θ • y)| ≤
      L * (abs1 x + abs1 y) := by
  refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
  refine (sqrt_sum_sq_le_abs1 _).trans ?_
  have := abs1_comb_le (Real.cos θ) (-Real.sin θ) (Real.abs_cos_le_one θ)
    (by simpa using Real.abs_sin_le_one θ) x y
  simpa [sub_eq_add_neg] using this

theorem diff_bound (hf : ContDiff ℝ 1 f) (hL0 : 0 ≤ L)
    (hL : ∀ z v : Fin n → ℝ, |fderiv ℝ f z v| ≤ L * Real.sqrt (∑ i, v i ^ 2))
    (x y : Fin n → ℝ) :
    |f x - f y| ≤ (Real.pi / 2) * (L * (abs1 x + abs1 y)) := by
  rw [interpolation_identity n f hf x y]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi / 2)
    (C := L * (abs1 x + abs1 y))
    (f := fun θ => fderiv ℝ f (Real.sin θ • x + Real.cos θ • y) (Real.cos θ • x - Real.sin θ • y))
    (fun θ _ => by simpa [Real.norm_eq_abs] using H_bound hL0 hL θ x y)
  have hp : |Real.pi / 2 - 0| = Real.pi / 2 := by
    rw [sub_zero]; exact abs_of_pos (by linarith [Real.pi_pos])
  rw [hp, Real.norm_eq_abs] at this
  linarith

end bounds

theorem jensen_interval (h : ℝ → ℝ) (hc : Continuous h) :
    Real.exp ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ) ≤
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (h θ) := by
  have hpi : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hvol : (MeasureTheory.volume (Set.Ioc (0 : ℝ) (Real.pi / 2))).toReal = Real.pi / 2 := by
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hint : ∀ g : ℝ → ℝ, Continuous g → IntegrableOn g (Set.Ioc (0 : ℝ) (Real.pi / 2)) := fun g hg =>
    (hg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have key := ConvexOn.map_set_average_le (μ := MeasureTheory.volume) (s := Set.univ)
    (t := Set.Ioc (0 : ℝ) (Real.pi / 2)) (g := Real.exp) (f := h)
    convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
    (by rw [Ne, Real.volume_Ioc]; simp; linarith) (by simp)
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (hint h hc)
    (hint _ (Real.continuous_exp.comp hc))
  have hvol' : MeasureTheory.volume.real (Set.Ioc (0 : ℝ) (Real.pi / 2)) = Real.pi / 2 := hvol
  simp only [MeasureTheory.setAverage_eq, hvol', smul_eq_mul] at key
  rw [intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le hpi.le]
  have e : (Real.pi / 2)⁻¹ = 2 / Real.pi := by field_simp
  rw [e] at key
  exact key

section mgf
variable {n : ℕ} {f : (Fin n → ℝ) → ℝ} {L : ℝ}

/-- The integrand `Df(x_θ)(x'_θ)` as a function of `(θ, x, y)`. -/
noncomputable def Hfun (f : (Fin n → ℝ) → ℝ) (q : ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) : ℝ :=
  fderiv ℝ f (Real.sin q.1 • q.2.1 + Real.cos q.1 • q.2.2) (Real.cos q.1 • q.2.1 - Real.sin q.1 • q.2.2)

theorem Hfun_continuous (hf : ContDiff ℝ 1 f) : Continuous (Hfun f) := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  unfold Hfun
  exact (hc.comp (by fun_prop)).clm_apply (by fun_prop)

theorem pointwise_jensen (hf : ContDiff ℝ 1 f) (lam : ℝ) (x y : Fin n → ℝ) :
    Real.exp (lam * (f x - f y)) ≤ (2 / Real.pi) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp ((lam * Real.pi / 2) * Hfun f (θ, x, y)) := by
  have hc : Continuous fun θ : ℝ => (lam * Real.pi / 2) * Hfun f (θ, x, y) :=
    continuous_const.mul ((Hfun_continuous hf).comp (by fun_prop))
  have := jensen_interval _ hc
  have e : (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), (lam * Real.pi / 2) * Hfun f (θ, x, y) =
      lam * (f x - f y) := by
    rw [intervalIntegral.integral_const_mul, interpolation_identity n f hf x y]
    unfold Hfun
    have := Real.pi_pos
    field_simp
  rw [e] at this
  exact this

/-- The product dominating function `exp(c(|x|₁+|y|₁))`. -/
noncomputable def Bfun (n : ℕ) (c : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  Real.exp (c * (abs1 p.1 + abs1 p.2))

theorem integrable_Bfun (n : ℕ) (c : ℝ) :
    Integrable (Bfun n c) ((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) := by
  have := (integrable_exp_abs1 n c).mul_prod (integrable_exp_abs1 n c)
  refine this.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Bfun, mul_add, Real.exp_add]

theorem linear_F_integrable (hL0 : 0 ≤ L)
    (hL : ∀ z v : Fin n → ℝ, |fderiv ℝ f z v| ≤ L * Real.sqrt (∑ i, v i ^ 2))
    (hf : ContDiff ℝ 1 f) (μ : ℝ) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => Real.exp (μ * fderiv ℝ f p.1 p.2))
      ((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  refine (integrable_Bfun n (|μ| * L)).mono'
    (Continuous.aestronglyMeasurable (by
      exact Real.continuous_exp.comp (continuous_const.mul ((hc.comp continuous_fst).clm_apply continuous_snd))))
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Bfun]
  apply Real.exp_le_exp.2
  have h1 := (hL p.1 p.2).trans (mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_abs1 p.2) hL0)
  have h2 : μ * fderiv ℝ f p.1 p.2 ≤ |μ| * (L * abs1 p.2) := by
    calc _ ≤ |μ * fderiv ℝ f p.1 p.2| := le_abs_self _
      _ = |μ| * |fderiv ℝ f p.1 p.2| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have := abs1_nonneg p.1
  nlinarith [mul_nonneg (abs_nonneg μ) hL0, mul_nonneg (mul_nonneg (abs_nonneg μ) hL0) this]

theorem inner_bound (hL0 : 0 ≤ L)
    (hL : ∀ z v : Fin n → ℝ, |fderiv ℝ f z v| ≤ L * Real.sqrt (∑ i, v i ^ 2))
    (hf : ContDiff ℝ 1 f) (μ θ : ℝ) :
    ∫ p, Real.exp (μ * Hfun f (θ, p)) ∂((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) ≤
      Real.exp (μ ^ 2 * L ^ 2 / 2) := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  set F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p => Real.exp (μ * fderiv ℝ f p.1 p.2) with hF
  have hFm : Continuous F :=
    Real.continuous_exp.comp (continuous_const.mul ((hc.comp continuous_fst).clm_apply continuous_snd))
  have hmp := rotPair_measurePreserving n (Real.sin θ) (Real.cos θ)
    (by rw [Real.sin_sq_add_cos_sq])
  have e1 : ∫ p, Real.exp (μ * Hfun f (θ, p)) ∂((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) =
      ∫ p, F p ∂((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) := by
    calc _ = ∫ p, F (rotPair n (Real.sin θ) (Real.cos θ) p) ∂((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) := rfl
      _ = ∫ q, F q ∂(Measure.map (rotPair n (Real.sin θ) (Real.cos θ)) ((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n))) :=
        (integral_map hmp.measurable.aemeasurable hFm.aestronglyMeasurable).symm
      _ = _ := by rw [hmp.map_eq]
  rw [e1, integral_prod _ (linear_F_integrable hL0 hL hf μ)]
  have hxint := (linear_F_integrable hL0 hL hf μ).integral_prod_left
  calc ∫ x, ∫ y, F (x, y) ∂Graph.GaussianQuadratic.standardGaussian n ∂Graph.GaussianQuadratic.standardGaussian n ≤ ∫ x, Real.exp (μ ^ 2 * L ^ 2 / 2) ∂Graph.GaussianQuadratic.standardGaussian n :=
        integral_mono hxint (integrable_const _) fun x =>
          integral_exp_clm n (fderiv ℝ f x) L μ (hL x)
    _ = _ := by simp

theorem mgf_pair_bound (hL0 : 0 ≤ L)
    (hL : ∀ z v : Fin n → ℝ, |fderiv ℝ f z v| ≤ L * Real.sqrt (∑ i, v i ^ 2))
    (hf : ContDiff ℝ 1 f) (lam : ℝ) :
    ∫ p, Real.exp (lam * (f p.1 - f p.2)) ∂((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) ≤
      Real.exp (lam ^ 2 * Real.pi ^ 2 * L ^ 2 / 8) := by
  have hpi := Real.pi_pos
  set μ2 := (Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n) with hμ2
  set ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2)) with hν
  have : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; simp [Real.volume_Ioc]⟩
  set m : ℝ := lam * Real.pi / 2 with hm
  set G : ℝ → (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun θ p => Real.exp (m * Hfun f (θ, p)) with hG
  have hHc := Hfun_continuous hf
  have hGc : Continuous (Function.uncurry G) :=
    Real.continuous_exp.comp (continuous_const.mul hHc)
  -- joint integrability
  have hGint : Integrable (Function.uncurry G) (ν.prod μ2) := by
    have hb : Integrable (fun q : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) => (1 : ℝ) * Bfun n (|m| * L) q.2)
        (ν.prod μ2) :=
      (integrable_const (1 : ℝ)).mul_prod (integrable_Bfun n (|m| * L))
    refine hb.mono' hGc.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    show |Real.exp (m * Hfun f q)| ≤ _
    rw [abs_of_pos (Real.exp_pos _), one_mul, Bfun]
    apply Real.exp_le_exp.2
    have h1 := H_bound hL0 hL q.1 q.2.1 q.2.2
    have h2 : m * Hfun f q ≤ |m| * (L * (abs1 q.2.1 + abs1 q.2.2)) :=
      calc _ ≤ |m * Hfun f q| := le_abs_self _
        _ = |m| * |Hfun f q| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    linarith [h2]
  -- left side integrable
  have hLint : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => Real.exp (lam * (f p.1 - f p.2))) μ2 := by
    refine (integrable_Bfun n (|lam| * (Real.pi / 2 * L))).mono'
      (Continuous.aestronglyMeasurable
        (Real.continuous_exp.comp (continuous_const.mul
          ((hf.continuous.comp continuous_fst).sub (hf.continuous.comp continuous_snd)))))
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Bfun]
    apply Real.exp_le_exp.2
    have h1 := diff_bound hf hL0 hL p.1 p.2
    calc lam * (f p.1 - f p.2) ≤ |lam * (f p.1 - f p.2)| := le_abs_self _
      _ = |lam| * |f p.1 - f p.2| := abs_mul _ _
      _ ≤ |lam| * ((Real.pi / 2) * (L * (abs1 p.1 + abs1 p.2))) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = _ := by ring
  have hRint : Integrable (fun p => (2 / Real.pi) * (∫ θ in (0 : ℝ)..(Real.pi / 2), G θ p)) μ2 := by
    have := hGint.integral_prod_right
    simp only [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ Real.pi / 2)]
    exact this.const_mul _
  calc ∫ p, Real.exp (lam * (f p.1 - f p.2)) ∂μ2
      ≤ ∫ p, ((2 / Real.pi) * (∫ θ in (0 : ℝ)..(Real.pi / 2), G θ p)) ∂μ2 :=
        integral_mono hLint hRint fun p => pointwise_jensen hf lam p.1 p.2
    _ = (2 / Real.pi) * ∫ θ, ∫ p, G θ p ∂μ2 ∂ν := by
        rw [integral_const_mul]
        congr 1
        simp only [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ Real.pi / 2)]
        exact (integral_integral_swap hGint).symm
    _ ≤ (2 / Real.pi) * ∫ θ, Real.exp (m ^ 2 * L ^ 2 / 2) ∂ν := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact integral_mono (hGint.integral_prod_left : Integrable (fun θ => ∫ p, G θ p ∂μ2) ν)
          (integrable_const _) fun θ => inner_bound hL0 hL hf m θ
    _ = Real.exp (lam ^ 2 * Real.pi ^ 2 * L ^ 2 / 8) := by
        rw [integral_const, hν, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul, hm]
        have : (2 / Real.pi) * ((Real.pi / 2 - 0) * Real.exp ((lam * Real.pi / 2) ^ 2 * L ^ 2 / 2)) =
            Real.exp ((lam * Real.pi / 2) ^ 2 * L ^ 2 / 2) := by field_simp; ring
        rw [this]; congr 1; ring

theorem f_bound_zero (hf : ContDiff ℝ 1 f) (hL0 : 0 ≤ L)
    (hL : ∀ z v : Fin n → ℝ, |fderiv ℝ f z v| ≤ L * Real.sqrt (∑ i, v i ^ 2))
    (x : Fin n → ℝ) : |f x - f 0| ≤ (Real.pi / 2) * L * abs1 x := by
  have := diff_bound hf hL0 hL x 0
  have h0 : abs1 (0 : Fin n → ℝ) = 0 := by simp [abs1]
  rw [h0] at this; linarith

theorem exp_f_integrable (hf : ContDiff ℝ 1 f) (hL0 : 0 ≤ L)
    (hL : ∀ z v : Fin n → ℝ, |fderiv ℝ f z v| ≤ L * Real.sqrt (∑ i, v i ^ 2)) (c : ℝ) :
    Integrable (fun x => Real.exp (c * f x)) (Graph.GaussianQuadratic.standardGaussian n) := by
  refine ((integrable_exp_abs1 n (|c| * ((Real.pi / 2) * L))).const_mul (Real.exp (c * f 0))).mono'
    (Continuous.aestronglyMeasurable (Real.continuous_exp.comp (continuous_const.mul hf.continuous)))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 := f_bound_zero hf hL0 hL x
  have h2 : c * (f x - f 0) ≤ |c| * ((Real.pi / 2) * L * abs1 x) :=
    calc _ ≤ |c * (f x - f 0)| := le_abs_self _
      _ = |c| * |f x - f 0| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  nlinarith [h2]

theorem f_integrable (hf : ContDiff ℝ 1 f) (hL0 : 0 ≤ L)
    (hL : ∀ z v : Fin n → ℝ, |fderiv ℝ f z v| ≤ L * Real.sqrt (∑ i, v i ^ 2)) :
    Integrable f (Graph.GaussianQuadratic.standardGaussian n) := by
  have hb : Integrable (fun x : Fin n → ℝ => |f 0| + (Real.pi / 2) * L * Real.exp (1 * abs1 x))
      (Graph.GaussianQuadratic.standardGaussian n) :=
    (integrable_const _).add ((integrable_exp_abs1 n 1).const_mul _)
  refine hb.mono' hf.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  have h1 := f_bound_zero hf hL0 hL x
  have h2 : abs1 x ≤ Real.exp (1 * abs1 x) := by
    rw [one_mul]; linarith [Real.add_one_le_exp (abs1 x)]
  have h3 : |f x| ≤ |f 0| + |f x - f 0| := by
    calc |f x| = |f 0 + (f x - f 0)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h4 : 0 ≤ (Real.pi / 2) * L := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h4]

theorem mgf_centered (hf : ContDiff ℝ 1 f) (hL0 : 0 ≤ L)
    (hL : ∀ z v : Fin n → ℝ, |fderiv ℝ f z v| ≤ L * Real.sqrt (∑ i, v i ^ 2)) (lam : ℝ) :
    ∫ x, Real.exp (lam * (f x - ∫ y, f y ∂Graph.GaussianQuadratic.standardGaussian n)) ∂Graph.GaussianQuadratic.standardGaussian n ≤
      Real.exp (lam ^ 2 * Real.pi ^ 2 * L ^ 2 / 8) := by
  set a := ∫ y, f y ∂Graph.GaussianQuadratic.standardGaussian n with ha
  have hpair := mgf_pair_bound hL0 hL hf lam
  have hA := exp_f_integrable hf hL0 hL lam
  have hB := exp_f_integrable hf hL0 hL (-lam)
  -- the pair integral factorizes
  have hint : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => Real.exp (lam * f p.1) * Real.exp (-lam * f p.2))
      ((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) := hA.mul_prod hB
  have hfac : ∫ p, Real.exp (lam * (f p.1 - f p.2)) ∂((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) =
      (∫ x, Real.exp (lam * f x) ∂Graph.GaussianQuadratic.standardGaussian n) * ∫ y, Real.exp (-lam * f y) ∂Graph.GaussianQuadratic.standardGaussian n := by
    have : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => Real.exp (lam * (f p.1 - f p.2))) =
        fun p => Real.exp (lam * f p.1) * Real.exp (-lam * f p.2) := by
      ext p; rw [← Real.exp_add]; ring_nf
    rw [this]
    exact integral_prod_mul (fun x => Real.exp (lam * f x)) (fun y => Real.exp (-lam * f y))
  -- Jensen in y
  have hjen : Real.exp (-lam * a) ≤ ∫ y, Real.exp (-lam * f y) ∂Graph.GaussianQuadratic.standardGaussian n := by
    have hfi := f_integrable hf hL0 hL
    have := ConvexOn.map_integral_le (μ := Graph.GaussianQuadratic.standardGaussian n) (s := Set.univ) (g := Real.exp)
      (f := fun y => -lam * f y) convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (hfi.const_mul (-lam)) hB
    beta_reduce at this
    rw [integral_const_mul] at this
    exact this
  have hA0 : 0 ≤ ∫ x, Real.exp (lam * f x) ∂Graph.GaussianQuadratic.standardGaussian n :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have e : ∫ x, Real.exp (lam * (f x - a)) ∂Graph.GaussianQuadratic.standardGaussian n =
      (∫ x, Real.exp (lam * f x) ∂Graph.GaussianQuadratic.standardGaussian n) * Real.exp (-lam * a) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [← Real.exp_add]; ring_nf
  rw [e]
  calc _ ≤ (∫ x, Real.exp (lam * f x) ∂Graph.GaussianQuadratic.standardGaussian n) * ∫ y, Real.exp (-lam * f y) ∂Graph.GaussianQuadratic.standardGaussian n :=
        mul_le_mul_of_nonneg_left hjen hA0
    _ = _ := hfac.symm
    _ ≤ _ := hpair

/-- **Gaussian concentration for Lipschitz functions** (Maurey–Pisier), with the constant `π²/4`. -/
theorem gaussian_tail_chernoff (hf : ContDiff ℝ 1 f) (hL0 : 0 ≤ L)
    (hL : ∀ z v : Fin n → ℝ, |fderiv ℝ f z v| ≤ L * Real.sqrt (∑ i, v i ^ 2))
    (lam ε : ℝ) (hlam : 0 ≤ lam) :
    (Graph.GaussianQuadratic.standardGaussian n).real {x | ε ≤ f x - ∫ y, f y ∂Graph.GaussianQuadratic.standardGaussian n} ≤
      Real.exp (-lam * ε + lam ^ 2 * Real.pi ^ 2 * L ^ 2 / 8) := by
  have hint : Integrable (fun x => Real.exp (lam * (f x - ∫ y, f y ∂Graph.GaussianQuadratic.standardGaussian n))) (Graph.GaussianQuadratic.standardGaussian n) := by
    have := (exp_f_integrable hf hL0 hL lam).mul_const (Real.exp (-lam * ∫ y, f y ∂Graph.GaussianQuadratic.standardGaussian n))
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [← Real.exp_add]; ring_nf
  have h := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (μ := Graph.GaussianQuadratic.standardGaussian n) (X := fun x => f x - ∫ y, f y ∂Graph.GaussianQuadratic.standardGaussian n) ε hlam hint
  refine h.trans ?_
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left (mgf_centered hf hL0 hL lam) (Real.exp_pos _).le

theorem gaussian_lipschitz_tail (hf : ContDiff ℝ 1 f) (hL : 0 < L)
    (hLf : ∀ z v : Fin n → ℝ, |fderiv ℝ f z v| ≤ L * Real.sqrt (∑ i, v i ^ 2))
    (ε : ℝ) (hε : 0 ≤ ε) :
    (Graph.GaussianQuadratic.standardGaussian n).real {x | ε ≤ f x - ∫ y, f y ∂Graph.GaussianQuadratic.standardGaussian n} ≤
      Real.exp (-2 * ε ^ 2 / (Real.pi ^ 2 * L ^ 2)) := by
  have hpi := Real.pi_pos
  have h := gaussian_tail_chernoff hf hL.le hLf (4 * ε / (Real.pi ^ 2 * L ^ 2)) ε (by positivity)
  refine h.trans (le_of_eq ?_)
  congr 1
  field_simp
  ring

end mgf

section softmax
variable {n N : ℕ} {L : ℝ}

end softmax

section retract
variable {n : ℕ}

section cut
variable {b : ℝ → ℝ} {R C0 : ℝ}

end cut
end retract

theorem pdf_mul_exp (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (x ^ 2 / 4) = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4) * x ^ 2) := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem integrable_exp_quarter : Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have : (fun x : ℝ => (gaussianPDF 0 1 x).toReal • Real.exp (x ^ 2 / 4)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4) * x ^ 2) := by
    ext x
    rw [← pdf_mul_exp, smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  rw [this]
  exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _

theorem integral_exp_quarter : ∫ x : ℝ, Real.exp (x ^ 2 / 4) ∂gaussianReal 0 1 = Real.sqrt 2 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, pdf_mul_exp, integral_const_mul, integral_gaussian]
  have hpi := Real.pi_pos
  have : Real.pi / (1 / 4) = 4 * Real.pi := by field_simp
  rw [this]
  have h2 : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num)]; congr 1
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hpi
  have h3 : 0 < Real.sqrt 2 := by positivity
  have h4 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  linarith

theorem pdf_mul_exp_sq (c x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (c * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2) := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem integrable_exp_sq {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (c * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have : (fun x : ℝ => (gaussianPDF 0 1 x).toReal • Real.exp (c * x ^ 2)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2) := by
    ext x
    rw [← pdf_mul_exp_sq, smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  rw [this]
  exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _

/-- `E exp(c g²) = (1 − 2c)^(−1/2)` for a standard normal `g` and `c < 1/2`. -/
theorem integral_exp_sq {c : ℝ} (hc : c < 1 / 2) :
    ∫ x : ℝ, Real.exp (c * x ^ 2) ∂gaussianReal 0 1 = (Real.sqrt (1 - 2 * c))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, pdf_mul_exp_sq, integral_const_mul]
  have hb : 0 < 1 / 2 - c := by linarith
  rw [integral_gaussian]
  have hpi := Real.pi_pos
  have h1 : Real.pi / (1 / 2 - c) = 2 * Real.pi / (1 - 2 * c) := by
    field_simp
  rw [h1, Real.sqrt_div (by positivity), ← mul_div_assoc]
  have h2 : 0 < Real.sqrt (1 - 2 * c) := Real.sqrt_pos.2 (by linarith)
  have h3 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  field_simp

theorem mgf_chi_centered {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1 / 4) :
    ∫ x : ℝ, Real.exp (l * (x ^ 2 - 1)) ∂gaussianReal 0 1 ≤ Real.exp (4 * l ^ 2) := by
  have e : ∀ x : ℝ, Real.exp (l * (x ^ 2 - 1)) = Real.exp (-l) * Real.exp (l * x ^ 2) := by
    intro x; rw [← Real.exp_add]; ring_nf
  simp_rw [e]
  rw [integral_const_mul, integral_exp_sq (by linarith)]
  have hx : 0 < 1 - 2 * l := by linarith
  have hlog : -(2 * l) - 2 * (2 * l) ^ 2 ≤ Real.log (1 - 2 * l) := by
    have := Real.one_sub_inv_le_log_of_pos hx
    have hinv : (1 - 2 * l)⁻¹ ≤ 1 + 2 * l + 2 * (2 * l) ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hx]
      nlinarith [sq_nonneg l, mul_nonneg h0 h0, mul_nonneg h0 (by linarith : 0 ≤ 1 / 4 - l)]
    linarith
  have hsq : (Real.sqrt (1 - 2 * l))⁻¹ = Real.exp (-(1 / 2 * Real.log (1 - 2 * l))) := by
    rw [Real.exp_neg, show 1 / 2 * Real.log (1 - 2 * l) = Real.log (Real.sqrt (1 - 2 * l)) by
      rw [Real.log_sqrt hx.le]; ring, Real.exp_log (Real.sqrt_pos.2 hx)]
  rw [hsq, ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith

theorem integrable_chi_exp (l : ℝ) (hl : l < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (l * (x ^ 2 - 1))) (gaussianReal 0 1) := by
  have := (integrable_exp_sq hl).const_mul (Real.exp (-l))
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [← Real.exp_add]; ring_nf

theorem chi_sum_mgf {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1 / 4) (m : ℕ) :
    ∫ x : Fin m → ℝ, Real.exp (l * ∑ i, (x i ^ 2 - 1)) ∂Graph.GaussianQuadratic.standardGaussian m ≤ Real.exp (4 * l ^ 2) ^ m := by
  have e : ∀ x : Fin m → ℝ, Real.exp (l * ∑ i, (x i ^ 2 - 1)) = ∏ i, Real.exp (l * (x i ^ 2 - 1)) := by
    intro x; rw [← Real.exp_sum, Finset.mul_sum]
  simp_rw [e]
  unfold Graph.GaussianQuadratic.standardGaussian
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin m) (t : ℝ) => Real.exp (l * (t ^ 2 - 1)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) (mgf_chi_centered h0 h1) m

theorem chi_sum_upper_tail (m : ℕ) (hm : 0 < m) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 2 * m) :
    (Graph.GaussianQuadratic.standardGaussian m).real {x | t ≤ ∑ i, (x i ^ 2 - 1)} ≤ Real.exp (-(t ^ 2 / (16 * m))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set l : ℝ := t / (8 * m) with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 / 4 := by rw [hl, div_le_iff₀ (by positivity)]; linarith
  have hint : Integrable (fun x : Fin m → ℝ => Real.exp (l * ∑ i, (x i ^ 2 - 1))) (Graph.GaussianQuadratic.standardGaussian m) := by
    have e : ∀ x : Fin m → ℝ, Real.exp (l * ∑ i, (x i ^ 2 - 1)) = ∏ i, Real.exp (l * (x i ^ 2 - 1)) := by
      intro x; rw [← Real.exp_sum, Finset.mul_sum]
    simp_rw [e]
    exact Integrable.fintype_prod (f := fun (_ : Fin m) (t : ℝ) => Real.exp (l * (t ^ 2 - 1)))
      (μ := fun _ => gaussianReal 0 1) fun _ => integrable_chi_exp l (by linarith)
  have h := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := Graph.GaussianQuadratic.standardGaussian m)
    (X := fun x : Fin m → ℝ => ∑ i, (x i ^ 2 - 1)) t hl0 hint
  have hmg : ProbabilityTheory.mgf (fun x : Fin m → ℝ => ∑ i, (x i ^ 2 - 1)) (Graph.GaussianQuadratic.standardGaussian m) l ≤
      Real.exp (4 * l ^ 2) ^ m := chi_sum_mgf hl0 hl1 m
  refine h.trans ?_
  calc Real.exp (-l * t) * ProbabilityTheory.mgf (fun x : Fin m → ℝ => ∑ i, (x i ^ 2 - 1)) (Graph.GaussianQuadratic.standardGaussian m) l
      ≤ Real.exp (-l * t) * Real.exp (4 * l ^ 2) ^ m :=
        mul_le_mul_of_nonneg_left hmg (Real.exp_pos _).le
    _ = Real.exp (-(t ^ 2 / (16 * m))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, hl]
        congr 1
        field_simp
        ring

theorem gammaN_eq_map_stdGaussian (d : ℕ) :
    Graph.GaussianQuadratic.standardGaussian d = (stdGaussian (EuclideanSpace ℝ (Fin d))).map WithLp.ofLp := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id.symm

theorem gammaN_map_dot (d : ℕ) (w : Fin d → ℝ) :
    (Graph.GaussianQuadratic.standardGaussian d).map (fun x => ∑ i, w i * x i) = gaussianReal 0 (∑ i, w i ^ 2).toNNReal := by
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ (WithLp.toLp 2 w) with hL
  have hf : (fun x : Fin d → ℝ => ∑ i, w i * x i) ∘ WithLp.ofLp = L := by
    ext z; simp [hL, innerSL_apply_apply, PiLp.inner_apply, mul_comm]
  rw [gammaN_eq_map_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop), hf,
    IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have : ‖L‖ ^ 2 = ∑ i, w i ^ 2 := by
    rw [hL, innerSL_apply_norm, EuclideanSpace.norm_sq_eq]; simp
  rw [this]

section quadform
variable {d : ℕ}

end quadform

section grid
variable {d : ℕ}

end grid

end EllipsoidFitting.Roadmap
