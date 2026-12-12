import Mathlib
import graph.radial.gaussian
import graph.product_gaussian_polynomial_ibp

/-! # Rotation invariance of a pair of independent standard Gaussian vectors

First step toward Lipschitz Gaussian concentration (Maurey–Pisier interpolation): if `X, Y` are
independent standard Gaussian vectors in `ℝⁿ` and `a² + b² = 1`, then `(aX + bY, bX − aY)` has the
same law. Proved from Mathlib's `stdGaussian_map` on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/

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

/-! ## Step 1: the interpolation identity -/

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

/-! ## Step 2c: the exponential moment of a linear functional -/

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

/-! ## Step 2a: domination and integrability -/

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

/-! ## Step 2b: Jensen over the quarter circle -/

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

/-! ## Step 2d: the exponential moment of a pair -/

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

/-! ## Step 3: smooth maximum of finitely many C¹ functions -/

section softmax
variable {n N : ℕ} {L : ℝ}

/-- `(1/β) log ∑ exp(β g_k)`. -/
noncomputable def softmax (β : ℝ) (g : Fin N → (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  (1 / β) * Real.log (∑ k, Real.exp (β * g k z))

theorem softmax_hasFDerivAt [NeZero N] (β : ℝ) (g : Fin N → (Fin n → ℝ) → ℝ)
    (hg : ∀ k, ContDiff ℝ 1 (g k)) (z : Fin n → ℝ) :
    HasFDerivAt (softmax β g)
      ((1 / β) • ((∑ k, Real.exp (β * g k z))⁻¹ •
        ∑ k, (Real.exp (β * g k z) * β) • fderiv ℝ (g k) z)) z := by
  have hk : ∀ k, HasFDerivAt (fun z => Real.exp (β * g k z))
      ((Real.exp (β * g k z) * β) • fderiv ℝ (g k) z) z := by
    intro k
    have h1 := ((hg k).differentiable (by norm_num) z).hasFDerivAt
    have h2 := (h1.const_mul β).exp
    convert h2 using 1
    ext v; simp; ring
  have hsum := HasFDerivAt.sum (u := Finset.univ) (fun k _ => hk k)
  have hpos : 0 < ∑ k, Real.exp (β * g k z) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  have hs : HasFDerivAt (fun z => ∑ k, Real.exp (β * g k z))
      (∑ k, (Real.exp (β * g k z) * β) • fderiv ℝ (g k) z) z := by
    convert hsum using 1
    ext w; simp
  have hl := hs.log hpos.ne'
  exact hl.const_mul (1 / β)

theorem softmax_contDiff [NeZero N] (β : ℝ) (g : Fin N → (Fin n → ℝ) → ℝ)
    (hg : ∀ k, ContDiff ℝ 1 (g k)) : ContDiff ℝ 1 (softmax β g) := by
  have hs : ContDiff ℝ 1 (fun z => ∑ k, Real.exp (β * g k z)) :=
    ContDiff.sum fun k _ => Real.contDiff_exp.comp (contDiff_const.mul (hg k))
  have hl : ContDiff ℝ 1 (fun z => Real.log (∑ k, Real.exp (β * g k z))) :=
    hs.log fun z => (Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  exact contDiff_const.mul hl

theorem softmax_grad_bound [NeZero N] (β : ℝ) (hβ : 0 < β) (g : Fin N → (Fin n → ℝ) → ℝ)
    (hg : ∀ k, ContDiff ℝ 1 (g k))
    (hL : ∀ k z v, |fderiv ℝ (g k) z v| ≤ L * Real.sqrt (∑ i, v i ^ 2))
    (z v : Fin n → ℝ) :
    |fderiv ℝ (softmax β g) z v| ≤ L * Real.sqrt (∑ i, v i ^ 2) := by
  rw [(softmax_hasFDerivAt β g hg z).fderiv]
  set S := ∑ k, Real.exp (β * g k z) with hS
  have hSpos : 0 < S := Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  set R := L * Real.sqrt (∑ i, v i ^ 2)
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
  have e : 1 / β * (S⁻¹ * ∑ k, Real.exp (β * g k z) * β * fderiv ℝ (g k) z v) =
      (∑ k, Real.exp (β * g k z) * fderiv ℝ (g k) z v) / S := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  rw [e, abs_div, abs_of_pos hSpos, div_le_iff₀ hSpos]
  calc |∑ k, Real.exp (β * g k z) * fderiv ℝ (g k) z v|
      ≤ ∑ k, |Real.exp (β * g k z) * fderiv ℝ (g k) z v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, Real.exp (β * g k z) * R := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hL k z v) (Real.exp_pos _).le
    _ = R * S := by rw [← Finset.sum_mul]; ring

/-- The maximum of finitely many functions. -/
noncomputable def maxOf [NeZero N] (g : Fin N → (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k => g k z

theorem le_maxOf [NeZero N] (g : Fin N → (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) (k : Fin N) :
    g k z ≤ maxOf g z := Finset.le_sup' (fun k => g k z) (Finset.mem_univ k)

theorem maxOf_le_softmax [NeZero N] {β : ℝ} (hβ : 0 < β) (g : Fin N → (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) :
    maxOf g z ≤ softmax β g z := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin N)) fun k => g k z
  have h1 : Real.exp (β * g k z) ≤ ∑ j, Real.exp (β * g j z) :=
    Finset.single_le_sum (f := fun j => Real.exp (β * g j z)) (fun _ _ => (Real.exp_pos _).le)
      (Finset.mem_univ k)
  have h2 : β * g k z ≤ Real.log (∑ j, Real.exp (β * g j z)) :=
    (Real.le_log_iff_exp_le (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)).2 h1
  unfold maxOf softmax
  rw [hk, one_div, ← div_eq_inv_mul, le_div_iff₀ hβ]
  linarith

theorem softmax_le_maxOf_add [NeZero N] {β : ℝ} (hβ : 0 < β) (g : Fin N → (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) :
    softmax β g z ≤ maxOf g z + Real.log N / β := by
  have h1 : ∑ j, Real.exp (β * g j z) ≤ N * Real.exp (β * maxOf g z) := by
    calc ∑ j, Real.exp (β * g j z) ≤ ∑ _j : Fin N, Real.exp (β * maxOf g z) :=
          Finset.sum_le_sum fun j _ =>
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_maxOf g z j) hβ.le)
      _ = _ := by simp
  have hpos : 0 < ∑ j, Real.exp (β * g j z) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h2 := Real.log_le_log hpos h1
  rw [Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  unfold softmax
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hβ]
  have : (maxOf g z + Real.log N / β) * β = maxOf g z * β + Real.log N := by field_simp
  rw [this]; linarith

theorem maxOf_continuous [NeZero N] (g : Fin N → (Fin n → ℝ) → ℝ) (hg : ∀ k, Continuous (g k)) :
    Continuous (maxOf g) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ => hg k

/-- **Concentration of the maximum** of finitely many `L`-Lipschitz C¹ functions around its mean. -/
theorem gaussian_max_tail [NeZero N] (g : Fin N → (Fin n → ℝ) → ℝ)
    (hg : ∀ k, ContDiff ℝ 1 (g k)) (hL : 0 < L)
    (hLg : ∀ k z v, |fderiv ℝ (g k) z v| ≤ L * Real.sqrt (∑ i, v i ^ 2))
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ) :
    (Graph.GaussianQuadratic.standardGaussian n).real {x | ∫ y, maxOf g y ∂Graph.GaussianQuadratic.standardGaussian n + ε + δ ≤ maxOf g x} ≤
      Real.exp (-2 * ε ^ 2 / (Real.pi ^ 2 * L ^ 2)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  set β : ℝ := (Real.log N + 1) / δ with hβ
  have hβpos : 0 < β := by positivity
  have hF := softmax_contDiff β g hg
  have hFL := softmax_grad_bound β hβpos g hg hLg
  have hFint := f_integrable hF hL.le hFL
  have hg0 := f_integrable (hg ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩) hL.le
    (hLg ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩)
  have hmc : Continuous (maxOf g) := maxOf_continuous g fun k => (hg k).continuous
  have hmint : Integrable (maxOf g) (Graph.GaussianQuadratic.standardGaussian n) := by
    refine (hg0.norm.add hFint.norm).mono' hmc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 := le_maxOf g x ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
    have h2 := maxOf_le_softmax hβpos g x
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_le]
    constructor <;> nlinarith [neg_abs_le (g ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ x),
      le_abs_self (softmax β g x), abs_nonneg (g ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ x),
      abs_nonneg (softmax β g x), le_abs_self (g ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ x),
      neg_abs_le (softmax β g x)]
  have hmean : ∫ y, softmax β g y ∂Graph.GaussianQuadratic.standardGaussian n ≤ ∫ y, maxOf g y ∂Graph.GaussianQuadratic.standardGaussian n + δ := by
    have hle : ∫ y, softmax β g y ∂Graph.GaussianQuadratic.standardGaussian n ≤ ∫ y, (maxOf g y + Real.log N / β) ∂Graph.GaussianQuadratic.standardGaussian n :=
      integral_mono hFint (hmint.add (integrable_const _))
        fun y => softmax_le_maxOf_add hβpos g y
    rw [integral_add hmint (integrable_const _)] at hle
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at hle
    have : Real.log N / β ≤ δ := by
      rw [hβ, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have := gaussian_lipschitz_tail hF hL hFL ε hε
  refine le_trans (measureReal_mono ?_) this
  intro x hx
  simp only [Set.mem_setOf_eq] at hx ⊢
  have := maxOf_le_softmax hβpos g x
  linarith

end softmax

/-! ## Step 4: a smooth radial cutoff with a global gradient bound -/

theorem exists_cutoff : ∃ b : ℝ → ℝ, ContDiff ℝ 1 b ∧ (∀ t, 0 ≤ b t ∧ b t ≤ 1) ∧
    (∀ t, |t| ≤ 1 → b t = 1) ∧ (∀ t, 3 ≤ |t| → b t = 0) ∧ (∀ t, 3 < t → deriv b t = 0) ∧ ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ t, |deriv b t| ≤ C0 := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1, 3, by norm_num, by norm_num⟩
  have hsm : ContDiff ℝ 1 (fun t => bump t) := bump.contDiff
  have hcs : HasCompactSupport (fun t => bump t) := bump.hasCompactSupport
  have hd : Continuous (deriv fun t => bump t) := hsm.continuous_deriv (by norm_num)
  have hcsd : HasCompactSupport (deriv fun t => bump t) := hcs.deriv
  obtain ⟨C, hC⟩ := hd.bounded_above_of_compact_support hcsd
  refine ⟨fun t => bump t, hsm, fun t => ⟨bump.nonneg, bump.le_one⟩, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    max C 0, le_max_right _ _, fun t => ?_⟩
  · exact bump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht)
  · exact bump.zero_of_le_dist (by simpa [Real.dist_eq] using ht)
  · have : (fun t => bump t) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact bump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [Set.mem_Ioi.1 hu])]; exact (Set.mem_Ioi.1 hu).le)
    simpa using this.deriv_eq
  · exact (hC t).trans (le_max_left _ _)

/-- The Euclidean norm on `Fin n → ℝ` as a `sqrt` of a sum of squares. -/
theorem sqrt_sum_sq_eq_norm {n : ℕ} (v : Fin n → ℝ) :
    Real.sqrt (∑ i, v i ^ 2) = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq]; simp

theorem abs_sum_mul_le {n : ℕ} (z v : Fin n → ℝ) :
    |∑ i, z i * v i| ≤ Real.sqrt (∑ i, z i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := by
  rw [sqrt_sum_sq_eq_norm, sqrt_sum_sq_eq_norm]
  have := abs_real_inner_le_norm (WithLp.toLp 2 z) (WithLp.toLp 2 v)
  simpa [PiLp.inner_apply, mul_comm] using this

section retract
variable {n : ℕ}

/-- The smooth radial retraction `z ↦ b(‖z‖²/R²) z`. -/
noncomputable def retract (b : ℝ → ℝ) (R : ℝ) (z : Fin n → ℝ) : Fin n → ℝ := b (Graph.RadialGaussianStein.sqRadius z / R ^ 2) • z

theorem sqn_contDiff : ContDiff ℝ 1 (Graph.RadialGaussianStein.sqRadius (d := n)) := by
  unfold Graph.RadialGaussianStein.sqRadius
  exact ContDiff.sum fun i _ => (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) i).pow 2

theorem retract_contDiff {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (R : ℝ) :
    ContDiff ℝ 1 (retract (n := n) b R) :=
  (hb.comp (sqn_contDiff.div_const _)).smul contDiff_id

theorem retract_fderiv {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (R : ℝ) (z v : Fin n → ℝ) :
    fderiv ℝ (retract b R) z v =
      b (Graph.RadialGaussianStein.sqRadius z / R ^ 2) • v + (deriv b (Graph.RadialGaussianStein.sqRadius z / R ^ 2) * (2 * (∑ i, z i * v i) / R ^ 2)) • z := by
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hF := ((retract_contDiff hb R).differentiable (by norm_num) (z + (0 : ℝ) • v)).hasFDerivAt
  have h1 := hF.comp_hasDerivAt (0 : ℝ) hline
  simp only [zero_smul, add_zero] at h1
  -- direct computation
  have hq : HasDerivAt (fun t : ℝ => Graph.RadialGaussianStein.sqRadius (z + t • v) / R ^ 2) (2 * (∑ i, z i * v i) / R ^ 2) 0 := by
    have : HasDerivAt (fun t : ℝ => Graph.RadialGaussianStein.sqRadius (z + t • v)) (2 * ∑ i, z i * v i) 0 := by
      unfold Graph.RadialGaussianStein.sqRadius
      have := HasDerivAt.fun_sum (u := Finset.univ) (A := fun i (t : ℝ) => (z i + t * v i) ^ 2)
        (A' := fun i => 2 * (z i + 0 * v i) * v i) fun i _ => by
          have h0 : HasDerivAt (fun t : ℝ => z i + t * v i) (v i) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (z i)
          have h := h0.mul h0
          have e : (fun t : ℝ => (z i + t * v i) ^ 2) = fun t => (z i + t * v i) * (z i + t * v i) :=
            funext fun t => sq _
          rw [e]
          exact h.congr_deriv (by simp; ring)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      convert this using 1
      simp [Finset.mul_sum, mul_assoc]
    exact this.div_const _
  have hb' : HasDerivAt (fun t : ℝ => b (Graph.RadialGaussianStein.sqRadius (z + t • v) / R ^ 2))
      (deriv b (Graph.RadialGaussianStein.sqRadius z / R ^ 2) * (2 * (∑ i, z i * v i) / R ^ 2)) 0 := by
    have hbd : HasDerivAt b (deriv b (Graph.RadialGaussianStein.sqRadius z / R ^ 2)) (Graph.RadialGaussianStein.sqRadius (z + (0 : ℝ) • v) / R ^ 2) := by
      simpa using (hb.differentiable (by norm_num) _).hasDerivAt
    exact hbd.scomp (0 : ℝ) hq |>.congr_deriv (by simp [mul_comm])
  have h2 := hb'.smul hline
  have e : (fun t : ℝ => retract b R (z + t • v)) =
      fun t => b (Graph.RadialGaussianStein.sqRadius (z + t • v) / R ^ 2) • (z + t • v) := rfl
  have h3 : HasDerivAt (fun t : ℝ => retract b R (z + t • v))
      (fderiv ℝ (retract b R) z v) 0 := h1
  rw [e] at h3
  have := h3.unique h2
  rw [this]
  simp

/-- Euclidean norm of a vector in `Fin n → ℝ`. -/
noncomputable def enorm (z : Fin n → ℝ) : ℝ := ‖WithLp.toLp 2 z‖

theorem sqn_eq (z : Fin n → ℝ) : Graph.RadialGaussianStein.sqRadius z = enorm z ^ 2 := by
  unfold enorm Graph.RadialGaussianStein.sqRadius
  rw [← sqrt_sum_sq_eq_norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem enorm_smul (a : ℝ) (z : Fin n → ℝ) : enorm (a • z) = |a| * enorm z := by
  unfold enorm; rw [show WithLp.toLp 2 (a • z) = a • WithLp.toLp 2 z from rfl, norm_smul,
    Real.norm_eq_abs]

theorem enorm_add (u w : Fin n → ℝ) : enorm (u + w) ≤ enorm u + enorm w := by
  unfold enorm; exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 w)

theorem abs_sum_mul_le' (z v : Fin n → ℝ) : |∑ i, z i * v i| ≤ enorm z * enorm v := by
  have := abs_sum_mul_le z v
  rwa [sqrt_sum_sq_eq_norm, sqrt_sum_sq_eq_norm] at this

theorem enorm_nonneg (z : Fin n → ℝ) : 0 ≤ enorm z := norm_nonneg _

section cut
variable {b : ℝ → ℝ} {R C0 : ℝ}

theorem retract_eq_self (hb1 : ∀ t, |t| ≤ 1 → b t = 1) (hR : 0 < R) (z : Fin n → ℝ)
    (hz : enorm z ≤ R) : retract b R z = z := by
  have : Graph.RadialGaussianStein.sqRadius z / R ^ 2 ≤ 1 := by
    rw [sqn_eq, div_le_one (by positivity)]
    exact pow_le_pow_left₀ (enorm_nonneg z) hz 2
  have h0 : 0 ≤ Graph.RadialGaussianStein.sqRadius z / R ^ 2 := by rw [sqn_eq]; positivity
  unfold retract
  rw [hb1 _ (by rw [abs_of_nonneg h0]; exact this), one_smul]

theorem enorm_retract_le (hb0 : ∀ t, 0 ≤ b t ∧ b t ≤ 1) (hb3 : ∀ t, 3 ≤ |t| → b t = 0)
    (hR : 0 < R) (z : Fin n → ℝ) : enorm (retract b R z) ≤ 2 * R := by
  unfold retract
  rw [enorm_smul, abs_of_nonneg (hb0 _).1]
  by_cases h : 3 ≤ Graph.RadialGaussianStein.sqRadius z / R ^ 2
  · rw [hb3 _ (by rw [abs_of_nonneg (by linarith)]; exact h)]; simp; positivity
  · push Not at h
    have h1 : Graph.RadialGaussianStein.sqRadius z < 3 * R ^ 2 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < R ^ 2)).1 h; linarith
    have h2 : enorm z ≤ 2 * R := by
      rw [sqn_eq] at h1
      nlinarith [enorm_nonneg z]
    calc b (Graph.RadialGaussianStein.sqRadius z / R ^ 2) * enorm z ≤ 1 * enorm z :=
          mul_le_mul_of_nonneg_right (hb0 _).2 (enorm_nonneg z)
      _ ≤ 2 * R := by linarith

theorem enorm_retract_fderiv_le (hb : ContDiff ℝ 1 b) (hb0 : ∀ t, 0 ≤ b t ∧ b t ≤ 1)
    (hb3 : ∀ t, 3 < t → deriv b t = 0) (hC : ∀ t, |deriv b t| ≤ C0) (hR : 0 < R)
    (z v : Fin n → ℝ) : enorm (fderiv ℝ (retract b R) z v) ≤ (1 + 6 * C0) * enorm v := by
  rw [retract_fderiv hb]
  set s := Graph.RadialGaussianStein.sqRadius z / R ^ 2 with hs
  set c := deriv b s * (2 * (∑ i, z i * v i) / R ^ 2) with hc
  have h1 : enorm (b s • v) ≤ enorm v := by
    rw [enorm_smul, abs_of_nonneg (hb0 _).1]
    calc _ ≤ 1 * enorm v := mul_le_mul_of_nonneg_right (hb0 _).2 (enorm_nonneg v)
      _ = _ := one_mul _
  have hs0 : 0 ≤ s := by rw [hs, sqn_eq]; positivity
  have h2 : enorm (c • z) ≤ 6 * C0 * enorm v := by
    rw [enorm_smul]
    have hC0 : 0 ≤ C0 := (abs_nonneg _).trans (hC 0)
    by_cases h : 3 < s
    · rw [hc, hb3 s h]; simp only [zero_mul, abs_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (by norm_num) hC0) (enorm_nonneg v)
    · push Not at h
      have hcs : |c| ≤ |deriv b s| * (2 * (enorm z * enorm v) / R ^ 2) := by
        rw [hc, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : (0:ℝ) < R ^ 2)]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_sum_mul_le' z v) (by norm_num))
          (by positivity)
      have hz2 : enorm z ^ 2 = s * R ^ 2 := by rw [← sqn_eq, hs]; field_simp
      calc |c| * enorm z ≤ |deriv b s| * (2 * (enorm z * enorm v) / R ^ 2) * enorm z :=
            mul_le_mul_of_nonneg_right hcs (enorm_nonneg z)
        _ = |deriv b s| * (2 * enorm v) * (enorm z ^ 2 / R ^ 2) := by field_simp
        _ = |deriv b s| * (2 * enorm v) * s := by rw [hz2]; field_simp
        _ ≤ C0 * (2 * enorm v) * 3 := by
            have := hC s
            have hv := enorm_nonneg v
            gcongr
        _ = 6 * C0 * enorm v := by ring
  calc _ ≤ enorm (b s • v) + enorm (c • z) := enorm_add _ _
    _ ≤ enorm v + 6 * C0 * enorm v := add_le_add h1 h2
    _ = _ := by ring

end cut
end retract

/-! ## Step 5: concentration for functions that are Lipschitz only on a ball -/

/-- **Concentration with a local Lipschitz bound.** If `|Df(z)v| ≤ L‖v‖` for `‖z‖ ≤ 2R`, then `f`
concentrates around the mean `m` of a truncation of `f`, up to the probability of leaving the ball
of radius `R`. The constant `C` is universal. -/
theorem gaussian_tail_local : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (R L : ℝ),
    ContDiff ℝ 1 f → 0 < R → 0 < L →
    (∀ z, enorm z ≤ 2 * R → ∀ v, |fderiv ℝ f z v| ≤ L * enorm v) → ∀ ε : ℝ, 0 ≤ ε →
    ∃ m : ℝ, (Graph.GaussianQuadratic.standardGaussian n).real {x | ε ≤ f x - m} ≤
      Real.exp (-2 * ε ^ 2 / (Real.pi ^ 2 * (C * L) ^ 2)) + (Graph.GaussianQuadratic.standardGaussian n).real {x | R < enorm x} := by
  obtain ⟨b, hb, hb0, hb1, hb3, hb3', C0, hC0, hC⟩ := exists_cutoff
  refine ⟨1 + 6 * C0, by linarith, fun n f R L hf hR hL hloc ε hε => ?_⟩
  set P := retract (n := n) b R with hP
  have hPc : ContDiff ℝ 1 P := retract_contDiff (n := n) hb R
  have hfc : ContDiff ℝ 1 (f ∘ P) := hf.comp hPc
  have hgrad : ∀ z v : Fin n → ℝ, |fderiv ℝ (f ∘ P) z v| ≤
      ((1 + 6 * C0) * L) * Real.sqrt (∑ i, v i ^ 2) := by
    intro z v
    rw [fderiv_comp z (hf.differentiable (by norm_num) _) (hPc.differentiable (by norm_num) _)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [sqrt_sum_sq_eq_norm]
    calc |fderiv ℝ f (P z) (fderiv ℝ P z v)| ≤ L * enorm (fderiv ℝ P z v) :=
          hloc _ (enorm_retract_le hb0 hb3 hR z) _
      _ ≤ L * ((1 + 6 * C0) * enorm v) :=
          mul_le_mul_of_nonneg_left (enorm_retract_fderiv_le hb hb0 hb3' hC hR z v) hL.le
      _ = _ := by unfold enorm; ring
  have hLpos : 0 < (1 + 6 * C0) * L := by positivity
  refine ⟨∫ y, (f ∘ P) y ∂Graph.GaussianQuadratic.standardGaussian n, ?_⟩
  have hmain := gaussian_lipschitz_tail hfc hLpos hgrad ε hε
  have hsub : {x | ε ≤ f x - ∫ y, (f ∘ P) y ∂Graph.GaussianQuadratic.standardGaussian n} ⊆
      {x | ε ≤ (f ∘ P) x - ∫ y, (f ∘ P) y ∂Graph.GaussianQuadratic.standardGaussian n} ∪ {x | R < enorm x} := by
    intro x hx
    by_cases h : enorm x ≤ R
    · left
      simp only [Set.mem_setOf_eq, Function.comp_apply] at hx ⊢
      rwa [hP, retract_eq_self hb1 hR x h]
    · right; exact lt_of_not_ge h
  calc _ ≤ ((Graph.GaussianQuadratic.standardGaussian n).real ({x | ε ≤ (f ∘ P) x - ∫ y, (f ∘ P) y ∂Graph.GaussianQuadratic.standardGaussian n} ∪ {x | R < enorm x})) :=
        measureReal_mono hsub
    _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add hmain le_rfl)

/-! ## Step 6: the Gaussian norm tail -/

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

theorem mgf_sqn_quarter (n : ℕ) :
    ∫ x : Fin n → ℝ, Real.exp ((1 / 4) * Graph.RadialGaussianStein.sqRadius x) ∂Graph.GaussianQuadratic.standardGaussian n = Real.sqrt 2 ^ n := by
  have e : ∀ x : Fin n → ℝ, Real.exp ((1 / 4) * Graph.RadialGaussianStein.sqRadius x) = ∏ i, Real.exp (x i ^ 2 / 4) := by
    intro x; unfold Graph.RadialGaussianStein.sqRadius
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  unfold Graph.GaussianQuadratic.standardGaussian
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin n) (t : ℝ) => Real.exp (t ^ 2 / 4))]
  simp [integral_exp_quarter]

theorem integrable_exp_sqn (n : ℕ) :
    Integrable (fun x : Fin n → ℝ => Real.exp ((1 / 4) * Graph.RadialGaussianStein.sqRadius x)) (Graph.GaussianQuadratic.standardGaussian n) := by
  have e : ∀ x : Fin n → ℝ, Real.exp ((1 / 4) * Graph.RadialGaussianStein.sqRadius x) = ∏ i, Real.exp (x i ^ 2 / 4) := by
    intro x; unfold Graph.RadialGaussianStein.sqRadius
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  exact Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) => Real.exp (t ^ 2 / 4))
    (μ := fun _ => gaussianReal 0 1) fun _ => integrable_exp_quarter

/-- **Gaussian norm tail**: `γⁿ{‖x‖ > R} ≤ 2^(n/2) e^(−R²/4)`. -/
theorem gaussian_norm_tail (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (Graph.GaussianQuadratic.standardGaussian n).real {x | R < enorm x} ≤ Real.sqrt 2 ^ n * Real.exp (-(R ^ 2 / 4)) := by
  have h := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := Graph.GaussianQuadratic.standardGaussian n)
    (X := fun x : Fin n → ℝ => Graph.RadialGaussianStein.sqRadius x) (R ^ 2) (t := 1 / 4) (by norm_num) (integrable_exp_sqn n)
  have hm : ProbabilityTheory.mgf (fun x : Fin n → ℝ => Graph.RadialGaussianStein.sqRadius x) (Graph.GaussianQuadratic.standardGaussian n) (1 / 4) = Real.sqrt 2 ^ n := by
    rw [ProbabilityTheory.mgf]; exact mgf_sqn_quarter n
  rw [hm] at h
  refine le_trans (measureReal_mono ?_) (h.trans (le_of_eq ?_))
  · intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [sqn_eq]
    exact pow_le_pow_left₀ hR hx.le 2
  · rw [mul_comm]; congr 2; ring

/-! ## Step 7: the maximum with a local Lipschitz bound -/

theorem exists_retraction : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (R : ℝ), 0 < R →
    ∃ P : (Fin n → ℝ) → (Fin n → ℝ), ContDiff ℝ 1 P ∧ (∀ z, enorm z ≤ R → P z = z) ∧
      (∀ z, enorm (P z) ≤ 2 * R) ∧ ∀ z v, enorm (fderiv ℝ P z v) ≤ C * enorm v := by
  obtain ⟨b, hb, hb0, hb1, hb3, hb3', C0, hC0, hC⟩ := exists_cutoff
  exact ⟨1 + 6 * C0, by linarith, fun n R hR => ⟨retract b R, retract_contDiff hb R,
    fun z hz => retract_eq_self hb1 hR z hz, fun z => enorm_retract_le hb0 hb3 hR z,
    fun z v => enorm_retract_fderiv_le hb hb0 hb3' hC hR z v⟩⟩

/-- **Concentration of a maximum with a local Lipschitz bound.** -/
theorem gaussian_max_tail_local : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n N : ℕ) [NeZero N]
    (g : Fin N → (Fin n → ℝ) → ℝ) (R L : ℝ), (∀ k, ContDiff ℝ 1 (g k)) → 0 < R → 0 < L →
    (∀ k z, enorm z ≤ 2 * R → ∀ v, |fderiv ℝ (g k) z v| ≤ L * enorm v) → ∀ ε δ : ℝ, 0 ≤ ε → 0 < δ →
    ∃ m : ℝ, (Graph.GaussianQuadratic.standardGaussian n).real {x | m + ε + δ ≤ maxOf g x} ≤
      Real.exp (-2 * ε ^ 2 / (Real.pi ^ 2 * (C * L) ^ 2)) + (Graph.GaussianQuadratic.standardGaussian n).real {x | R < enorm x} := by
  obtain ⟨C, hC1, hC⟩ := exists_retraction
  refine ⟨C, hC1, fun n N _ g R L hg hR hL hloc ε δ hε hδ => ?_⟩
  obtain ⟨P, hPc, hP1, hP2, hP3⟩ := hC n R hR
  have hgP : ∀ k, ContDiff ℝ 1 (g k ∘ P) := fun k => (hg k).comp hPc
  have hgrad : ∀ k z (v : Fin n → ℝ), |fderiv ℝ (g k ∘ P) z v| ≤
      (C * L) * Real.sqrt (∑ i, v i ^ 2) := by
    intro k z v
    rw [fderiv_comp z ((hg k).differentiable (by norm_num) _) (hPc.differentiable (by norm_num) _)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [sqrt_sum_sq_eq_norm]
    calc |fderiv ℝ (g k) (P z) (fderiv ℝ P z v)| ≤ L * enorm (fderiv ℝ P z v) := hloc k _ (hP2 z) _
      _ ≤ L * (C * enorm v) := mul_le_mul_of_nonneg_left (hP3 z v) hL.le
      _ = _ := by unfold enorm; ring
  have hCL : 0 < C * L := by positivity
  refine ⟨∫ y, maxOf (fun k => g k ∘ P) y ∂Graph.GaussianQuadratic.standardGaussian n, ?_⟩
  have hmain := gaussian_max_tail (fun k => g k ∘ P) hgP hCL hgrad ε δ hε hδ
  have hsub : {x | ∫ y, maxOf (fun k => g k ∘ P) y ∂Graph.GaussianQuadratic.standardGaussian n + ε + δ ≤ maxOf g x} ⊆
      {x | ∫ y, maxOf (fun k => g k ∘ P) y ∂Graph.GaussianQuadratic.standardGaussian n + ε + δ ≤ maxOf (fun k => g k ∘ P) x} ∪
        {x | R < enorm x} := by
    intro x hx
    by_cases h : enorm x ≤ R
    · left
      simp only [Set.mem_setOf_eq] at hx ⊢
      have : maxOf (fun k => g k ∘ P) x = maxOf g x := by simp [maxOf, hP1 x h]
      rwa [this]
    · right; exact lt_of_not_ge h
  calc _ ≤ (Graph.GaussianQuadratic.standardGaussian n).real ({x | ∫ y, maxOf (fun k => g k ∘ P) y ∂Graph.GaussianQuadratic.standardGaussian n + ε + δ ≤
          maxOf (fun k => g k ∘ P) x} ∪ {x | R < enorm x}) := measureReal_mono hsub
    _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add hmain le_rfl)

/-! ## Step 8: the chi-square moment generating function -/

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

theorem mgf_chi_centered_neg {l : ℝ} (h0 : 0 ≤ l) :
    ∫ x : ℝ, Real.exp (-l * (x ^ 2 - 1)) ∂gaussianReal 0 1 ≤ Real.exp (2 * l ^ 2) := by
  have e : ∀ x : ℝ, Real.exp (-l * (x ^ 2 - 1)) = Real.exp l * Real.exp (-l * x ^ 2) := by
    intro x; rw [← Real.exp_add]; ring_nf
  simp_rw [e]
  rw [integral_const_mul, integral_exp_sq (by linarith)]
  have hx : 0 < 1 - 2 * (-l) := by linarith
  have hy : 0 < 1 + 2 * l := by linarith
  have hlog : 2 * l - (2 * l) ^ 2 ≤ Real.log (1 + 2 * l) := by
    have := Real.one_sub_inv_le_log_of_pos hy
    have hinv : 1 - (1 + 2 * l)⁻¹ ≥ 2 * l - (2 * l) ^ 2 := by
      have : (1 + 2 * l)⁻¹ ≤ 1 - 2 * l + (2 * l) ^ 2 := by
        rw [inv_eq_one_div, div_le_iff₀ hy]; nlinarith [mul_nonneg h0 (sq_nonneg l), sq_nonneg l]
      linarith
    linarith
  have hsq : (Real.sqrt (1 - 2 * (-l)))⁻¹ = Real.exp (-(1 / 2 * Real.log (1 + 2 * l))) := by
    have : 1 - 2 * (-l) = 1 + 2 * l := by ring
    rw [this, Real.exp_neg, show 1 / 2 * Real.log (1 + 2 * l) = Real.log (Real.sqrt (1 + 2 * l)) by
      rw [Real.log_sqrt hy.le]; ring, Real.exp_log (Real.sqrt_pos.2 hy)]
  rw [hsq, ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith

theorem chi_sum_lower_tail (m : ℕ) (hm : 0 < m) (t : ℝ) (ht0 : 0 ≤ t) :
    (Graph.GaussianQuadratic.standardGaussian m).real {x | t ≤ -∑ i, (x i ^ 2 - 1)} ≤ Real.exp (-(t ^ 2 / (8 * m))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set l : ℝ := t / (4 * m) with hl
  have hl0 : 0 ≤ l := by positivity
  have e : ∀ x : Fin m → ℝ, Real.exp (l * (-∑ i, (x i ^ 2 - 1))) = ∏ i, Real.exp (-l * (x i ^ 2 - 1)) := by
    intro x; rw [← Real.exp_sum, ← Finset.mul_sum]; ring_nf
  have hint : Integrable (fun x : Fin m → ℝ => Real.exp (l * (-∑ i, (x i ^ 2 - 1)))) (Graph.GaussianQuadratic.standardGaussian m) := by
    simp_rw [e]
    exact Integrable.fintype_prod (f := fun (_ : Fin m) (t : ℝ) => Real.exp (-l * (t ^ 2 - 1)))
      (μ := fun _ => gaussianReal 0 1) fun _ => integrable_chi_exp (-l) (by linarith)
  have h := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := Graph.GaussianQuadratic.standardGaussian m)
    (X := fun x : Fin m → ℝ => -∑ i, (x i ^ 2 - 1)) t hl0 hint
  have hmg : ProbabilityTheory.mgf (fun x : Fin m → ℝ => -∑ i, (x i ^ 2 - 1)) (Graph.GaussianQuadratic.standardGaussian m) l ≤
      Real.exp (2 * l ^ 2) ^ m := by
    rw [ProbabilityTheory.mgf]
    simp_rw [e]
    unfold Graph.GaussianQuadratic.standardGaussian
    rw [integral_fintype_prod_eq_prod (fun (_ : Fin m) (t : ℝ) => Real.exp (-l * (t ^ 2 - 1)))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) (mgf_chi_centered_neg hl0) m
  refine h.trans ?_
  calc Real.exp (-l * t) * ProbabilityTheory.mgf (fun x : Fin m → ℝ => -∑ i, (x i ^ 2 - 1)) (Graph.GaussianQuadratic.standardGaussian m) l
      ≤ Real.exp (-l * t) * Real.exp (2 * l ^ 2) ^ m :=
        mul_le_mul_of_nonneg_left hmg (Real.exp_pos _).le
    _ = Real.exp (-(t ^ 2 / (8 * m))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, hl]
        congr 1
        field_simp
        ring

/-! ## Step 9: the law of a linear functional of the product Gaussian -/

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

/-- `m` independent rows, each a standard Gaussian vector in `ℝᵈ`. -/
noncomputable def rowMeasure (m d : ℕ) : Measure (Fin m → Fin d → ℝ) :=
  Measure.pi fun _ => Graph.GaussianQuadratic.standardGaussian d

instance (m d : ℕ) : IsProbabilityMeasure (rowMeasure m d) := by unfold rowMeasure; infer_instance

/-- The row statistic of a direction `w`: `Σ_r ((w·x_r)² − ‖w‖²)`. -/
noncomputable def rowStat {m d : ℕ} (w : Fin d → ℝ) (X : Fin m → Fin d → ℝ) : ℝ :=
  ∑ r, ((∑ i, w i * X r i) ^ 2 - ∑ i, w i ^ 2)

theorem rowStat_measurable {m d : ℕ} (w : Fin d → ℝ) : Measurable (rowStat (m := m) w) := by
  unfold rowStat; fun_prop

theorem rowMeasure_map_dot (m d : ℕ) (w : Fin d → ℝ) :
    (rowMeasure m d).map (fun X r => ∑ i, w i * X r i) =
      Measure.pi fun _ : Fin m => gaussianReal 0 (∑ i, w i ^ 2).toNNReal := by
  unfold rowMeasure
  have := Measure.pi_map_pi (μ := fun _ : Fin m => Graph.GaussianQuadratic.standardGaussian d)
    (f := fun _ (x : Fin d → ℝ) => ∑ i, w i * x i)
    (fun _ => (Finset.measurable_sum _ fun i _ => (measurable_const.mul (measurable_pi_apply i))).aemeasurable)
  simp only [gammaN_map_dot] at this
  exact this

theorem pi_gaussian_eq_map (m : ℕ) {s : ℝ} (hs : 0 < s) :
    (Measure.pi fun _ : Fin m => gaussianReal 0 s.toNNReal) =
      (Graph.GaussianQuadratic.standardGaussian m).map (fun g r => Real.sqrt s * g r) := by
  unfold Graph.GaussianQuadratic.standardGaussian
  rw [Measure.pi_map_pi (μ := fun _ : Fin m => gaussianReal 0 1)
    (f := fun _ (x : ℝ) => Real.sqrt s * x) (fun _ => by fun_prop)]
  congr 1; ext1 r
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp [Real.sq_sqrt hs.le, Real.toNNReal, hs.le]

theorem rowMeasure_transfer (m d : ℕ) (w : Fin d → ℝ) (hs : 0 < ∑ i, w i ^ 2)
    (B : Set (Fin m → ℝ)) (hB : MeasurableSet B) :
    rowMeasure m d {X | (fun r => ∑ i, w i * X r i) ∈ B} =
      Graph.GaussianQuadratic.standardGaussian m {g | (fun r => Real.sqrt (∑ i, w i ^ 2) * g r) ∈ B} := by
  have hF : Measurable (fun (X : Fin m → Fin d → ℝ) r => ∑ i, w i * X r i) := by fun_prop
  have hG : Measurable (fun (g : Fin m → ℝ) r => Real.sqrt (∑ i, w i ^ 2) * g r) := by fun_prop
  have h1 : rowMeasure m d {X | (fun r => ∑ i, w i * X r i) ∈ B} =
      ((rowMeasure m d).map (fun X r => ∑ i, w i * X r i)) B := by
    rw [Measure.map_apply hF hB]; rfl
  have h2 : Graph.GaussianQuadratic.standardGaussian m {g | (fun r => Real.sqrt (∑ i, w i ^ 2) * g r) ∈ B} =
      ((Graph.GaussianQuadratic.standardGaussian m).map (fun g r => Real.sqrt (∑ i, w i ^ 2) * g r)) B := by
    rw [Measure.map_apply hG hB]; rfl
  rw [h1, h2, rowMeasure_map_dot, pi_gaussian_eq_map m hs]

theorem rowStat_ge_measure (m d : ℕ) (w : Fin d → ℝ) (hs : 0 < ∑ i, w i ^ 2) (c : ℝ) :
    rowMeasure m d {X | c ≤ rowStat w X} =
      Graph.GaussianQuadratic.standardGaussian m {g | c ≤ (∑ i, w i ^ 2) * ∑ r, (g r ^ 2 - 1)} := by
  set s := ∑ i, w i ^ 2 with hsdef
  have hB : MeasurableSet {y : Fin m → ℝ | c ≤ ∑ r, (y r ^ 2 - s)} :=
    measurableSet_le measurable_const (by fun_prop)
  have := rowMeasure_transfer m d w hs _ hB
  have e1 : {X : Fin m → Fin d → ℝ | c ≤ rowStat w X} =
      {X | (fun r => ∑ i, w i * X r i) ∈ {y : Fin m → ℝ | c ≤ ∑ r, (y r ^ 2 - s)}} := rfl
  rw [e1, this]
  congr 1
  ext g
  simp only [Set.mem_setOf_eq]
  have : ∑ r, ((Real.sqrt s * g r) ^ 2 - s) = s * ∑ r, (g r ^ 2 - 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow, Real.sq_sqrt hs.le]; ring
  rw [this]

theorem rowStat_le_measure (m d : ℕ) (w : Fin d → ℝ) (hs : 0 < ∑ i, w i ^ 2) (c : ℝ) :
    rowMeasure m d {X | c ≤ -rowStat w X} =
      Graph.GaussianQuadratic.standardGaussian m {g | c ≤ -((∑ i, w i ^ 2) * ∑ r, (g r ^ 2 - 1))} := by
  set s := ∑ i, w i ^ 2 with hsdef
  have hB : MeasurableSet {y : Fin m → ℝ | c ≤ -∑ r, (y r ^ 2 - s)} :=
    measurableSet_le measurable_const (by fun_prop)
  have := rowMeasure_transfer m d w hs _ hB
  have e1 : {X : Fin m → Fin d → ℝ | c ≤ -rowStat w X} =
      {X | (fun r => ∑ i, w i * X r i) ∈ {y : Fin m → ℝ | c ≤ -∑ r, (y r ^ 2 - s)}} := rfl
  rw [e1, this]
  congr 1
  ext g
  simp only [Set.mem_setOf_eq]
  have : ∑ r, ((Real.sqrt s * g r) ^ 2 - s) = s * ∑ r, (g r ^ 2 - 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow, Real.sq_sqrt hs.le]; ring
  rw [this]

/-- **Fixed-direction tail of the row statistic**: `P(|Σ_r((w·x_r)² − ‖w‖²)| ≥ t‖w‖²) ≤ 2e^(−t²/(16m))`
for `0 ≤ t ≤ 2m`. -/
theorem rowStat_tail (m d : ℕ) (hm : 0 < m) (w : Fin d → ℝ) (hs : 0 < ∑ i, w i ^ 2)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 2 * m) :
    (rowMeasure m d).real {X | t * ∑ i, w i ^ 2 ≤ |rowStat w X|} ≤
      2 * Real.exp (-(t ^ 2 / (16 * m))) := by
  set s := ∑ i, w i ^ 2 with hsdef
  have hsub : {X : Fin m → Fin d → ℝ | t * s ≤ |rowStat w X|} ⊆
      {X | t * s ≤ rowStat w X} ∪ {X | t * s ≤ -rowStat w X} := by
    intro X hX
    simp only [Set.mem_setOf_eq, Set.mem_union] at hX ⊢
    rcases le_abs'.1 hX with h | h
    · right; linarith
    · left; exact h
  have hup : (rowMeasure m d).real {X | t * s ≤ rowStat w X} ≤ Real.exp (-(t ^ 2 / (16 * m))) := by
    rw [Measure.real, rowStat_ge_measure m d w hs]
    have : {g : Fin m → ℝ | t * s ≤ s * ∑ r, (g r ^ 2 - 1)} = {g | t ≤ ∑ r, (g r ^ 2 - 1)} := by
      ext g; simp only [Set.mem_setOf_eq]; rw [mul_comm t s]; exact mul_le_mul_iff_right₀ hs
    rw [this]; exact chi_sum_upper_tail m hm t ht0 ht
  have hlo : (rowMeasure m d).real {X | t * s ≤ -rowStat w X} ≤ Real.exp (-(t ^ 2 / (16 * m))) := by
    rw [Measure.real, rowStat_le_measure m d w hs]
    have : {g : Fin m → ℝ | t * s ≤ -(s * ∑ r, (g r ^ 2 - 1))} = {g | t ≤ -∑ r, (g r ^ 2 - 1)} := by
      ext g; simp only [Set.mem_setOf_eq]
      rw [← mul_neg, mul_comm t s]; exact mul_le_mul_iff_right₀ hs
    rw [this]
    refine (chi_sum_lower_tail m hm t ht0).trans (Real.exp_le_exp.2 ?_)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have : t ^ 2 / (16 * m) ≤ t ^ 2 / (8 * m) := by
      apply div_le_div_of_nonneg_left (sq_nonneg t) (by positivity); linarith
    linarith
  calc _ ≤ (rowMeasure m d).real ({X | t * s ≤ rowStat w X} ∪ {X | t * s ≤ -rowStat w X}) :=
        measureReal_mono hsub
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith)

/-! ## Step 10: from a grid to the whole sphere (deterministic) -/

section quadform
variable {d : ℕ}

/-- The bilinear form of a matrix `A`. -/
def bf (A : Fin d → Fin d → ℝ) (a b : Fin d → ℝ) : ℝ := ∑ j, ∑ k, a j * A j k * b k

/-- Its quadratic form. -/
def qf (A : Fin d → Fin d → ℝ) (a : Fin d → ℝ) : ℝ := bf A a a

theorem bf_comm (A : Fin d → Fin d → ℝ) (hA : ∀ j k, A j k = A k j) (a b : Fin d → ℝ) :
    bf A a b = bf A b a := by
  unfold bf
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA j k]; ring

theorem bf_add_left (A : Fin d → Fin d → ℝ) (a a' b : Fin d → ℝ) :
    bf A (a + a') b = bf A a b + bf A a' b := by
  unfold bf; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem bf_sub_left (A : Fin d → Fin d → ℝ) (a a' b : Fin d → ℝ) :
    bf A (a - a') b = bf A a b - bf A a' b := by
  unfold bf; simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem bf_add_right (A : Fin d → Fin d → ℝ) (a b b' : Fin d → ℝ) :
    bf A a (b + b') = bf A a b + bf A a b' := by
  unfold bf; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem bf_sub_right (A : Fin d → Fin d → ℝ) (a b b' : Fin d → ℝ) :
    bf A a (b - b') = bf A a b - bf A a b' := by
  unfold bf; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem bf_smul_left (A : Fin d → Fin d → ℝ) (c : ℝ) (a b : Fin d → ℝ) :
    bf A (c • a) b = c * bf A a b := by
  unfold bf; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem bf_smul_right (A : Fin d → Fin d → ℝ) (c : ℝ) (a b : Fin d → ℝ) :
    bf A a (c • b) = c * bf A a b := by
  unfold bf; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- Difference of quadratic forms: `q(u) − q(g) = B(u − g, u + g)`. -/
theorem qf_sub_qf (A : Fin d → Fin d → ℝ) (hA : ∀ j k, A j k = A k j) (u g : Fin d → ℝ) :
    qf A u - qf A g = bf A (u - g) (u + g) := by
  unfold qf
  rw [bf_sub_left, bf_add_right, bf_add_right, bf_comm A hA g u]; ring

theorem qf_smul (A : Fin d → Fin d → ℝ) (c : ℝ) (a : Fin d → ℝ) :
    qf A (c • a) = c ^ 2 * qf A a := by
  unfold qf; rw [bf_smul_left, bf_smul_right]; ring

theorem qf_polar (A : Fin d → Fin d → ℝ) (hA : ∀ j k, A j k = A k j) (a b : Fin d → ℝ) :
    4 * bf A a b = qf A (a + b) - qf A (a - b) := by
  unfold qf
  rw [bf_add_left, bf_add_right, bf_add_right, bf_sub_left, bf_sub_right, bf_sub_right,
    bf_comm A hA b a]; ring

/-- Homogeneity: `|q(a)| ≤ M ‖a‖²` once `|q| ≤ M` on the unit sphere. -/
theorem qf_le_of_sphere (A : Fin d → Fin d → ℝ) {M : ℝ}
    (hM : ∀ u : Fin d → ℝ, enorm u = 1 → |qf A u| ≤ M) (a : Fin d → ℝ) :
    |qf A a| ≤ M * enorm a ^ 2 := by
  by_cases ha : enorm a = 0
  · have : a = 0 := by
      have h0 : Graph.RadialGaussianStein.sqRadius a = 0 := by rw [sqn_eq, ha]; simp
      funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).1 h0 j (Finset.mem_univ j)
      simpa using this
    subst this; rw [ha]; simp [qf, bf]
  · have hpos : 0 < enorm a := lt_of_le_of_ne (enorm_nonneg a) (Ne.symm ha)
    have hu : enorm ((enorm a)⁻¹ • a) = 1 := by
      rw [enorm_smul, abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']
    have h := hM _ hu
    rw [qf_smul, abs_mul, abs_of_nonneg (sq_nonneg _)] at h
    have e : ((enorm a)⁻¹) ^ 2 * enorm a ^ 2 = 1 := by field_simp
    calc |qf A a| = (enorm a ^ 2) * ((enorm a)⁻¹ ^ 2 * |qf A a|) := by
          field_simp
      _ ≤ enorm a ^ 2 * M := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := mul_comm _ _

theorem sqn_add_sqn (a b : Fin d → ℝ) : Graph.RadialGaussianStein.sqRadius (a + b) + Graph.RadialGaussianStein.sqRadius (a - b) = 2 * Graph.RadialGaussianStein.sqRadius a + 2 * Graph.RadialGaussianStein.sqRadius b := by
  unfold Graph.RadialGaussianStein.sqRadius
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]; ring

theorem bf_zero_left (A : Fin d → Fin d → ℝ) (b : Fin d → ℝ) : bf A 0 b = 0 := by simp [bf]
theorem bf_zero_right (A : Fin d → Fin d → ℝ) (a : Fin d → ℝ) : bf A a 0 = 0 := by simp [bf]

theorem enorm_eq_zero {a : Fin d → ℝ} (h : enorm a = 0) : a = 0 := by
  have h0 : Graph.RadialGaussianStein.sqRadius a = 0 := by rw [sqn_eq, h]; simp
  funext j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).1 h0 j (Finset.mem_univ j)
  simpa using this

theorem bf_le_of_sphere (A : Fin d → Fin d → ℝ) (hA : ∀ j k, A j k = A k j) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u : Fin d → ℝ, enorm u = 1 → |qf A u| ≤ M) (a b : Fin d → ℝ) :
    |bf A a b| ≤ M * (enorm a * enorm b) := by
  by_cases ha : enorm a = 0
  · rw [enorm_eq_zero ha, bf_zero_left, abs_zero]
    exact mul_nonneg hM0 (mul_nonneg (enorm_nonneg _) (enorm_nonneg _))
  by_cases hb : enorm b = 0
  · rw [enorm_eq_zero hb, bf_zero_right, abs_zero]
    exact mul_nonneg hM0 (mul_nonneg (enorm_nonneg _) (enorm_nonneg _))
  have hpa : 0 < enorm a := lt_of_le_of_ne (enorm_nonneg a) (Ne.symm ha)
  have hpb : 0 < enorm b := lt_of_le_of_ne (enorm_nonneg b) (Ne.symm hb)
  set c : ℝ := Real.sqrt (enorm b / enorm a) with hc
  have hcpos : 0 < c := Real.sqrt_pos.2 (div_pos hpb hpa)
  have hc2 : c ^ 2 = enorm b / enorm a := Real.sq_sqrt (div_pos hpb hpa).le
  set a' := c • a with ha'
  set b' := c⁻¹ • b with hb'
  have hbf : bf A a' b' = bf A a b := by
    rw [ha', hb', bf_smul_left, bf_smul_right, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
  have hna : enorm a' ^ 2 = enorm a * enorm b := by
    rw [ha', enorm_smul, abs_of_pos hcpos, mul_pow, hc2]; field_simp
  have hnb : enorm b' ^ 2 = enorm a * enorm b := by
    rw [hb', enorm_smul, abs_of_pos (inv_pos.2 hcpos), mul_pow, inv_pow, hc2]; field_simp
  have h1 := qf_le_of_sphere A hM (a' + b')
  have h2 := qf_le_of_sphere A hM (a' - b')
  have hp := qf_polar A hA a' b'
  have hpar : enorm (a' + b') ^ 2 + enorm (a' - b') ^ 2 = 2 * enorm a' ^ 2 + 2 * enorm b' ^ 2 := by
    rw [← sqn_eq, ← sqn_eq, ← sqn_eq, ← sqn_eq]; exact sqn_add_sqn a' b'
  have : 4 * |bf A a' b'| ≤ 4 * (M * (enorm a * enorm b)) := by
    calc 4 * |bf A a' b'| = |4 * bf A a' b'| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      _ = |qf A (a' + b') - qf A (a' - b')| := by rw [hp]
      _ ≤ |qf A (a' + b')| + |qf A (a' - b')| := abs_sub _ _
      _ ≤ M * enorm (a' + b') ^ 2 + M * enorm (a' - b') ^ 2 := add_le_add h1 h2
      _ = M * (2 * enorm a' ^ 2 + 2 * enorm b' ^ 2) := by rw [← hpar]; ring
      _ = _ := by rw [hna, hnb]; ring
  rw [hbf] at this; linarith

theorem isCompact_sphere' : IsCompact {u : Fin d → ℝ | enorm u = 1} := by
  have hcl : IsClosed {u : Fin d → ℝ | enorm u = 1} := by
    have hc : Continuous fun u : Fin d → ℝ => Graph.RadialGaussianStein.sqRadius u := by unfold Graph.RadialGaussianStein.sqRadius; fun_prop
    have : {u : Fin d → ℝ | enorm u = 1} = {u | Graph.RadialGaussianStein.sqRadius u = 1} := by
      ext u; simp only [Set.mem_setOf_eq, sqn_eq]
      constructor
      · intro h; rw [h]; norm_num
      · intro h
        have : enorm u ^ 2 = 1 := h
        nlinarith [enorm_nonneg u]
    rw [this]; exact isClosed_eq hc continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun u hu => ?_⟩
  simp only [Set.mem_setOf_eq] at hu
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h1 : u i ^ 2 ≤ Graph.RadialGaussianStein.sqRadius u := by
    unfold Graph.RadialGaussianStein.sqRadius; exact Finset.single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : Graph.RadialGaussianStein.sqRadius u = 1 := by rw [sqn_eq, hu]; norm_num
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (u i), abs_nonneg (u i)]

theorem enorm_neg' (a : Fin d → ℝ) : enorm (-a) = enorm a := by
  have := enorm_smul (-1) a
  simpa using this

theorem grid_to_sphere (A : Fin d → Fin d → ℝ) (hA : ∀ j k, A j k = A k j) (hd : 0 < d)
    (G : Set (Fin d → ℝ)) (η b : ℝ) (hη : 0 ≤ η) (hη1 : 2 * η + η ^ 2 < 1)
    (hnet : ∀ u : Fin d → ℝ, enorm u = 1 → ∃ g ∈ G, enorm (u - g) ≤ η)
    (hG : ∀ g ∈ G, |qf A g| ≤ b) :
    ∀ u : Fin d → ℝ, enorm u = 1 → |qf A u| ≤ b / (1 - 2 * η - η ^ 2) := by
  have hne : ({u : Fin d → ℝ | enorm u = 1}).Nonempty := by
    refine ⟨Pi.single ⟨0, hd⟩ 1, ?_⟩
    simp only [Set.mem_setOf_eq]
    have : Graph.RadialGaussianStein.sqRadius (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : Fin d → ℝ) = 1 := by
      unfold Graph.RadialGaussianStein.sqRadius; simp [Pi.single_apply]
    rw [sqn_eq] at this
    nlinarith [enorm_nonneg (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : Fin d → ℝ)]
  have hcont : ContinuousOn (fun u => |qf A u|) {u : Fin d → ℝ | enorm u = 1} := by
    refine Continuous.continuousOn ?_
    unfold qf bf; fun_prop
  obtain ⟨us, hus, hmax⟩ := isCompact_sphere'.exists_isMaxOn hne hcont
  set M := |qf A us| with hMdef
  have hM : ∀ u : Fin d → ℝ, enorm u = 1 → |qf A u| ≤ M := fun u hu => hmax hu
  have hM0 : 0 ≤ M := abs_nonneg _
  obtain ⟨g, hgG, hg⟩ := hnet us hus
  have hdiff : |qf A us - qf A g| ≤ M * (η * (2 + η)) := by
    rw [qf_sub_qf A hA]
    refine (bf_le_of_sphere A hA hM0 hM _ _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    have h1 : enorm (us + g) ≤ 2 + η := by
      have : us + g = (2 : ℝ) • us + (-(us - g)) := by
        funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [this]
      refine (enorm_add _ _).trans ?_
      rw [enorm_smul, enorm_neg', hus]
      norm_num; linarith
    exact mul_le_mul hg h1 (enorm_nonneg _) hη
  have hM1 : M ≤ b + M * (η * (2 + η)) := by
    have : M = |qf A us| := rfl
    calc M = |qf A g + (qf A us - qf A g)| := by rw [add_sub_cancel]
      _ ≤ |qf A g| + |qf A us - qf A g| := abs_add_le _ _
      _ ≤ b + M * (η * (2 + η)) := add_le_add (hG g hgG) hdiff
  have hpos : 0 < 1 - 2 * η - η ^ 2 := by linarith
  intro u hu
  refine (hM u hu).trans ?_
  rw [le_div_iff₀ hpos]; nlinarith

end quadform

/-! ## Step 11: the coordinate grid -/

section grid
variable {d : ℕ}

/-- The grid point of a tuple of indices in `Fin (2L+1)`. -/
noncomputable def gridPt (L : ℕ) (k : Fin d → Fin (2 * L + 1)) : Fin d → ℝ :=
  fun i => (((k i : ℕ) : ℝ) - L) / L

/-- The grid of mesh `1/L` in `[−1,1]^d`. -/
noncomputable def gridSet (L : ℕ) : Finset (Fin d → ℝ) := Finset.univ.image (gridPt L)

theorem card_gridSet_le (L : ℕ) : (gridSet (d := d) L).card ≤ (2 * L + 1) ^ d := by
  unfold gridSet
  refine Finset.card_image_le.trans ?_
  simp

theorem exists_grid_near (L : ℕ) (hL : 0 < L) (u : Fin d → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    ∃ g ∈ gridSet (d := d) L, ∀ i, |u i - g i| ≤ 1 / (2 * L) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hk : ∀ i : Fin d, ∃ n : Fin (2 * L + 1), |u i - (((n : ℕ) : ℝ) - L) / L| ≤ 1 / (2 * L) := by
    intro i
    have hx0 : 0 ≤ (L : ℝ) * u i + L + 1 / 2 := by
      have := (abs_le.1 (hu i)).1; nlinarith
    set N : ℕ := ⌊(L : ℝ) * u i + L + 1 / 2⌋₊ with hN
    have h1 : (N : ℝ) ≤ L * u i + L + 1 / 2 := Nat.floor_le hx0
    have h2 : L * u i + L + 1 / 2 < N + 1 := Nat.lt_floor_add_one _
    have hup := (abs_le.1 (hu i)).2
    have hlt : N < 2 * L + 1 := by
      have : (N : ℝ) < 2 * L + 1 := by nlinarith
      exact_mod_cast this
    refine ⟨⟨N, hlt⟩, ?_⟩
    simp only
    have e : u i - (((N : ℕ) : ℝ) - L) / L = (L * u i + L - N) / L := by field_simp; ring
    rw [e, abs_div, abs_of_pos hLr]
    have hb : |(L : ℝ) * u i + L - N| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    calc |(L : ℝ) * u i + L - N| / L ≤ (1 / 2) / L := div_le_div_of_nonneg_right hb hLr.le
      _ = 1 / (2 * L) := by field_simp
  choose n hn using hk
  exact ⟨gridPt L n, Finset.mem_image_of_mem _ (Finset.mem_univ _), hn⟩

theorem abs_le_one_of_enorm {u : Fin d → ℝ} (hu : enorm u = 1) (i : Fin d) : |u i| ≤ 1 := by
  have h1 : u i ^ 2 ≤ Graph.RadialGaussianStein.sqRadius u := by
    unfold Graph.RadialGaussianStein.sqRadius; exact Finset.single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [sqn_eq, hu] at h1
  nlinarith [sq_abs (u i), abs_nonneg (u i)]

/-- The grid of mesh `1/⌈2√d⌉` is a `1/4`-net of the unit sphere. -/
theorem exists_grid_near_enorm (hd : 0 < d) (u : Fin d → ℝ) (hu : enorm u = 1) :
    ∃ g ∈ gridSet (d := d) ⌈2 * Real.sqrt d⌉₊, enorm (u - g) ≤ 1 / 4 := by
  set L : ℕ := ⌈2 * Real.sqrt d⌉₊ with hL
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hdr
  have hLge : 2 * Real.sqrt d ≤ L := Nat.le_ceil _
  have hLpos : 0 < L := by
    have : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hLge
    exact_mod_cast this
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  obtain ⟨g, hg, hgn⟩ := exists_grid_near L hLpos u (abs_le_one_of_enorm hu)
  refine ⟨g, hg, ?_⟩
  have h2L : (4 : ℝ) * d ≤ (L : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hLge 2
    rw [mul_pow, Real.sq_sqrt hdr.le] at this; linarith
  have hsq : Graph.RadialGaussianStein.sqRadius (u - g) ≤ 1 / 16 := by
    unfold Graph.RadialGaussianStein.sqRadius
    calc ∑ i, (u - g) i ^ 2 ≤ ∑ _i : Fin d, (1 / (2 * (L : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [Pi.sub_apply]
          exact (sq_le_sq' (by linarith [abs_le.1 (hgn i)]) (abs_le.1 (hgn i)).2)
      _ = d * (1 / (2 * (L : ℝ))) ^ 2 := by simp
      _ ≤ 1 / 16 := by
          rw [div_pow, mul_pow, one_pow]
          rw [show (d : ℝ) * (1 / (2 ^ 2 * (L : ℝ) ^ 2)) = d / (4 * L ^ 2) by ring]
          rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [sqn_eq] at hsq
  nlinarith [enorm_nonneg (u - g)]

end grid

/-! ## Step 12: the Wishart edge -/

/-- `A_X = Σ_r x_r x_rᵀ − m I`. -/
noncomputable def rowMat {m d : ℕ} (X : Fin m → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun j k => ∑ r, X r j * X r k - (if j = k then (m : ℝ) else 0)

theorem rowMat_symm {m d : ℕ} (X : Fin m → Fin d → ℝ) (j k : Fin d) :
    rowMat X j k = rowMat X k j := by
  unfold rowMat
  simp only [mul_comm (X _ j), eq_comm]

theorem rowStat_eq_qf {m d : ℕ} (w : Fin d → ℝ) (X : Fin m → Fin d → ℝ) :
    rowStat w X = qf (rowMat X) w := by
  unfold rowStat qf bf rowMat
  have h1 : ∀ r : Fin m, (∑ i, w i * X r i) ^ 2 = ∑ j, ∑ k, w j * (X r j * X r k) * w k := by
    intro r; rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ j, ∑ k, w j * (∑ r, X r j * X r k - (if j = k then (m : ℝ) else 0)) * w k =
      ∑ j, ∑ k, ∑ r, w j * (X r j * X r k) * w k - ∑ j, ∑ k, w j * (if j = k then (m : ℝ) else 0) * w k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  have h3 : ∑ j, ∑ k, w j * (if j = k then (m : ℝ) else 0) * w k = m * ∑ i, w i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Finset.sum_ite_eq, mul_comm, sq, mul_assoc, mul_left_comm]
  rw [h2, h3]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- **Wishart edge.** For `m` independent standard Gaussian rows in `ℝᵈ` and `0 ≤ t ≤ 2m`, with
probability at least `1 − (2⌈2√d⌉+1)^d · 2e^(−t²/(16m))`, every unit `u` has
`|Σ_r ((u·x_r)² − 1)| ≤ 4t`. With `t² = 16m(d·log(2⌈2√d⌉+1) + log(2/δ))` this is `4t ≈ √(m d log d)`. -/
theorem wishart_edge (m d : ℕ) (hm : 0 < m) (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 2 * m) :
    (rowMeasure m d).real {X | ∃ u : Fin d → ℝ, enorm u = 1 ∧ 4 * t < |qf (rowMat X) u|} ≤
      ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-(t ^ 2 / (16 * m)))) := by
  classical
  set L : ℕ := ⌈2 * Real.sqrt d⌉₊ with hL
  set Gs : Finset (Fin d → ℝ) := (gridSet (d := d) L).filter (fun g => enorm g ≤ 5 / 4 ∧ 0 < Graph.RadialGaussianStein.sqRadius g) with hGs
  have hsub : {X : Fin m → Fin d → ℝ | ∃ u : Fin d → ℝ, enorm u = 1 ∧ 4 * t < |qf (rowMat X) u|} ⊆
      ⋃ g ∈ Gs, {X | t * ∑ i, g i ^ 2 ≤ |rowStat g X|} := by
    intro X hX
    obtain ⟨u, hu, hbig⟩ := hX
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_le] at hnot
    have hnet : ∀ v : Fin d → ℝ, enorm v = 1 → ∃ g ∈ (↑Gs : Set (Fin d → ℝ)), enorm (v - g) ≤ 1 / 4 := by
      intro v hv
      obtain ⟨g, hg, hgn⟩ := exists_grid_near_enorm hd v hv
      refine ⟨g, ?_, hgn⟩
      have hg1 : enorm g ≤ 5 / 4 := by
        have : g = v + (-(v - g)) := by funext i; simp
        have h := enorm_add v (-(v - g))
        rw [← this, enorm_neg', hv] at h; linarith
      have hg2 : 3 / 4 ≤ enorm g := by
        have : v = g + (v - g) := by funext i; simp
        have h := enorm_add g (v - g)
        rw [← this, hv] at h; linarith
      simp only [hGs, Finset.coe_filter, Set.mem_setOf_eq]
      refine ⟨hg, hg1, ?_⟩
      rw [sqn_eq]; nlinarith
    have hG : ∀ g ∈ (↑Gs : Set (Fin d → ℝ)), |qf (rowMat X) g| ≤ t * (25 / 16) := by
      intro g hg
      simp only [hGs, Finset.coe_filter, Set.mem_setOf_eq] at hg
      obtain ⟨hgg, hg1, hg2⟩ := hg
      have h1 := hnot g (by simp only [hGs, Finset.mem_filter]; exact ⟨hgg, hg1, hg2⟩)
      rw [← rowStat_eq_qf]
      have hs : ∑ i, g i ^ 2 ≤ 25 / 16 := by
        have : ∑ i, g i ^ 2 = Graph.RadialGaussianStein.sqRadius g := rfl
        rw [this, sqn_eq]; nlinarith [enorm_nonneg g]
      nlinarith
    have := grid_to_sphere (rowMat X) (rowMat_symm X) hd ↑Gs (1 / 4) (t * (25 / 16)) (by norm_num)
      (by norm_num) hnet hG u hu
    have e : t * (25 / 16) / (1 - 2 * (1 / 4) - (1 / 4) ^ 2) = t * (25 / 7) := by ring
    rw [e] at this
    linarith
  calc _ ≤ (rowMeasure m d).real (⋃ g ∈ Gs, {X | t * ∑ i, g i ^ 2 ≤ |rowStat g X|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ g ∈ Gs, (rowMeasure m d).real {X | t * ∑ i, g i ^ 2 ≤ |rowStat g X|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ g ∈ Gs, 2 * Real.exp (-(t ^ 2 / (16 * m))) := by
        refine Finset.sum_le_sum fun g hg => ?_
        simp only [hGs, Finset.mem_filter] at hg
        exact rowStat_tail m d hm g hg.2.2 t ht0 ht
    _ = Gs.card * (2 * Real.exp (-(t ^ 2 / (16 * m)))) := by simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : Gs.card ≤ (gridSet (d := d) L).card := Finset.card_filter_le _ _
        have h2 := card_gridSet_le (d := d) L
        have : Gs.card ≤ (2 * L + 1) ^ d := h1.trans h2
        exact_mod_cast this

end EllipsoidFitting.Roadmap
