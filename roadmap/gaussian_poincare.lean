import roadmap.gaussian_rotation
import model.invariance

/-!
# Gaussian poincare

This module collects the following parts, each in its own section:

- `gaussian_poincare`: The Gaussian Poincaré inequality
- `gaussian_poincare_sample`: The Gaussian Poincaré inequality for the sample
-/

/-! ## `gaussian_poincare` -/

section

/-! # The Gaussian Poincaré inequality

For `f ∈ C¹(ℝⁿ)` with `f` and its gradient square-integrable against the standard Gaussian,
`Var f ≤ (π²/8) E |∇f|²`. The proof is the Maurey–Pisier interpolation of `gaussian_rotation.lean`:
`Var f = ½ E (f X − f Y)²` for an independent copy, `f X − f Y` is the integral of `Df` along the
quarter circle, Cauchy–Schwarz in the angle, and rotation invariance of the pair. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EllipsoidFitting.Roadmap

/-- The squared gradient norm, in coordinates. -/
noncomputable def gradSq {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2

section moments

variable (n : ℕ)

theorem memLp_coord (i : Fin n) : MemLp (fun y : Fin n → ℝ => y i) 2 (Graph.GaussianQuadratic.standardGaussian n) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)
  exact h

theorem integrable_coord_mul (i j : Fin n) :
    Integrable (fun y : Fin n → ℝ => y i * y j) (Graph.GaussianQuadratic.standardGaussian n) :=
  (memLp_coord n i).integrable_mul (memLp_coord n j)

theorem integral_coord (i : Fin n) : ∫ y : Fin n → ℝ, y i ∂Graph.GaussianQuadratic.standardGaussian n = 0 := by
  have := integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
    (f := fun x : ℝ => x) aestronglyMeasurable_id
  simpa [Graph.GaussianQuadratic.standardGaussian] using this.trans integral_id_gaussianReal

theorem integral_coord_sq (i : Fin n) : ∫ y : Fin n → ℝ, y i * y i ∂Graph.GaussianQuadratic.standardGaussian n = 1 := by
  have := integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
    (f := fun x : ℝ => x * x) (by fun_prop)
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at hv
  simp only [id] at hv
  rw [integral_id_gaussianReal] at hv
  simp only [sub_zero] at hv
  have hv' : ∫ x : ℝ, x * x ∂gaussianReal 0 1 = 1 := by simpa [pow_two] using hv
  unfold Graph.GaussianQuadratic.standardGaussian
  rw [this, hv']

theorem integral_coord_mul_ne {i j : Fin n} (h : i ≠ j) :
    ∫ y : Fin n → ℝ, y i * y j ∂Graph.GaussianQuadratic.standardGaussian n = 0 := by
  have hind := iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (X := fun _ => (fun x : ℝ => x)) (fun _ => aemeasurable_id)
  have h2 := (hind.indepFun h).integral_mul_eq_mul_integral
    (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable
  have h0 : ∫ ω : Fin n → ℝ, ω i ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) = 0 :=
    integral_coord n i
  rw [h0, zero_mul] at h2
  exact h2

/-- `∫ (ℓ y)² = ∑ ℓ(eᵢ)²`: the second moment of a linear functional. -/
theorem integral_clm_sq (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) :
    ∫ y, (ℓ y) ^ 2 ∂Graph.GaussianQuadratic.standardGaussian n = ∑ i, (ℓ (Pi.single i 1)) ^ 2 := by
  have hexp : ∀ y : Fin n → ℝ, (ℓ y) ^ 2 =
      ∑ i, ∑ j, (ℓ (Pi.single i 1) * ℓ (Pi.single j 1)) * (y i * y j) := by
    intro y
    rw [pow_two]
    conv_lhs => rw [clm_eq_sum n ℓ y]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hfun : (fun y => (ℓ y) ^ 2) = fun y => ∑ i, ∑ j,
      (ℓ (Pi.single i 1) * ℓ (Pi.single j 1)) * (y i * y j) := funext hexp
  rw [hfun]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_coord_mul n i j).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (integrable_coord_mul n i j).const_mul _)]
  simp_rw [integral_const_mul]
  rw [Finset.sum_eq_single i]
  · rw [integral_coord_sq]; ring
  · intro j _ hj; rw [integral_coord_mul_ne n (Ne.symm hj)]; ring
  · simp

theorem integrable_clm_sq (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) :
    Integrable (fun y => (ℓ y) ^ 2) (Graph.GaussianQuadratic.standardGaussian n) := by
  have hexp : ∀ y : Fin n → ℝ, (ℓ y) ^ 2 =
      ∑ i, ∑ j, (ℓ (Pi.single i 1) * ℓ (Pi.single j 1)) * (y i * y j) := by
    intro y
    rw [pow_two]
    conv_lhs => rw [clm_eq_sum n ℓ y]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hfun : (fun y => (ℓ y) ^ 2) = fun y => ∑ i, ∑ j,
      (ℓ (Pi.single i 1) * ℓ (Pi.single j 1)) * (y i * y j) := funext hexp
  rw [hfun]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_coord_mul n i j).const_mul _

end moments

/-! ## Cauchy–Schwarz over the quarter circle -/

open Real in
theorem sq_jensen_interval (h : ℝ → ℝ) (hc : Continuous h) :
    (∫ θ in (0 : ℝ)..(π / 2), h θ) ^ 2 ≤ (π / 2) * ∫ θ in (0 : ℝ)..(π / 2), (h θ) ^ 2 := by
  have hpi : 0 < π / 2 := by linarith [Real.pi_pos]
  have hvol : (MeasureTheory.volume (Set.Ioc (0 : ℝ) (π / 2))).toReal = π / 2 := by
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hint : ∀ g : ℝ → ℝ, Continuous g → IntegrableOn g (Set.Ioc (0 : ℝ) (π / 2)) :=
    fun g hg => (hg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have key := ConvexOn.map_set_average_le (μ := MeasureTheory.volume) (s := Set.univ)
    (t := Set.Ioc (0 : ℝ) (π / 2)) (g := fun t : ℝ => t ^ 2) (f := h)
    (Even.convexOn_pow (by decide)) (continuous_pow 2).continuousOn isClosed_univ
    (by rw [Ne, Real.volume_Ioc]; simp; linarith) (by simp)
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (hint h hc)
    (hint _ (hc.pow 2))
  have hvol' : MeasureTheory.volume.real (Set.Ioc (0 : ℝ) (π / 2)) = π / 2 := hvol
  simp only [MeasureTheory.setAverage_eq, hvol', smul_eq_mul] at key
  rw [intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le hpi.le]
  set I := ∫ θ in Set.Ioc (0 : ℝ) (π / 2), h θ
  set J := ∫ θ in Set.Ioc (0 : ℝ) (π / 2), (h θ) ^ 2
  have e : I ^ 2 = (π / 2) ^ 2 * ((π / 2)⁻¹ * I) ^ 2 := by field_simp
  rw [e]
  calc (π / 2) ^ 2 * ((π / 2)⁻¹ * I) ^ 2 ≤ (π / 2) ^ 2 * ((π / 2)⁻¹ * J) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (π / 2) * J := by field_simp

/-! ## Rotation invariance of the squared directional derivative -/

section pair

variable {n : ℕ} {f : (Fin n → ℝ) → ℝ}

theorem measurable_Hfun_sq (hf : ContDiff ℝ 1 f) :
    Measurable (fun q : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) => ENNReal.ofReal ((Hfun f q) ^ 2)) :=
  ENNReal.measurable_ofReal.comp (((Hfun_continuous hf).pow 2).measurable)

theorem lintegral_Hfun_sq (hf : ContDiff ℝ 1 f) (θ : ℝ) :
    ∫⁻ p, ENNReal.ofReal ((Hfun f (θ, p)) ^ 2) ∂((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) =
      ∫⁻ x, ENNReal.ofReal (gradSq f x) ∂Graph.GaussianQuadratic.standardGaussian n := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hFc : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => (fderiv ℝ f p.1 p.2) ^ 2 :=
    ((hc.comp continuous_fst).clm_apply continuous_snd).pow 2
  have hmp := rotPair_measurePreserving n (Real.sin θ) (Real.cos θ)
    (by rw [Real.sin_sq_add_cos_sq])
  have hm : Measurable fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      ENNReal.ofReal ((fderiv ℝ f q.1 q.2) ^ 2) := ENNReal.measurable_ofReal.comp hFc.measurable
  have e1 := hmp.lintegral_comp hm
  have e2 : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
      ENNReal.ofReal ((Hfun f (θ, p)) ^ 2) =
        ENNReal.ofReal ((fderiv ℝ f (rotPair n (Real.sin θ) (Real.cos θ) p).1
          (rotPair n (Real.sin θ) (Real.cos θ) p).2) ^ 2) := fun p => rfl
  simp_rw [e2]
  rw [e1, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_clm_sq n (fderiv ℝ f x))
    (Filter.Eventually.of_forall fun y => sq_nonneg _), integral_clm_sq]
  rfl

end pair

/-! ## The inequality -/

section main

variable {n : ℕ} {f : (Fin n → ℝ) → ℝ}

theorem gradSq_nonneg (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : 0 ≤ gradSq f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integrable_of_sq (hf : ContDiff ℝ 1 f) (hf2 : Integrable (fun x => f x ^ 2) (Graph.GaussianQuadratic.standardGaussian n)) :
    Integrable f (Graph.GaussianQuadratic.standardGaussian n) :=
  ((memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).2 hf2).integrable one_le_two

/-- `E (f X − f Y)² = 2 Var f` for an independent copy `Y`. -/
theorem pair_variance (hf : ContDiff ℝ 1 f) (hf2 : Integrable (fun x => f x ^ 2) (Graph.GaussianQuadratic.standardGaussian n)) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (f p.1 - f p.2) ^ 2)
        ((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) ∧
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ), (f p.1 - f p.2) ^ 2 ∂((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) =
        2 * ∫ x, (f x - ∫ y, f y ∂Graph.GaussianQuadratic.standardGaussian n) ^ 2 ∂Graph.GaussianQuadratic.standardGaussian n := by
  have hfi := integrable_of_sq hf hf2
  set m := ∫ y, f y ∂Graph.GaussianQuadratic.standardGaussian n with hm
  set g : (Fin n → ℝ) → ℝ := fun x => f x - m with hgdef
  have hgi : Integrable g (Graph.GaussianQuadratic.standardGaussian n) := hfi.sub (integrable_const m)
  have hg2 : Integrable (fun x => g x ^ 2) (Graph.GaussianQuadratic.standardGaussian n) := by
    have : (fun x => g x ^ 2) = fun x => f x ^ 2 - 2 * m * f x + m ^ 2 := by
      ext x; simp only [hgdef]; ring
    rw [this]
    exact (hf2.sub (hfi.const_mul _)).add (integrable_const _)
  have hA := hg2.mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) (Graph.GaussianQuadratic.standardGaussian n))
  have hB := (integrable_const (1 : ℝ) : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) (Graph.GaussianQuadratic.standardGaussian n)).mul_prod hg2
  have hC := hgi.mul_prod hgi
  have hfun : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (f p.1 - f p.2) ^ 2) = fun p =>
      (g p.1 ^ 2 * 1 + 1 * g p.2 ^ 2) - 2 * (g p.1 * g p.2) := by
    ext p; simp only [hgdef]; ring
  have hg0 : ∫ x, g x ∂Graph.GaussianQuadratic.standardGaussian n = 0 := by
    simp only [hgdef]; rw [integral_sub hfi (integrable_const m)]; simp [hm]
  rw [hfun]
  have hAB : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => g p.1 ^ 2 * 1 + 1 * g p.2 ^ 2)
      ((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) := hA.add hB
  refine ⟨hAB.sub (hC.const_mul 2), ?_⟩
  have i1 : ∫ p : (Fin n → ℝ) × (Fin n → ℝ), g p.1 ^ 2 * 1 ∂((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) =
      ∫ x, g x ^ 2 ∂Graph.GaussianQuadratic.standardGaussian n := by
    rw [integral_prod_mul (fun x => g x ^ 2) (fun _ => (1 : ℝ))]; simp
  have i2 : ∫ p : (Fin n → ℝ) × (Fin n → ℝ), 1 * g p.2 ^ 2 ∂((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) =
      ∫ x, g x ^ 2 ∂Graph.GaussianQuadratic.standardGaussian n := by
    rw [integral_prod_mul (fun _ => (1 : ℝ)) (fun x => g x ^ 2)]; simp
  have i3 : ∫ p : (Fin n → ℝ) × (Fin n → ℝ), g p.1 * g p.2 ∂((Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n)) = 0 := by
    rw [integral_prod_mul g g, hg0]; simp
  rw [integral_sub hAB (hC.const_mul 2), integral_add hA hB, i1, i2, integral_const_mul, i3]
  simp only [hgdef]
  ring

/-- **Gaussian Poincaré inequality**, with constant `π²/8`:
`Var f ≤ (π²/8) E |∇f|²` for `f ∈ C¹` with `f` and `|∇f|` square-integrable.

Paper: not in the paper; a standard tool (Maurey–Pisier interpolation), here for the roadmap. -/
theorem gaussian_poincare (hf : ContDiff ℝ 1 f)
    (hf2 : Integrable (fun x => f x ^ 2) (Graph.GaussianQuadratic.standardGaussian n)) (hg : Integrable (gradSq f) (Graph.GaussianQuadratic.standardGaussian n)) :
    ∫ x, (f x - ∫ y, f y ∂Graph.GaussianQuadratic.standardGaussian n) ^ 2 ∂Graph.GaussianQuadratic.standardGaussian n ≤
      (Real.pi ^ 2 / 8) * ∫ x, gradSq f x ∂Graph.GaussianQuadratic.standardGaussian n := by
  obtain ⟨hpi, hpe⟩ := pair_variance hf hf2
  have hπ := Real.pi_pos
  have hc0 : 0 < Real.pi / 2 := by linarith
  set μ2 := (Graph.GaussianQuadratic.standardGaussian n).prod (Graph.GaussianQuadratic.standardGaussian n) with hμ2
  set ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2)) with hν
  set E : ℝ := ∫ x, gradSq f x ∂Graph.GaussianQuadratic.standardGaussian n with hE
  have hE0 : 0 ≤ E := integral_nonneg (gradSq_nonneg f)
  have hEl : ∫⁻ x, ENNReal.ofReal (gradSq f x) ∂Graph.GaussianQuadratic.standardGaussian n = ENNReal.ofReal E :=
    (ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall (gradSq_nonneg f))).symm
  have hν1 : ν Set.univ = ENNReal.ofReal (Real.pi / 2) := by
    rw [hν, Measure.restrict_apply_univ, Real.volume_Ioc]; congr 1; ring
  -- pointwise bound
  have hpt : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
      ENNReal.ofReal ((f p.1 - f p.2) ^ 2) ≤
        ENNReal.ofReal (Real.pi / 2) * ∫⁻ θ, ENNReal.ofReal ((Hfun f (θ, p)) ^ 2) ∂ν := by
    intro p
    have hH : Continuous fun θ : ℝ => Hfun f (θ, p) := (Hfun_continuous hf).comp (by fun_prop)
    have hid : f p.1 - f p.2 = ∫ θ in (0 : ℝ)..(Real.pi / 2), Hfun f (θ, p) :=
      interpolation_identity n f hf p.1 p.2
    have hcs := sq_jensen_interval _ hH
    rw [← hid] at hcs
    have hint : IntegrableOn (fun θ : ℝ => (Hfun f (θ, p)) ^ 2) (Set.Ioc (0 : ℝ) (Real.pi / 2)) :=
      ((hH.pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul hc0.le, intervalIntegral.integral_of_le hc0.le] at *
    exact ENNReal.ofReal_le_ofReal hcs
  have hmeas : Measurable (Function.uncurry fun (p : (Fin n → ℝ) × (Fin n → ℝ)) (θ : ℝ) =>
      ENNReal.ofReal ((Hfun f (θ, p)) ^ 2)) :=
    (measurable_Hfun_sq hf).comp measurable_swap
  have hmain : ENNReal.ofReal (∫ p, (f p.1 - f p.2) ^ 2 ∂μ2) ≤
      ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal (Real.pi / 2) * ENNReal.ofReal E) := by
    rw [ofReal_integral_eq_lintegral_ofReal hpi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    calc ∫⁻ p, ENNReal.ofReal ((f p.1 - f p.2) ^ 2) ∂μ2
        ≤ ∫⁻ p, ENNReal.ofReal (Real.pi / 2) *
            ∫⁻ θ, ENNReal.ofReal ((Hfun f (θ, p)) ^ 2) ∂ν ∂μ2 := lintegral_mono hpt
      _ = ENNReal.ofReal (Real.pi / 2) *
            ∫⁻ p, ∫⁻ θ, ENNReal.ofReal ((Hfun f (θ, p)) ^ 2) ∂ν ∂μ2 := by
          rw [lintegral_const_mul']; exact ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (Real.pi / 2) *
            ∫⁻ θ, ∫⁻ p, ENNReal.ofReal ((Hfun f (θ, p)) ^ 2) ∂μ2 ∂ν := by
          rw [lintegral_lintegral_swap hmeas.aemeasurable]
      _ = ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal (Real.pi / 2) * ENNReal.ofReal E) := by
          have e : ∫⁻ θ, ∫⁻ p, ENNReal.ofReal ((Hfun f (θ, p)) ^ 2) ∂μ2 ∂ν =
              ∫⁻ _θ, ENNReal.ofReal E ∂ν :=
            lintegral_congr fun θ => (lintegral_Hfun_sq hf θ).trans hEl
          rw [e, lintegral_const, hν1, mul_comm (ENNReal.ofReal E)]
  have hfin : ∫ p, (f p.1 - f p.2) ^ 2 ∂μ2 ≤ (Real.pi / 2) * ((Real.pi / 2) * E) := by
    rw [← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul hc0.le] at hmain
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmain
  rw [hpe] at hfin
  nlinarith [hfin]

end main

end EllipsoidFitting.Roadmap

end

/-! ## `gaussian_poincare_sample` -/

section

/-! # The Gaussian Poincaré inequality for the sample

For the i.i.d. sample `v₁, …, vₘ ∼ 𝒩(0, I_d/d)` (`gaussianSample d m`) and `F ∈ C¹`,
`Var F ≤ (π² / 8d) E ∑ᵢ ∑ₐ (∂F/∂vᵢₐ)²`.
It follows from `gaussian_poincare` for the standard Gaussian on `ℝ^(m d)` by the linear change of
variables `z ↦ (√d)⁻¹ · z`. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EllipsoidFitting.Roadmap

open EllipsoidFitting

section sample

variable (d m : ℕ)

/-- Flat coordinates to `m` points in `ℝᵈ`. -/
def unflatten (z : Fin (m * d) → ℝ) : Fin m → Fin d → ℝ := fun i a => z (finProdFinEquiv (i, a))

/-- `m` points in `ℝᵈ` to flat coordinates. -/
def flatten (v : Fin m → Fin d → ℝ) : Fin (m * d) → ℝ := fun k =>
  v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem unflatten_flatten (v : Fin m → Fin d → ℝ) : unflatten d m (flatten d m v) = v := by
  ext i a; simp [unflatten, flatten]

theorem measurable_flatten : Measurable (flatten d m) := by
  refine measurable_pi_iff.2 fun k => ?_
  simp only [flatten]
  exact (measurable_pi_apply _).comp (measurable_pi_apply _)

theorem measurable_unflatten : Measurable (unflatten d m) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => ?_
  exact measurable_pi_apply _

/-- The standard Gaussian on `ℝ^(m d)` is the flattening of `m` standard Gaussian points. -/
theorem gammaN_eq_map_flatten :
    Graph.GaussianQuadratic.standardGaussian (m * d) = (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => gaussianReal 0 1).map
      (flatten d m) := by
  unfold Graph.GaussianQuadratic.standardGaussian
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_flatten d m) (MeasurableSet.univ_pi hs)]
  have hpre : flatten d m ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i : Fin m => Set.univ.pi fun a : Fin d => s (finProdFinEquiv (i, a)) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_univ_pi, flatten]
    constructor
    · intro h i a
      simpa using h (finProdFinEquiv (i, a))
    · intro h k
      have := h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      rw [Prod.mk.eta, Equiv.apply_symm_apply] at this
      exact this
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [← Fintype.prod_prod_type (fun p : Fin m × Fin d => gaussianReal 0 1 (s (finProdFinEquiv p))),
    Equiv.prod_comp finProdFinEquiv (fun k => gaussianReal 0 1 (s k))]

/-- The linear change of variables from the standard Gaussian to the sample law. -/
noncomputable def scaleFlat (z : Fin (m * d) → ℝ) : Fin m → Fin d → ℝ :=
  fun i a => (Real.sqrt d)⁻¹ * z (finProdFinEquiv (i, a))

theorem measurable_scaleFlat : Measurable (scaleFlat d m) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => ?_
  exact measurable_const.mul (measurable_pi_apply _)

theorem gaussianSample_eq_map_scaleFlat :
    gaussianSample d m = (Graph.GaussianQuadratic.standardGaussian (m * d)).map (scaleFlat d m) := by
  have hpt : (fun _ : Fin m => gaussianPoint d) = fun _ : Fin m =>
      (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (fun x => (Real.sqrt d)⁻¹ • x) := by
    funext _
    exact gaussianPoint_eq_map_smul
  have hsc : (fun v : Fin m → Fin d → ℝ => fun i => (Real.sqrt d)⁻¹ • v i) = fun v i a =>
      (Real.sqrt d)⁻¹ * v i a := by funext v i a; rfl
  rw [gammaN_eq_map_flatten, Measure.map_map (measurable_scaleFlat d m) (measurable_flatten d m)]
  have hcomp : scaleFlat d m ∘ flatten d m = fun v : Fin m → Fin d → ℝ => fun i a =>
      (Real.sqrt d)⁻¹ * v i a := by
    funext v i a; simp [scaleFlat, flatten]
  rw [hcomp]
  unfold gaussianSample
  rw [hpt, ← Measure.pi_map_pi (fun _ => by fun_prop)]
  rfl

end sample

section poincare

variable {d m : ℕ}

/-- `scaleFlat` as a continuous linear map. -/
noncomputable def scaleFlatCLM (d m : ℕ) : (Fin (m * d) → ℝ) →L[ℝ] (Fin m → Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := scaleFlat d m
      map_add' := fun x y => by ext i a; simp [scaleFlat, mul_add]
      map_smul' := fun c x => by ext i a; simp [scaleFlat]; ring }

theorem scaleFlatCLM_apply (z : Fin (m * d) → ℝ) : scaleFlatCLM d m z = scaleFlat d m z := rfl

/-- The squared gradient norm of a function of the sample, in the coordinates `vᵢₐ`. -/
noncomputable def sampleGradSq (F : (Fin m → Fin d → ℝ) → ℝ) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑ i, ∑ a, (fderiv ℝ F v (Pi.single i (Pi.single a (1 : ℝ)) : Fin m → Fin d → ℝ)) ^ 2

theorem scaleFlat_single (i : Fin m) (a : Fin d) :
    scaleFlat d m (Pi.single (finProdFinEquiv (i, a)) (1 : ℝ)) =
      (Real.sqrt d)⁻¹ • (Pi.single i (Pi.single a (1 : ℝ)) : Fin m → Fin d → ℝ) := by
  ext i' a'
  simp only [scaleFlat, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : i' = i
  · subst h
    by_cases h' : a' = a
    · subst h'; simp
    · simp [h', (show ¬ finProdFinEquiv (i', a') = finProdFinEquiv (i', a) from
        fun hh => h' (by simpa using finProdFinEquiv.injective hh))]
  · simp [h, (show ¬ finProdFinEquiv (i', a') = finProdFinEquiv (i, a) from
      fun hh => h (by simpa using congrArg Prod.fst (finProdFinEquiv.injective hh)))]

theorem gradSq_comp_scaleFlat {F : (Fin m → Fin d → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (z : Fin (m * d) → ℝ) :
    gradSq (fun z => F (scaleFlatCLM d m z)) z = (d : ℝ)⁻¹ * sampleGradSq F (scaleFlat d m z) := by
  have hFd : DifferentiableAt ℝ F (scaleFlatCLM d m z) := hF.differentiable (by norm_num) _
  have hder : fderiv ℝ (fun z => F (scaleFlatCLM d m z)) z =
      (fderiv ℝ F (scaleFlatCLM d m z)).comp (scaleFlatCLM d m) := by
    rw [show (fun z => F (scaleFlatCLM d m z)) = F ∘ (scaleFlatCLM d m) from rfl,
      fderiv_comp z hFd (scaleFlatCLM d m).differentiableAt, ContinuousLinearMap.fderiv]
  unfold gradSq sampleGradSq
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d)), Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hder, ContinuousLinearMap.comp_apply]
  simp only [scaleFlatCLM_apply]
  rw [scaleFlat_single, map_smul, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

theorem continuous_sampleGradSq {F : (Fin m → Fin d → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (sampleGradSq F) := by
  have hc : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  unfold sampleGradSq
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => ?_
  exact (hc.clm_apply continuous_const).pow 2

/-- **Gaussian Poincaré inequality for the sample** `v₁, …, vₘ ∼ 𝒩(0, I_d / d)`:
`Var F ≤ (π² / 8d) · E ∑ᵢ ∑ₐ (∂F/∂vᵢₐ)²` for `F ∈ C¹` with `F` and its gradient square-integrable.

Paper: not in the paper; a standard tool for the variance estimates in the roadmap. -/
theorem gaussianSample_poincare {F : (Fin m → Fin d → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (hF2 : Integrable (fun v => F v ^ 2) (gaussianSample d m))
    (hg : Integrable (sampleGradSq F) (gaussianSample d m)) :
    ∫ v, (F v - ∫ w, F w ∂gaussianSample d m) ^ 2 ∂gaussianSample d m ≤
      (Real.pi ^ 2 / (8 * d)) * ∫ v, sampleGradSq F v ∂gaussianSample d m := by
  have hΦ := (measurable_scaleFlat d m).aemeasurable (μ := Graph.GaussianQuadratic.standardGaussian (m * d))
  rw [gaussianSample_eq_map_scaleFlat] at hF2 hg ⊢
  set P := Graph.GaussianQuadratic.standardGaussian (m * d) with hP
  have hFc : Continuous F := hF.continuous
  have hFm : AEStronglyMeasurable (fun v => F v ^ 2) (P.map (scaleFlat d m)) :=
    (hFc.pow 2).aestronglyMeasurable
  have hgm : AEStronglyMeasurable (sampleGradSq F) (P.map (scaleFlat d m)) :=
    (continuous_sampleGradSq hF).aestronglyMeasurable
  have hF2' := (integrable_map_measure hFm hΦ).1 hF2
  have hg' := (integrable_map_measure hgm hΦ).1 hg
  set f : (Fin (m * d) → ℝ) → ℝ := fun z => F (scaleFlatCLM d m z) with hf
  have hfd : ContDiff ℝ 1 f := hF.comp (scaleFlatCLM d m).contDiff
  have hf2 : Integrable (fun z => f z ^ 2) P := hF2'
  have hgf : Integrable (gradSq f) P := by
    have : gradSq f = fun z => (d : ℝ)⁻¹ * sampleGradSq F (scaleFlat d m z) :=
      funext fun z => gradSq_comp_scaleFlat hF z
    rw [this]
    exact hg'.const_mul _
  have key := gaussian_poincare hfd hf2 hgf
  have hmean : ∫ w, F w ∂(P.map (scaleFlat d m)) = ∫ y, f y ∂P :=
    integral_map hΦ hFc.aestronglyMeasurable
  rw [hmean]
  have e1 : ∫ v, (F v - ∫ y, f y ∂P) ^ 2 ∂(P.map (scaleFlat d m)) =
      ∫ z, (f z - ∫ y, f y ∂P) ^ 2 ∂P :=
    integral_map hΦ ((hFc.sub continuous_const).pow 2).aestronglyMeasurable
  have e2 : ∫ v, sampleGradSq F v ∂(P.map (scaleFlat d m)) =
      ∫ z, sampleGradSq F (scaleFlat d m z) ∂P := integral_map hΦ hgm
  have e3 : ∫ z, gradSq f z ∂P = (d : ℝ)⁻¹ * ∫ z, sampleGradSq F (scaleFlat d m z) ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => gradSq_comp_scaleFlat hF z)
  rw [e1, e2]
  refine key.trans (le_of_eq ?_)
  rw [e3]
  by_cases hd : (d : ℝ) = 0
  · simp [hd]
  · field_simp

end poincare

end EllipsoidFitting.Roadmap

end
