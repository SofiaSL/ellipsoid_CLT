import Mathlib
import Ellipsoid.Library.definitions
import Ellipsoid.Library.tighter.barriers
import Ellipsoid.Library.tighter.features_indep
import Ellipsoid.Library.tighter.features_moments
import Ellipsoid.Library.tighter.gaussian_rotation
import Ellipsoid.Library.tighter.gaussian_spectral

/-! # Feature regularity (F1) for the actual quadratic features (KS Proposition 2.6, part F1) -/

open MeasureTheory ProbabilityTheory Finset Matrix Complex

namespace EllipsoidFitting.TighterWindow

variable {d : ℕ}

/-- The standard Gaussian of the inner product space `ℝ` is `N(0, 1)`. -/
theorem stdGaussian_real : stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian, charFun_gaussianReal]
  congr 1
  simp only [Real.norm_eq_abs, ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, ofReal_one,
    one_mul, zero_sub]
  rw [← ofReal_pow, sq_abs, ofReal_pow]
  ring

/-- Rotation invariance of `N(0, I_d)` under an orthogonal matrix `O`. -/
theorem stdGaussianPi_map_mulVec (O : Matrix (Fin d) (Fin d) ℝ) (hO : Oᵀ * O = 1) :
    (stdGaussianPi d).map (fun g => O *ᵥ g) = stdGaussianPi d := by
  have h := designMeasure_map_rotate (E := ℝ) O hO
  have e1 : designMeasure ℝ d = stdGaussianPi d := by
    unfold designMeasure stdGaussianPi; rw [stdGaussian_real]
  have e2 : (rotate (E := ℝ) O) = fun g => O *ᵥ g := by
    funext g j; simp [rotate, mulVec, dotProduct]
  rwa [e1, e2] at h

/-- Moments of `Y = ∑ₖ λₖ (hₖ² - 1)` under `N(0, I_d)`: powers up to 4 integrable, `E Y = 0`,
`E Y² = 2 ∑ λₖ²`, `E Y⁴ ≤ 60 (∑ λₖ²)²`. -/
theorem weighted_chisq_moments (lam : Fin d → ℝ) :
    (∀ j ≤ 4, Integrable (fun h => (∑ k, lam k * (h k ^ 2 - 1)) ^ j) (stdGaussianPi d)) ∧
    ∫ h, (∑ k, lam k * (h k ^ 2 - 1)) ∂stdGaussianPi d = 0 ∧
    ∫ h, (∑ k, lam k * (h k ^ 2 - 1)) ^ 2 ∂stdGaussianPi d = 2 * ∑ k, lam k ^ 2 ∧
    ∫ h, (∑ k, lam k * (h k ^ 2 - 1)) ^ 4 ∂stdGaussianPi d ≤ 60 * (∑ k, lam k ^ 2) ^ 2 := by
  set X : Fin d → (Fin d → ℝ) → ℝ := fun k h => lam k * (h k ^ 2 - 1) with hX
  have hind : iIndepFun X (stdGaussianPi d) := by
    have := iIndepFun_pi (μ := fun _ : Fin d => gaussianReal 0 1)
      (X := fun k (x : ℝ) => lam k * (x ^ 2 - 1)) (fun k => by fun_prop)
    exact this
  have hmeas : ∀ k, Measurable (X k) := fun k => by
    simp only [hX]; fun_prop
  have hmp : ∀ k, MeasurePreserving (Function.eval k) (stdGaussianPi d) (gaussianReal 0 1) :=
    fun k => measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) k
  have hcomp : ∀ k (f : ℝ → ℝ), AEStronglyMeasurable f (gaussianReal 0 1) →
      ∫ h, f (h k) ∂stdGaussianPi d = ∫ x, f x ∂gaussianReal 0 1 := by
    intro k f hf
    rw [← (hmp k).map_eq] at hf ⊢
    exact (integral_map (measurable_pi_apply k).aemeasurable hf).symm
  have hpow : ∀ k j, Integrable (fun h => X k h ^ j) (stdGaussianPi d) := by
    intro k j
    have : (fun h : Fin d → ℝ => X k h ^ j) = fun h => lam k ^ j * (h k ^ 2 - 1) ^ j := by
      funext h; simp only [hX]; rw [mul_pow]
    rw [this]
    exact ((hmp k).integrable_comp_of_integrable (integrable_sqsub_pow j)).const_mul _
  have hm : ∀ k (j : ℕ), ∫ h, X k h ^ j ∂stdGaussianPi d =
      lam k ^ j * ∫ x, (x ^ 2 - 1) ^ j ∂gaussianReal 0 1 := by
    intro k j
    have : (fun h : Fin d → ℝ => X k h ^ j) = fun h => lam k ^ j * (h k ^ 2 - 1) ^ j := by
      funext h; simp only [hX]; rw [mul_pow]
    rw [this, integral_const_mul,
      hcomp k (fun x => (x ^ 2 - 1) ^ j) (integrable_sqsub_pow j).1]
  have h1 : ∀ k, ∫ h, X k h ∂stdGaussianPi d = 0 := by
    intro k
    have := hm k 1
    simp only [pow_one] at this
    rw [this, integral_sqsub_one, mul_zero]
  have h2 : ∀ k, ∫ h, X k h ^ 2 ∂stdGaussianPi d = 2 * lam k ^ 2 := by
    intro k; rw [hm k 2, integral_sqsub_two]; ring
  have h4 : ∀ k, ∫ h, X k h ^ 4 ∂stdGaussianPi d ≤ 15 * (∫ h, X k h ^ 2 ∂stdGaussianPi d) ^ 2 := by
    intro k; rw [hm k 4, integral_sqsub_four, h2 k]; nlinarith [sq_nonneg (lam k ^ 2)]
  obtain ⟨hI, hE1, hE2, hfin⟩ := iIndep_sum_fourth_moment hind hmeas (fun k j _ => hpow k j) h1
    (by norm_num : (3 : ℝ) ≤ 15) h4 univ
  simp only [h2, ← mul_sum] at hfin hE2
  refine ⟨hI, hE1, hE2, ?_⟩
  calc ∫ h, (∑ k, lam k * (h k ^ 2 - 1)) ^ 4 ∂stdGaussianPi d
      = ∫ h, (∑ k, X k h) ^ 4 ∂stdGaussianPi d := rfl
    _ ≤ 15 * (2 * ∑ k, lam k ^ 2) ^ 2 := hfin
    _ = 60 * (∑ k, lam k ^ 2) ^ 2 := by ring

theorem weighted_chisq_fourth (lam : Fin d → ℝ) :
    ∫ h, (∑ k, lam k * (h k ^ 2 - 1)) ^ 4 ∂stdGaussianPi d ≤ 60 * (∑ k, lam k ^ 2) ^ 2 :=
  (weighted_chisq_moments lam).2.2.2

/-- For symmetric `S`: `E (gᵀ S g - Tr S)⁴ ≤ 60 ‖S‖_F⁴`. -/
theorem quadForm_centered_fourth {S : Mat d} (hS : S.IsHermitian) :
    ∫ g, (g ⬝ᵥ (S *ᵥ g) - S.trace) ^ 4 ∂stdGaussianPi d ≤ 60 * (∑ i, ∑ j, S i j ^ 2) ^ 2 := by
  set lam := hS.eigenvalues
  set O := (eigU hS)ᵀ
  have hO : Oᵀ * O = 1 := by simp only [O, transpose_transpose]; exact eigU_mul_transpose hS
  have hpt : ∀ g : Fin d → ℝ, g ⬝ᵥ (S *ᵥ g) - S.trace =
      ∑ k, lam k * ((O *ᵥ g) k ^ 2 - 1) := by
    intro g
    conv_lhs => rw [eq_specMat_eigenvalues hS]
    rw [quadForm_specMat, trace_specMat, ← sum_sub_distrib]
    apply sum_congr rfl; intro k _; ring
  have hF : ∑ i, ∑ j, S i j ^ 2 = ∑ k, lam k ^ 2 := by
    have := frobInner_specMat hS lam lam
    rw [← eq_specMat_eigenvalues hS, frobInner_eq_sum] at this
    simpa [sq] using this
  simp_rw [hpt]
  have hmeas : Measurable fun g : Fin d → ℝ => O *ᵥ g := by
    exact (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have := weighted_chisq_fourth (d := d) lam
  rw [← stdGaussianPi_map_mulVec O hO, integral_map hmeas.aemeasurable
    (by apply Measurable.aestronglyMeasurable; fun_prop)] at this
  rw [hF]; exact this

/-- For symmetric `S`: `E (gᵀ S g - Tr S) = 0` and `E (gᵀ S g - Tr S)² = 2 ‖S‖_F²`. -/
theorem quadForm_centered_moments {S : Mat d} (hS : S.IsHermitian) :
    ∫ g, (g ⬝ᵥ (S *ᵥ g) - S.trace) ∂stdGaussianPi d = 0 ∧
    ∫ g, (g ⬝ᵥ (S *ᵥ g) - S.trace) ^ 2 ∂stdGaussianPi d = 2 * ∑ i, ∑ j, S i j ^ 2 := by
  set lam := hS.eigenvalues
  set O := (eigU hS)ᵀ
  have hO : Oᵀ * O = 1 := by simp only [O, transpose_transpose]; exact eigU_mul_transpose hS
  have hpt : ∀ g : Fin d → ℝ, g ⬝ᵥ (S *ᵥ g) - S.trace =
      ∑ k, lam k * ((O *ᵥ g) k ^ 2 - 1) := by
    intro g
    conv_lhs => rw [eq_specMat_eigenvalues hS]
    rw [quadForm_specMat, trace_specMat, ← sum_sub_distrib]
    apply sum_congr rfl; intro k _; ring
  have hF : ∑ i, ∑ j, S i j ^ 2 = ∑ k, lam k ^ 2 := by
    have := frobInner_specMat hS lam lam
    rw [← eq_specMat_eigenvalues hS, frobInner_eq_sum] at this
    simpa [sq] using this
  simp_rw [hpt]
  have hmeas : Measurable fun g : Fin d → ℝ => O *ᵥ g :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  obtain ⟨-, m1, m2, -⟩ := weighted_chisq_moments (d := d) lam
  rw [← stdGaussianPi_map_mulVec O hO, integral_map hmeas.aemeasurable
    (by apply Measurable.aestronglyMeasurable; fun_prop)] at m1 m2
  rw [hF]; exact ⟨m1, m2⟩

/-- Integrability of `(gᵀ S g - Tr S)^j`, `j ≤ 4`, for symmetric `S`. -/
theorem integrable_quadForm_centered_pow {S : Mat d} (hS : S.IsHermitian) {j : ℕ} (hj : j ≤ 4) :
    Integrable (fun g => (g ⬝ᵥ (S *ᵥ g) - S.trace) ^ j) (stdGaussianPi d) := by
  set lam := hS.eigenvalues
  set O := (eigU hS)ᵀ
  have hO : Oᵀ * O = 1 := by simp only [O, transpose_transpose]; exact eigU_mul_transpose hS
  have hpt : (fun g : Fin d → ℝ => (g ⬝ᵥ (S *ᵥ g) - S.trace) ^ j) =
      (fun h : Fin d → ℝ => (∑ k, lam k * (h k ^ 2 - 1)) ^ j) ∘ fun g => O *ᵥ g := by
    funext g
    simp only [Function.comp_apply]
    congr 1
    conv_lhs => rw [eq_specMat_eigenvalues hS]
    rw [quadForm_specMat, trace_specMat, ← sum_sub_distrib]
    apply sum_congr rfl; intro k _; ring
  have hmeas : Measurable fun g : Fin d → ℝ => O *ᵥ g :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hI := (weighted_chisq_moments (d := d) lam).1 j hj
  rw [← stdGaussianPi_map_mulVec O hO] at hI
  rw [hpt]
  exact (integrable_map_measure (by apply Measurable.aestronglyMeasurable; fun_prop)
    hmeas.aemeasurable).1 hI

end EllipsoidFitting.TighterWindow
