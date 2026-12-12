import Mathlib
import tighter.features_moments
import tighter.features_indep
import tighter.gaussian_rotation
import tighter.gaussian_spectral
import tighter.features

/-!
# Feature regularity (F1) for the actual quadratic features (KS Proposition 2.6, part F1)

For `g ∼ N(0, I_d)` and `W = (g gᵀ - I)/√d`, for every `θ ∈ ℝ^{d×d}`:

`E ⟨W, θ⟩⁴ ≤ 15 (λ ‖θ‖_F²)²`, with `λ = 2/d`   (`actual_feature_F1`),

i.e. condition (F1) of KS Definition 2.5 with `K_feat⁴ = 15`. Proof: symmetrize `θ`, diagonalize
`S = U Λ Uᵀ`; by rotation invariance `gᵀ S g - Tr S` has the law of `∑ λₖ (hₖ² - 1)` with `h`
standard; the fourth moment of an independent centered sum gives
`E (∑ λₖ(hₖ² - 1))⁴ ≤ 15 (∑ 2λₖ²)² = 60 ‖S‖_F⁴` (`E(h²-1)² = 2`, `E(h²-1)⁴ = 60`).

Also: `stdGaussian_real` (`stdGaussian ℝ = N(0,1)`), `stdGaussianPi_map_mulVec` (rotation
invariance of `N(0, I_d)` under orthogonal matrices).
-/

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

/-! ### The weighted centered chi-square -/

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

/-! ### (F1) for the actual features -/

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

theorem quadFeature_transpose (g : Fin d → ℝ) : (quadFeature g)ᵀ = quadFeature g := by
  ext i j; simp [quadFeature, vecMulVec_apply, Matrix.one_apply, mul_comm, eq_comm]

/-- Symmetrization: `⟨W, θ⟩ = ⟨W, (θ + θᵀ)/2⟩` since `W` is symmetric. -/
theorem frobPair_quadFeature_symm (g : Fin d → ℝ) (θ : Mat d) :
    frobPair (quadFeature g) θ = frobPair (quadFeature g) ((1 / 2 : ℝ) • (θ + θᵀ)) := by
  simp only [frobPair_apply, Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul]
  have hsym : ∀ i j, quadFeature g i j = quadFeature g j i := fun i j => by
    rw [← transpose_apply (quadFeature g) i j, quadFeature_transpose]
  have : ∑ i, ∑ j, quadFeature g i j * θ j i = ∑ i, ∑ j, quadFeature g i j * θ i j := by
    rw [Finset.sum_comm]; simp_rw [hsym]
  calc ∑ i, ∑ j, quadFeature g i j * θ i j
      = (1 / 2) * (∑ i, ∑ j, quadFeature g i j * θ i j) +
          (1 / 2) * (∑ i, ∑ j, quadFeature g i j * θ j i) := by rw [this]; ring
    _ = ∑ i, ∑ j, quadFeature g i j * (1 / 2 * (θ i j + θ j i)) := by
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

theorem frob_sym_le (θ : Mat d) :
    ∑ i, ∑ j, ((1 / 2 : ℝ) • (θ + θᵀ)) i j ^ 2 ≤ ∑ i, ∑ j, θ i j ^ 2 := by
  simp only [Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul]
  have h : ∀ i j, (1 / 2 * (θ i j + θ j i)) ^ 2 ≤ (θ i j ^ 2 + θ j i ^ 2) / 2 := fun i j => by
    nlinarith [sq_nonneg (θ i j - θ j i)]
  calc ∑ i, ∑ j, (1 / 2 * (θ i j + θ j i)) ^ 2
      ≤ ∑ i, ∑ j, (θ i j ^ 2 + θ j i ^ 2) / 2 := sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = ∑ i, ∑ j, θ i j ^ 2 := by
      simp only [add_div, sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => θ j i ^ 2 / 2)]
      simp only [← sum_add_distrib]
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

/-- **(F1) for the actual features**: `E ⟨W, θ⟩⁴ ≤ 15 ((2/d) ‖θ‖_F²)²` for every `θ`. -/
theorem actual_feature_F1 (hd : 0 < d) (θ : Mat d) :
    ∫ g, (frobPair (quadFeature g) θ) ^ 4 ∂stdGaussianPi d ≤
      15 * ((2 / d) * ∑ i, ∑ j, θ i j ^ 2) ^ 2 := by
  set S : Mat d := (1 / 2 : ℝ) • (θ + θᵀ)
  have hS : S.IsHermitian := by
    unfold IsHermitian
    simp only [S, conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_add,
      transpose_transpose, add_comm]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpt : ∀ g, (frobPair (quadFeature g) θ) ^ 4 =
      (1 / (d : ℝ) ^ 2) * (g ⬝ᵥ (S *ᵥ g) - S.trace) ^ 4 := by
    intro g
    rw [frobPair_quadFeature_symm, frobPair_quadFeature, mul_pow, inv_pow,
      show Real.sqrt d ^ 4 = (d : ℝ) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hd'.le]]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have h1 := quadForm_centered_fourth hS
  have h2 := frob_sym_le θ
  have hn : 0 ≤ ∑ i, ∑ j, S i j ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h3 : (∑ i, ∑ j, S i j ^ 2) ^ 2 ≤ (∑ i, ∑ j, θ i j ^ 2) ^ 2 := pow_le_pow_left₀ hn h2 2
  calc 1 / (d : ℝ) ^ 2 * ∫ g, (g ⬝ᵥ (S *ᵥ g) - S.trace) ^ 4 ∂stdGaussianPi d
      ≤ 1 / (d : ℝ) ^ 2 * (60 * (∑ i, ∑ j, θ i j ^ 2) ^ 2) := by
        gcongr; exact h1.trans (by linarith)
    _ = 15 * ((2 / d) * ∑ i, ∑ j, θ i j ^ 2) ^ 2 := by field_simp; ring

/-- Covariance of the actual features: for symmetric `R`, `E ⟨W, R⟩ = 0` and
`E ⟨W, R⟩² = (2/d) ‖R‖_F² = frobRidge R` (covariance `Σ₃`, `λ = 2/d`). -/
theorem actual_feature_moments (hd : 0 < d) {R : Mat d} (hR : R.IsHermitian) :
    ∫ g, frobPair (quadFeature g) R ∂stdGaussianPi d = 0 ∧
    ∫ g, (frobPair (quadFeature g) R) ^ 2 ∂stdGaussianPi d = frobRidge R := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨m1, m2⟩ := quadForm_centered_moments hR
  simp_rw [frobPair_quadFeature]
  constructor
  · rw [integral_const_mul, m1, mul_zero]
  · simp_rw [mul_pow, inv_pow, Real.sq_sqrt hd'.le]
    rw [integral_const_mul, m2, frobRidge]
    field_simp

/-- Integrability of `⟨W, R⟩^j`, `j ≤ 4`, for symmetric `R`. -/
theorem integrable_frobPair_quadFeature_pow {R : Mat d} (hR : R.IsHermitian) {j : ℕ}
    (hj : j ≤ 4) :
    Integrable (fun g => (frobPair (quadFeature g) R) ^ j) (stdGaussianPi d) := by
  simp_rw [frobPair_quadFeature, mul_pow]
  exact (integrable_quadForm_centered_pow hR hj).const_mul _

/-- Fourth moment of an affine residual: for symmetric `θ`,
`E (b - ⟨W, θ⟩)⁴ ≤ 120 (frobRidge θ + b²)²`. -/
theorem integral_resid_fourth_le (hd : 0 < d) {θ : Mat d} (hθ : θ.IsHermitian) (b : ℝ) :
    ∫ g, (b - frobPair (quadFeature g) θ) ^ 4 ∂stdGaussianPi d ≤
      120 * (frobRidge θ + b ^ 2) ^ 2 := by
  have hF1 := actual_feature_F1 hd θ
  have hI4 := integrable_frobPair_quadFeature_pow hθ (j := 4) (by norm_num)
  have hpt : ∀ g, (b - frobPair (quadFeature g) θ) ^ 4 ≤
      8 * b ^ 4 + 8 * (frobPair (quadFeature g) θ) ^ 4 := fun g => by
    nlinarith [sq_nonneg (b + frobPair (quadFeature g) θ), sq_nonneg (b - frobPair (quadFeature g) θ),
      sq_nonneg (b ^ 2 - (frobPair (quadFeature g) θ) ^ 2)]
  have hsumI : Integrable (fun g => 8 * b ^ 4 + 8 * (frobPair (quadFeature g) θ) ^ 4)
      (stdGaussianPi d) := (integrable_const (8 * b ^ 4)).add (hI4.const_mul 8)
  have hm := integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => by positivity)
    hsumI (Filter.Eventually.of_forall hpt)
  rw [integral_add (integrable_const _) (hI4.const_mul 8), integral_const,
    probReal_univ, one_smul] at hm
  rw [integral_const_mul] at hm
  have hρ : frobRidge θ = (2 / d) * ∑ i, ∑ j, θ i j ^ 2 := rfl
  rw [← hρ] at hF1
  have h0 := frobRidge_nonneg θ
  nlinarith [sq_nonneg (frobRidge θ), sq_nonneg b, mul_nonneg h0 (sq_nonneg b)]

end EllipsoidFitting.TighterWindow
