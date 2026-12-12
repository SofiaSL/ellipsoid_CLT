import Mathlib
import tighter.gordon_stein
import tighter.gaussian_rotation
import tighter.gaussian_spectral

/-!
# Gaussian small-ball bound for linear images (worker A03, KS Prop. 3.4 / Lemma 3.14 input)

Replacement of KS Proposition 2.4 for Gaussian data. For `M : Matrix (Fin m) (Fin N) ℝ` with
`M Mᵀ ⪰ μ I` (`μ > 0`), `g ∼ 𝒩(0, I_N)` (`stdGaussianPi N`), every `z` and `r > 0`:

`P(‖M g − z‖² ≤ r²) ≤ (e r² / (μ m))^(m/2)`  (`lt_smallBall`).

Proof: Chernoff, `E exp(−λ‖Mg − z‖²) ≤ ∏ₖ (1 + 2λσₖ)^(−1/2)` after diagonalizing `MᵀM`
(spectral theorem, rotation invariance of `𝒩(0, I_N)`, Bessel's inequality and the 1-D shifted
Gaussian integral), `∏(1 + 2λσₖ) = det(I_N + 2λMᵀM) = det(I_m + 2λMMᵀ) ≥ (1 + 2λμ)^m`
(Weinstein–Aronszajn and the eigenvalue lower bound).
-/

open MeasureTheory ProbabilityTheory Real Matrix Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

/-! ### One dimension -/

theorem lt_integral_exp_shift (lam a : ℝ) (hl : 0 ≤ lam) :
    ∫ x, Real.exp (-lam * (x - a) ^ 2) ∂(gaussianReal 0 1) =
      Real.exp (-(lam * a ^ 2 / (1 + 2 * lam))) * (Real.sqrt (1 + 2 * lam))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  set b := lam + 1 / 2
  have hb : 0 < b := by positivity
  set c := 2 * lam * a / (2 * lam + 1)
  have key : ∀ x : ℝ, (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) * rexp (-lam * (x - a) ^ 2) =
      (√(2 * π))⁻¹ * rexp (-(lam * a ^ 2 / (1 + 2 * lam))) * rexp (-b * (x - c) ^ 2) := by
    intro x
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    simp only [b, c]
    field_simp
    ring
  simp_rw [key]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => rexp (-b * x ^ 2)) c,
    integral_gaussian]
  have h2 : π / b = 2 * π / (1 + 2 * lam) := by simp only [b]; field_simp; ring
  rw [h2, Real.sqrt_div (by positivity)]
  have : (0:ℝ) < √(2 * π) := by positivity
  have : (0:ℝ) < √(1 + 2 * lam) := by positivity
  field_simp

theorem lt_integral_exp_shift_le (lam a : ℝ) (hl : 0 ≤ lam) :
    ∫ x, Real.exp (-lam * (x - a) ^ 2) ∂(gaussianReal 0 1) ≤ (Real.sqrt (1 + 2 * lam))⁻¹ := by
  rw [lt_integral_exp_shift lam a hl]
  have : Real.exp (-(lam * a ^ 2 / (1 + 2 * lam))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; positivity
  have h0 : 0 ≤ (Real.sqrt (1 + 2 * lam))⁻¹ := by positivity
  nlinarith

/-! ### Products -/

theorem lt_integral_exp_weighted {N : ℕ} (lam : ℝ) (hl : 0 ≤ lam) (σ a : Fin N → ℝ)
    (hσ : ∀ k, 0 ≤ σ k) :
    ∫ g, Real.exp (-lam * ∑ k, σ k * (g k - a k) ^ 2) ∂(stdGaussianPi N) ≤
      ∏ k, (Real.sqrt (1 + 2 * (lam * σ k)))⁻¹ := by
  have e : (fun g : Fin N → ℝ => Real.exp (-lam * ∑ k, σ k * (g k - a k) ^ 2)) =
      fun g => ∏ k, Real.exp (-(lam * σ k) * (g k - a k) ^ 2) := by
    funext g
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  unfold stdGaussianPi
  rw [integral_fintype_prod_eq_prod (f := fun k x => Real.exp (-(lam * σ k) * (x - a k) ^ 2))]
  exact Finset.prod_le_prod₀ (fun k _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    (fun k _ => lt_integral_exp_shift_le _ _ (mul_nonneg hl (hσ k)))

/-! ### Rotation invariance of `𝒩(0, I_N)` -/

theorem lt_stdGaussian_real : stdGaussian ℝ = gaussianReal 0 1 := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_stdGaussian, charFun_gaussianReal]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
    one_mul, zero_sub, Real.norm_eq_abs]
  rw [← Complex.ofReal_pow, sq_abs]
  push_cast; ring

theorem lt_stdGaussianPi_map_mulVec {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (hO : Oᵀ * O = 1) :
    (stdGaussianPi N).map (fun g => O *ᵥ g) = stdGaussianPi N := by
  have h := designMeasure_map_rotate (E := ℝ) O hO
  unfold designMeasure at h
  rw [lt_stdGaussian_real] at h
  have e : (fun g : Fin N → ℝ => O *ᵥ g) = rotate O := by
    funext g j; simp [rotate, mulVec, dotProduct]
  unfold stdGaussianPi
  rw [e]; exact h

/-! ### Linear algebra -/

section LinAlg

variable {m N : ℕ}

theorem lt_dot_mulVec_mulVec (P : Matrix (Fin m) (Fin N) ℝ) (x y : Fin N → ℝ) :
    (P *ᵥ x) ⬝ᵥ (P *ᵥ y) = x ⬝ᵥ ((Pᵀ * P) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Pᵀ, Matrix.vecMul_transpose]

theorem lt_transpose_mulVec_dot (P : Matrix (Fin m) (Fin N) ℝ) (x : Fin N → ℝ) (w : Fin m → ℝ) :
    (P *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (Pᵀ *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec x Pᵀ w, Matrix.vecMul_transpose]

/-- Bessel's inequality for a matrix with orthogonal columns: if `PᵀP = diag σ`, then
`‖w‖² ≥ ∑ₖ σₖ (βₖ)²` with `βₖ = (Pᵀw)ₖ/σₖ` (`0` when `σₖ = 0`), and `σₖ βₖ = (Pᵀw)ₖ`. -/
theorem lt_bessel (P : Matrix (Fin m) (Fin N) ℝ) (σ : Fin N → ℝ) (hP : Pᵀ * P = diagonal σ)
    (w : Fin m → ℝ) :
    ∑ k, σ k * (if σ k = 0 then 0 else (Pᵀ *ᵥ w) k / σ k) ^ 2 ≤ w ⬝ᵥ w := by
  set β : Fin N → ℝ := fun k => if σ k = 0 then 0 else (Pᵀ *ᵥ w) k / σ k
  set q := P *ᵥ β
  have hq : q ⬝ᵥ q = ∑ k, σ k * β k ^ 2 := by
    rw [lt_dot_mulVec_mulVec, hP]
    simp only [dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun k _ => by ring
  have hσβ : ∀ k, σ k * β k = (Pᵀ *ᵥ w) k ∨ σ k = 0 := by
    intro k
    by_cases h : σ k = 0
    · exact Or.inr h
    · left; simp only [β, if_neg h]; field_simp
  have hqw : q ⬝ᵥ w = ∑ k, σ k * β k ^ 2 := by
    rw [lt_transpose_mulVec_dot]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases hσβ k with h | h
    · rw [← h]; ring
    · simp [β, h]
  have hnn : 0 ≤ (w - q) ⬝ᵥ (w - q) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have expand : (w - q) ⬝ᵥ (w - q) = w ⬝ᵥ w - 2 * (q ⬝ᵥ w) + q ⬝ᵥ q := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm w q]; ring
  have : ∑ k, σ k * β k ^ 2 ≤ w ⬝ᵥ w := by
    rw [expand, hqw, hq] at hnn; linarith
  exact this

/-- For `PᵀP = diag σ`: `‖P x − z‖² ≥ ∑ₖ σₖ (xₖ − aₖ)²` with explicit shifts `aₖ`. -/
theorem lt_norm_sq_ge (P : Matrix (Fin m) (Fin N) ℝ) (σ : Fin N → ℝ) (hP : Pᵀ * P = diagonal σ)
    (z : Fin m → ℝ) (x : Fin N → ℝ) :
    ∑ k, σ k * (x k - (if σ k = 0 then 0 else (Pᵀ *ᵥ z) k / σ k)) ^ 2 ≤
      (P *ᵥ x - z) ⬝ᵥ (P *ᵥ x - z) := by
  refine le_trans (le_of_eq ?_) (lt_bessel P σ hP (P *ᵥ x - z))
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : σ k = 0
  · simp [h]
  · simp only [if_neg h]
    have e : (Pᵀ *ᵥ (P *ᵥ x - z)) k = σ k * x k - (Pᵀ *ᵥ z) k := by
      rw [mulVec_sub, mulVec_mulVec, hP]; simp only [Pi.sub_apply, mulVec_diagonal]
    rw [e]; field_simp

end LinAlg

/-! ### Chernoff -/

theorem lt_chernoff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Q : Ω → ℝ} (hQ : Measurable Q) {lam r2 : ℝ} (hl : 0 ≤ lam)
    (hint : Integrable (fun ω => Real.exp (-lam * Q ω)) μ) :
    μ {ω | Q ω ≤ r2} ≤ ENNReal.ofReal (Real.exp (lam * r2) * ∫ ω, Real.exp (-lam * Q ω) ∂μ) := by
  have hsub : {ω | Q ω ≤ r2} ⊆ {ω | 1 ≤ Real.exp (lam * r2) * Real.exp (-lam * Q ω)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith
  refine (measure_mono hsub).trans ?_
  have hf : Integrable (fun ω => Real.exp (lam * r2) * Real.exp (-lam * Q ω)) μ := hint.const_mul _
  have hnn : 0 ≤ᵐ[μ] fun ω => Real.exp (lam * r2) * Real.exp (-lam * Q ω) :=
    Filter.Eventually.of_forall fun _ => by positivity
  have := mul_meas_ge_le_integral_of_nonneg hnn hf 1
  rw [one_mul] at this
  rw [← integral_const_mul]
  calc μ {ω | 1 ≤ Real.exp (lam * r2) * Real.exp (-lam * Q ω)}
      = ENNReal.ofReal (μ.real {ω | 1 ≤ Real.exp (lam * r2) * Real.exp (-lam * Q ω)}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal this

/-! ### Determinants -/

section Det

open EllipsoidFitting

variable {k : ℕ}

theorem lt_det_one_add_smul (R : Mat k) (hR : R.IsHermitian) (c : ℝ) :
    (1 + c • R).det = ∏ i, (1 + c * hR.eigenvalues i) := by
  set U := eigU hR
  have hU := eigU_mul_transpose hR
  have hU' := eigU_transpose_mul hR
  have hR' := eq_specMat_eigenvalues hR
  have e : 1 + c • R = U * diagonal (fun i => 1 + c * hR.eigenvalues i) * Uᵀ := by
    conv_lhs => rw [hR']
    unfold specMat
    rw [show diagonal (fun i => 1 + c * hR.eigenvalues i) =
      1 + c • diagonal hR.eigenvalues by
        ext i j; by_cases h : i = j <;> simp [diagonal, h, Matrix.one_apply]]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, det_mul, det_mul, det_diagonal, det_transpose]
  have hdet : U.det * U.det = 1 := by
    have := congrArg det hU
    rwa [det_mul, det_transpose, det_one] at this
  calc U.det * (∏ i, (1 + c * hR.eigenvalues i)) * U.det
      = (U.det * U.det) * ∏ i, (1 + c * hR.eigenvalues i) := by ring
    _ = _ := by rw [hdet, one_mul]

end Det

/-! ### The main estimate -/

section Main

open EllipsoidFitting

variable {m N : ℕ}

theorem lt_mgf_bound (M : Matrix (Fin m) (Fin N) ℝ) (z : Fin m → ℝ) {lam : ℝ} (hl : 0 ≤ lam)
    {μ : ℝ} (hμ : 0 ≤ μ) (hLB : LoewnerLB (M * Mᵀ) μ) :
    ∫ g, Real.exp (-lam * ((M *ᵥ g - z) ⬝ᵥ (M *ᵥ g - z))) ∂(stdGaussianPi N) ≤
      ((Real.sqrt (1 + 2 * (lam * μ))) ^ m)⁻¹ := by
  set S : Mat N := Mᵀ * M
  have hS : S.IsHermitian := by
    have := isHermitian_conjTranspose_mul_self M
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  have hSpsd : S.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self M
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  set U := eigU hS
  set σ := hS.eigenvalues
  have hσ : ∀ k, 0 ≤ σ k := fun k => by
    have := hSpsd.eigenvalues_nonneg k
    exact this
  have hUU := eigU_transpose_mul hS
  have hR' : S = U * diagonal σ * Uᵀ := eq_specMat_eigenvalues hS
  have hP : (M * U)ᵀ * (M * U) = diagonal σ := by
    calc (M * U)ᵀ * (M * U) = Uᵀ * S * U := by
          rw [transpose_mul]; simp only [S, Matrix.mul_assoc]
      _ = Uᵀ * (U * diagonal σ * Uᵀ) * U := by rw [← hR']
      _ = (Uᵀ * U) * diagonal σ * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = diagonal σ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  -- rotation
  set F : (Fin N → ℝ) → ℝ := fun g => Real.exp (-lam * ((M *ᵥ g - z) ⬝ᵥ (M *ᵥ g - z)))
  have hcU : Continuous fun g : Fin N → ℝ => U *ᵥ g :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have hmeas : Measurable fun g : Fin N → ℝ => U *ᵥ g := hcU.measurable
  have hcM : Continuous fun g : Fin N → ℝ => M *ᵥ g - z :=
    (Continuous.matrix_mulVec continuous_const continuous_id).sub continuous_const
  have hFc : Continuous F :=
    Real.continuous_exp.comp (continuous_const.mul (hcM.dotProduct hcM))
  have hrot : ∫ g, F g ∂(stdGaussianPi N) = ∫ g, F (U *ᵥ g) ∂(stdGaussianPi N) := by
    conv_lhs => rw [← lt_stdGaussianPi_map_mulVec U hUU]
    rw [integral_map hmeas.aemeasurable hFc.aestronglyMeasurable]
  set a : Fin N → ℝ := fun k => if σ k = 0 then 0 else ((M * U)ᵀ *ᵥ z) k / σ k
  have hpt : ∀ g, F (U *ᵥ g) ≤ Real.exp (-lam * ∑ k, σ k * (g k - a k) ^ 2) := by
    intro g
    simp only [F]
    rw [Real.exp_le_exp, mulVec_mulVec]
    have := lt_norm_sq_ge (M * U) σ hP z g
    nlinarith
  have hint1 : Integrable (fun g => F (U *ᵥ g)) (stdGaussianPi N) := by
    refine Integrable.of_bound (hFc.comp hcU).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun g => ?_)
    simp only [Function.comp, F, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (M *ᵥ (U *ᵥ g) - z) ⬝ᵥ (M *ᵥ (U *ᵥ g) - z) := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    nlinarith
  have hint2 : Integrable (fun g : Fin N → ℝ => Real.exp (-lam * ∑ k, σ k * (g k - a k) ^ 2))
      (stdGaussianPi N) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun g => ?_)
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ∑ k, σ k * (g k - a k) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hσ k) (sq_nonneg _)
    nlinarith
  have step1 : ∫ g, F g ∂(stdGaussianPi N) ≤ ∏ k, (Real.sqrt (1 + 2 * (lam * σ k)))⁻¹ := by
    rw [hrot]
    exact (integral_mono hint1 hint2 hpt).trans (lt_integral_exp_weighted lam hl σ a hσ)
  -- determinant comparison
  set T : Mat m := M * Mᵀ
  have hT : T.IsHermitian := by
    have := isHermitian_mul_conjTranspose_self M
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  have hprodσ : ∏ k, (1 + 2 * lam * σ k) = ∏ j, (1 + 2 * lam * hT.eigenvalues j) := by
    rw [← lt_det_one_add_smul S hS, ← lt_det_one_add_smul T hT]
    have e1 : (2 * lam) • S = ((2 * lam) • Mᵀ) * M := by simp [S, Matrix.smul_mul]
    have e2 : (2 * lam) • T = M * ((2 * lam) • Mᵀ) := by simp [T, Matrix.mul_smul]
    rw [e1, e2, det_one_add_mul_comm]
  have hτ : ∀ j, μ ≤ hT.eigenvalues j := fun j => eigenvalues_ge_of_loewnerLB hT hLB j
  have hprod_ge : (1 + 2 * (lam * μ)) ^ m ≤ ∏ k, (1 + 2 * (lam * σ k)) := by
    have e : ∏ k, (1 + 2 * (lam * σ k)) = ∏ k, (1 + 2 * lam * σ k) :=
      Finset.prod_congr rfl fun k _ => by ring
    rw [e, hprodσ]
    calc (1 + 2 * (lam * μ)) ^ m = ∏ _j : Fin m, (1 + 2 * (lam * μ)) := by simp
      _ ≤ ∏ j, (1 + 2 * lam * hT.eigenvalues j) :=
          Finset.prod_le_prod₀ (fun j _ => by positivity)
            (fun j _ => by nlinarith [hτ j])
  have hsq : ∏ k, (Real.sqrt (1 + 2 * (lam * σ k)))⁻¹ =
      (Real.sqrt (∏ k, (1 + 2 * (lam * σ k))))⁻¹ := by
    rw [Real.sqrt_prod _ (fun k _ => by have := hσ k; positivity), Finset.prod_inv_distrib]
  rw [hsq] at step1
  refine step1.trans ?_
  have hpos : 0 < (Real.sqrt (1 + 2 * (lam * μ))) ^ m := by positivity
  rw [inv_le_inv₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hprod_ge)) hpos]
  have hsp : (Real.sqrt (1 + 2 * (lam * μ))) ^ m = Real.sqrt ((1 + 2 * (lam * μ)) ^ m) := by
    rw [show (1 + 2 * (lam * μ)) ^ m = ((Real.sqrt (1 + 2 * (lam * μ))) ^ m) ^ 2 by
      rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (by positivity)]]
    exact (Real.sqrt_sq (by positivity)).symm
  rw [hsp]
  exact Real.sqrt_le_sqrt hprod_ge

/-- **Gaussian small ball.** For `M Mᵀ ⪰ μ I` (`μ > 0`), `r > 0`, every `z`:
`P(‖M g − z‖² ≤ r²) ≤ (√(e r²/(μ m)))^m`. -/
theorem lt_smallBall (M : Matrix (Fin m) (Fin N) ℝ) (z : Fin m → ℝ) {μ r : ℝ} (hμ : 0 < μ)
    (hr : 0 < r) (hLB : LoewnerLB (M * Mᵀ) μ) :
    stdGaussianPi N {g | (M *ᵥ g - z) ⬝ᵥ (M *ᵥ g - z) ≤ r ^ 2} ≤
      ENNReal.ofReal ((Real.sqrt (Real.exp 1 * r ^ 2 / (μ * m))) ^ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, ENNReal.ofReal_one]; exact prob_le_one
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set lam : ℝ := m / (2 * r ^ 2)
  have hl : 0 ≤ lam := by positivity
  have hQ : Measurable fun g : Fin N → ℝ => (M *ᵥ g - z) ⬝ᵥ (M *ᵥ g - z) := by
    simp only [mulVec, dotProduct, Pi.sub_apply]; fun_prop
  have hint : Integrable (fun g : Fin N → ℝ =>
      Real.exp (-lam * ((M *ᵥ g - z) ⬝ᵥ (M *ᵥ g - z)))) (stdGaussianPi N) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun g => ?_)
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (M *ᵥ g - z) ⬝ᵥ (M *ᵥ g - z) := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    nlinarith
  refine (lt_chernoff _ hQ hl hint).trans (ENNReal.ofReal_le_ofReal ?_)
  have hmgf := lt_mgf_bound M z hl hμ.le hLB
  have he : Real.exp (lam * r ^ 2) = (Real.sqrt (Real.exp 1)) ^ m := by
    have hs : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add]; norm_num
    rw [hs, ← Real.exp_nat_mul, show lam * r ^ 2 = m / 2 by simp only [lam]; field_simp]
    ring_nf
  rw [he]
  have h1 : (Real.sqrt (2 * (lam * μ))) ^ m ≤ (Real.sqrt (1 + 2 * (lam * μ))) ^ m :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) m
  have h2 : 0 < (Real.sqrt (2 * (lam * μ))) ^ m := by positivity
  have hmgf' : ((Real.sqrt (1 + 2 * (lam * μ))) ^ m)⁻¹ ≤ ((Real.sqrt (2 * (lam * μ))) ^ m)⁻¹ :=
    inv_anti₀ h2 h1
  calc (Real.sqrt (Real.exp 1)) ^ m *
        ∫ g, Real.exp (-lam * ((M *ᵥ g - z) ⬝ᵥ (M *ᵥ g - z))) ∂(stdGaussianPi N)
      ≤ (Real.sqrt (Real.exp 1)) ^ m * ((Real.sqrt (2 * (lam * μ))) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_left (hmgf.trans hmgf') (by positivity)
    _ = (Real.sqrt (Real.exp 1 * r ^ 2 / (μ * m))) ^ m := by
        rw [← inv_pow, ← mul_pow]
        congr 1
        have h2l : 2 * (lam * μ) = μ * m / r ^ 2 := by simp only [lam]; field_simp
        rw [h2l, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
          Real.sqrt_mul (Real.exp_pos 1).le]
        have : 0 < Real.sqrt (μ * m) := by positivity
        have : 0 < Real.sqrt (r ^ 2) := by positivity
        field_simp

end Main

end EllipsoidFitting.TighterWindow
