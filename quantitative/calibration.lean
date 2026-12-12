import quantitative.localized_positive
import quantitative.scalars
import quantitative.graph_degree_growth

/-!
# Calibration

This module collects the following parts, each in its own section:

- `dual_offspring`: The normalized dual offspring law
- `positive_parameters`: The explicit positive activation at the sharpened dimension scale
- `calibration`: Integer calibration below the critical aspect ratio
-/

/-! ## `dual_offspring` -/

section

/-!
# The normalized dual offspring law

The dual recursion rescales the nonconstant attachments by `ρ` and adjusts
its constant attachment using the paper's `cR`. Its squared mass is exactly
`ρ`. On positive arities its offspring law is the original positive law
multiplied by `ρ A ≤ 1`, preserving the contraction and second-moment bounds.
-/

open Filter Topology
open scoped BigOperators

namespace EllipsoidFitting.Quantitative

/-- The actual dual nonlinear attachment vector, including its adjusted constant. -/
noncomputable def dualOffspringCoefficients {d : ℕ} (b : Fin (d + 1) → ℝ) (ρ : ℝ) :
    Fin (d + 1) → ℝ :=
  fun j => if j = 0 then cR ρ (b 0) (∑ k, b k ^ 2) * b 0 else ρ * b j

@[simp] theorem dualOffspringCoefficients_zero {d : ℕ} (b : Fin (d + 1) → ℝ) (ρ : ℝ) :
    dualOffspringCoefficients b ρ 0 = cR ρ (b 0) (∑ k, b k ^ 2) * b 0 := by
  simp [dualOffspringCoefficients]

theorem dualOffspringCoefficients_sq {d : ℕ} (b : Fin (d + 1) → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hA : ρ * (∑ k, b k ^ 2) ≤ 1) (hC : b 0 ≠ 0) (j : Fin (d + 1)) :
    dualOffspringCoefficients b ρ j ^ 2 = ρ ^ 2 * b j ^ 2 +
      if j = 0 then ρ - ρ ^ 2 * (∑ k, b k ^ 2) else 0 := by
  by_cases hj : j = 0
  · subst j
    change (cR ρ (b 0) (∑ k, b k ^ 2) * b 0) ^ 2 =
      ρ ^ 2 * b 0 ^ 2 + (ρ - ρ ^ 2 * (∑ k, b k ^ 2))
    rw [mul_pow, cR_sq hρ hA, div_mul_cancel₀ _ (pow_ne_zero 2 hC)]
    ring
  · simp [dualOffspringCoefficients, hj, mul_pow]

/-- The constant adjustment gives the exact critical squared mass.

Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem dualOffspringCoefficients_mass {d : ℕ} (b : Fin (d + 1) → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hA : ρ * (∑ k, b k ^ 2) ≤ 1) (hC : b 0 ≠ 0) :
    (∑ j, dualOffspringCoefficients b ρ j ^ 2) = ρ := by
  simp_rw [dualOffspringCoefficients_sq b ρ hρ hA hC]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

/-- At nonlinear mass at least one, every dual coefficient is bounded by one.
This also supplies the coefficient-growth input without a separate hypothesis. -/
theorem dualOffspringCoefficients_abs_le_one {d : ℕ} (b : Fin (d + 1) → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hA : ρ * (∑ k, b k ^ 2) ≤ 1) (hC : b 0 ≠ 0)
    (hB : 1 ≤ ∑ k, b k ^ 2) (j : Fin (d + 1)) :
    |dualOffspringCoefficients b ρ j| ≤ 1 := by
  have hr1 : ρ ≤ 1 := (le_mul_of_one_le_right hρ hB).trans hA
  have hs : dualOffspringCoefficients b ρ j ^ 2 ≤ ρ := by
    calc
      _ ≤ ∑ k, dualOffspringCoefficients b ρ k ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (dualOffspringCoefficients b ρ k))
          (Finset.mem_univ j)
      _ = ρ := dualOffspringCoefficients_mass b ρ hρ hA hC
  rw [abs_le]
  constructor <;> nlinarith

/-- Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
noncomputable def dualOffspringLaw {d : ℕ} (b : Fin (d + 1) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hA : ρ * (∑ k, b k ^ 2) ≤ 1) (hC : b 0 ≠ 0) : OffspringLaw d :=
  OffspringLaw.ofSquaredCoefficients (dualOffspringCoefficients b ρ)
    (by rw [dualOffspringCoefficients_mass b ρ hρ.le hA hC]; exact hρ)

/-- Every positive arity is scaled by the same subprobability factor `ρ A`. -/
theorem dualOffspringLaw_mass_of_ne_zero {d : ℕ} (b : Fin (d + 1) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hA : ρ * (∑ k, b k ^ 2) ≤ 1) (hC : b 0 ≠ 0)
    (hB : 0 < ∑ k, b k ^ 2) (j : Fin (d + 1)) (hj : j ≠ 0) :
    (dualOffspringLaw b ρ hρ hA hC).mass j =
      (ρ * (∑ k, b k ^ 2)) * (OffspringLaw.ofSquaredCoefficients b hB).mass j := by
  simp only [dualOffspringLaw, OffspringLaw.ofSquaredCoefficients]
  rw [dualOffspringCoefficients_mass b ρ hρ.le hA hC]
  simp only [dualOffspringCoefficients, ite_eq_right hj, mul_pow]
  field_simp [hρ.ne', hB.ne']

/-- The dual law's mean is smaller than the original mean by exactly `ρ A`. -/
theorem dualOffspringLaw_mean {d : ℕ} (b : Fin (d + 1) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hA : ρ * (∑ k, b k ^ 2) ≤ 1) (hC : b 0 ≠ 0)
    (hB : 0 < ∑ k, b k ^ 2) :
    (dualOffspringLaw b ρ hρ hA hC).mean =
      (ρ * (∑ k, b k ^ 2)) * (OffspringLaw.ofSquaredCoefficients b hB).mean := by
  simp only [OffspringLaw.mean]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · subst j; simp
  · rw [dualOffspringLaw_mass_of_ne_zero b ρ hρ hA hC hB j hj]
    ring

theorem dualOffspringLaw_secondMoment {d : ℕ} (b : Fin (d + 1) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hA : ρ * (∑ k, b k ^ 2) ≤ 1) (hC : b 0 ≠ 0)
    (hB : 0 < ∑ k, b k ^ 2) :
    (dualOffspringLaw b ρ hρ hA hC).secondMoment =
      (ρ * (∑ k, b k ^ 2)) * (OffspringLaw.ofSquaredCoefficients b hB).secondMoment := by
  simp only [OffspringLaw.secondMoment]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · subst j; simp
  · rw [dualOffspringLaw_mass_of_ne_zero b ρ hρ hA hC hB j hj]
    ring

/-- Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem dualOffspringLaw_mean_le {d : ℕ} (b : Fin (d + 1) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hA : ρ * (∑ k, b k ^ 2) ≤ 1) (hC : b 0 ≠ 0)
    (hB : 0 < ∑ k, b k ^ 2) :
    (dualOffspringLaw b ρ hρ hA hC).mean ≤ (OffspringLaw.ofSquaredCoefficients b hB).mean := by
  rw [dualOffspringLaw_mean b ρ hρ hA hC hB]
  exact mul_le_of_le_one_left (OffspringLaw.mean_nonneg _) hA

/-- Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem dualOffspringLaw_secondMoment_le {d : ℕ} (b : Fin (d + 1) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hA : ρ * (∑ k, b k ^ 2) ≤ 1) (hC : b 0 ≠ 0)
    (hB : 0 < ∑ k, b k ^ 2) :
    (dualOffspringLaw b ρ hρ hA hC).secondMoment ≤
      (OffspringLaw.ofSquaredCoefficients b hB).secondMoment := by
  rw [dualOffspringLaw_secondMoment b ρ hρ hA hC hB]
  exact mul_le_of_le_one_left (OffspringLaw.secondMoment_nonneg _) hA

/-- The actual constant coefficient is eventually at least `1 / 2`, since its
limit is `C_F = 8 / (3π) > 1 / 2`. -/
theorem positiveLocalizedOffspringCoefficients_zero_eventually_half :
    ∀ᶠ K : ℕ in atTop, 1 / 2 ≤ positiveLocalizedOffspringCoefficients K 0 := by
  have hp : (1 / 2 : ℝ) < chebCoeff outerF 0 := by
    rw [chebCoeff_outerF_zero]
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.pi)).mpr
    linarith [Real.pi_lt_four]
  filter_upwards [(positiveLocalizedActivation_coefficient_tendsto 0).eventually
    (lt_mem_nhds hp)] with K hK
  simpa [positiveLocalizedOffspringCoefficients, activationCoefficients] using hK.le

end EllipsoidFitting.Quantitative

end

/-! ## `positive_parameters` -/

section

/-!
# The explicit positive activation at the sharpened dimension scale

Uniform sup and coefficient bounds for the explicit positive activation, and its
enlarged-support floor at the sharpened dimension scale: on the spectral interval
thickened by the degree-adjusted trace-moment margin, the floor is still of order
the target slack. No approximation or outer-floor assumption is made.
-/

open Filter Topology Asymptotics Polynomial

namespace EllipsoidFitting.Quantitative

/-- A uniform support bound for every member of the actual positive family. -/
theorem positiveLocalizedActivation_abs_le_five (K : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) : |(positiveLocalizedActivation K).eval x| ≤ 5 := by
  rw [abs_of_pos (positiveLocalizedActivation_pos K hx.1), positiveLocalizedActivation_eval]
  linarith [localizedActivation_le_four K hx, localizedFloor_le_one K]

/-- The local graph-expansion coefficients are uniformly bounded, including
the constant coefficient and all degrees above the polynomial support. -/
theorem activationCoefficients_abs_le (K j : ℕ) : |activationCoefficients K j| ≤ 5 := by
  unfold activationCoefficients
  split_ifs
  · norm_num
  · exact abs_chebCoeff_le_of_bound (by fun_prop) (by norm_num)
      (fun _ hx => positiveLocalizedActivation_abs_le_five K hx) j




end EllipsoidFitting.Quantitative

end

/-! ## `calibration` -/

section

/-!
# Integer calibration below the critical aspect ratio

Rounding the critical sample size down preserves the subcritical branching
inequality. The rounding loss is negligible at the explicit sharpened slack.
-/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Quantitative

/-- Paper: Quantitative-sharpening note §8: calibration and rounding. -/
noncomputable def calibratedSampleSize (A : ℝ) (d : ℕ) : ℕ :=
  ⌊(d : ℝ) ^ 2 / (2 * (1 + A))⌋₊

theorem calibratedSampleSize_le {A : ℝ} (hA : 0 ≤ A) (d : ℕ) :
    (calibratedSampleSize A d : ℝ) ≤ (d : ℝ) ^ 2 / (2 * (1 + A)) :=
  Nat.floor_le (by positivity)

/-- Paper: Quantitative-sharpening note §8: calibration and rounding. -/
theorem calibratedSampleSize_subcritical {A : ℝ} (hA : 0 ≤ A) {d : ℕ} (hd : 0 < d) :
    0 ≤ aspect d (calibratedSampleSize A d) ∧
      aspect d (calibratedSampleSize A d) * A ≤ 1 - aspect d (calibratedSampleSize A d) := by
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have hden : 0 < 2 * (1 + A) := by positivity
  have h := (le_div_iff₀ hden).mp (calibratedSampleSize_le hA d)
  constructor
  · unfold aspect
    positivity
  · have hp : aspect d (calibratedSampleSize A d) * (1 + A) ≤ 1 := by
      unfold aspect
      rw [div_mul_eq_mul_div, div_le_one hd2]
      nlinarith
    nlinarith

theorem calibratedSampleSize_le_quarter {A : ℝ} (hA : 1 ≤ A) (d : ℕ) :
    (calibratedSampleSize A d : ℝ) ≤ (d : ℝ) ^ 2 / 4 := by
  apply (calibratedSampleSize_le (by linarith) d).trans
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
  linarith

theorem calibratedSampleSize_large {A ε : ℝ} {d : ℕ}
    (hA : 1 ≤ A) (hgap : A ≤ 1 + ε) (hε1 : ε ≤ 1)
    (hround : 8 ≤ ε * (d : ℝ) ^ 2) :
    (1 - ε) * (d : ℝ) ^ 2 / 4 ≤ (calibratedSampleSize A d : ℝ) := by
  have hden : 0 < 2 * (1 + A) := by linarith
  have hm : (1 - ε / 2) * (1 + A) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 1 - ε / 2 by linarith)
    nlinarith [sq_nonneg ε]
  have hideal : (1 - ε / 2) * (d : ℝ) ^ 2 / 4 ≤
      (d : ℝ) ^ 2 / (2 * (1 + A)) := by
    apply (le_div_iff₀ hden).mpr
    have h := mul_le_mul_of_nonneg_right hm (sq_nonneg (d : ℝ))
    nlinarith
  have hf := Nat.sub_one_lt_floor ((d : ℝ) ^ 2 / (2 * (1 + A)))
  change _ < (calibratedSampleSize A d : ℝ) at hf
  nlinarith

theorem inverse_square_isLittleO_slack (η : ℝ) :
    (fun d : ℕ => 1 / (d : ℝ) ^ 2) =o[atTop] sharpenedSlack η := by
  have henv := (nonidealEnvelope_isLittleO_degreeAdjustedMargin η 0 0 (fun _ => 0)
    (by simp)).trans (degreeAdjustedMargin_isLittleO_slack η)
  apply IsBigO.trans_isLittleO (g := nonidealEnvelope 0 0 (fun _ => 0)) ?_ henv
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hp : 1 / (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc
      _ = (d : ℝ) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hd0.le, Real.rpow_two, one_div]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have he : nonidealEnvelope 0 0 (fun _ => 0) d = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    simp only [nonidealEnvelope, zero_mul, add_zero, Real.rpow_zero, mul_one]
    rw [Real.rpow_def_of_pos hd0]
    congr 1
    ring
  rw [he]
  simpa only [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ) ^ 2),
    Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _)] using hp


end EllipsoidFitting.Quantitative

end
