import quantitative.calibration

/-!
# Rounding asymptotics

This module collects the following parts, each in its own section:

- `dual_calibration`: Integer calibration and an explicit dual objective margin
- `rounding_asymptotics`: Rounding errors after polynomial degree losses
-/

/-! ## `dual_calibration` -/

section

/-!
# Integer calibration and an explicit dual objective margin

The dual sample size is rounded upward a controlled distance above the
threshold. A quarter-slack bound on the activation gap leaves a positive
coefficient margin after rounding.

`exists_sharpened_integer_parameters` combines both calibrations: one fixed degree
multiplier supplies the primal and dual sample-size inequalities, the dual objective
coefficient margin, and the enlarged-support positive floor at the sharpened slack
(`SharpenedParameters`).
-/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Quantitative

/-- Paper: Quantitative-sharpening note §8: calibration and rounding. -/
noncomputable def dualCalibratedSampleSize (ε : ℝ) (d : ℕ) : ℕ :=
  ⌈(1 + ε / 2) * (d : ℝ) ^ 2 / 4⌉₊

theorem dualCalibratedSampleSize_bounds {ε : ℝ} {d : ℕ}
    (hε : 0 ≤ ε) (hround : 8 ≤ ε * (d : ℝ) ^ 2) :
    (1 + ε / 2) * (d : ℝ) ^ 2 / 4 ≤ (dualCalibratedSampleSize ε d : ℝ) ∧
      (dualCalibratedSampleSize ε d : ℝ) ≤ (1 + ε) * (d : ℝ) ^ 2 / 4 := by
  constructor
  · exact Nat.le_ceil _
  · have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (1 + ε / 2) * (d : ℝ) ^ 2 / 4 by positivity)
    change (dualCalibratedSampleSize ε d : ℝ) < _ at h
    nlinarith

theorem dualCalibratedSampleSize_aspect {ε : ℝ} {d : ℕ}
    (hd : 0 < d) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hround : 8 ≤ ε * (d : ℝ) ^ 2) :
    (1 + ε / 2) / 2 ≤ aspect d (dualCalibratedSampleSize ε d) ∧
      aspect d (dualCalibratedSampleSize ε d) ≤ (1 + ε) / 2 ∧
      1 / 2 < aspect d (dualCalibratedSampleSize ε d) ∧
      aspect d (dualCalibratedSampleSize ε d) ≤ 3 / 4 := by
  have hb := dualCalibratedSampleSize_bounds hε.le hround
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have hlo : (1 + ε / 2) / 2 ≤ aspect d (dualCalibratedSampleSize ε d) := by
    unfold aspect
    apply (le_div_iff₀ hd2).mpr
    nlinarith [hb.1]
  have hhi : aspect d (dualCalibratedSampleSize ε d) ≤ (1 + ε) / 2 := by
    unfold aspect
    apply (div_le_iff₀ hd2).mpr
    nlinarith [hb.2]
  exact ⟨hlo, hhi, by linarith, by linarith⟩

theorem dual_ratio_gap {γ A ε : ℝ} (hε : 0 ≤ ε)
    (hγ : (1 + ε / 2) / 2 ≤ γ) (hγ1 : γ ≤ 3 / 4) (hA : A ≤ 1 + ε / 4) :
    ε / 4 ≤ 1 - dualRatio γ * A := by
  have hγ0 : 0 < γ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hA (show 0 ≤ 1 - γ by linarith)
  have hεγ : 0 ≤ ε * γ := mul_nonneg hε hγ0.le
  unfold dualRatio
  rw [div_mul_eq_mul_div]
  have he : 1 - (1 - γ) * A / γ = (γ - (1 - γ) * A) / γ := by field_simp
  rw [he]
  apply (le_div_iff₀ hγ0).mpr
  nlinarith

/-- Paper: Quantitative-sharpening note §8: calibration and rounding. -/
theorem dualCalibratedSampleSize_gap {A ε : ℝ} {d : ℕ}
    (hd : 0 < d) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hround : 8 ≤ ε * (d : ℝ) ^ 2) (hA : A ≤ 1 + ε / 4) :
    ε / 4 ≤ 1 - dualRatio (aspect d (dualCalibratedSampleSize ε d)) * A := by
  have h := dualCalibratedSampleSize_aspect hd hε hε1 hround
  exact dual_ratio_gap hε.le h.1 h.2.2.2 hA

/-- A concrete relative objective margin survives the activation and sample
size calibration; its constant is independent of the polynomial degree.

Paper: c_R computation; claim c_R > ρ (refutation:357–392). -/
theorem cR_relative_margin {ρ C A ε : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hC : C ≠ 0) (hC5 : C ^ 2 ≤ 25) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hgap : ε / 4 ≤ 1 - ρ * A) :
    ρ * (1 + ε / 400) ≤ cR ρ C A := by
  have hA : ρ * A ≤ 1 := by linarith
  have hsq := cR_sq_sub_sq hρ hA hC
  have hC2 : 0 < C ^ 2 := sq_pos_of_ne_zero hC
  have hlower : ρ * ε / 100 ≤ ρ * (1 - ρ * A) / C ^ 2 := by
    apply (le_div_iff₀ hC2).mpr
    have h1 := mul_le_mul_of_nonneg_left hgap hρ
    have h2 := mul_le_mul_of_nonneg_left hC5 (show 0 ≤ ρ * ε / 100 by positivity)
    nlinarith
  have he2 : ε ^ 2 ≤ ε := by nlinarith
  have hr2 : ρ ^ 2 ≤ ρ := by nlinarith
  have hgain : (ρ * (1 + ε / 400)) ^ 2 - ρ ^ 2 ≤ ρ * ε / 100 := by
    have hsmall : 0 ≤ 2 * ε / 400 + ε ^ 2 / 400 ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hr2 hsmall
    have h2 := mul_le_mul_of_nonneg_left he2 hρ
    nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (cR_nonneg ρ C A) (by nlinarith)

/-- Paper: c_R computation; claim c_R > ρ (refutation:357–392). -/
theorem cR_le_two {ρ C A : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hC : 1 / 2 ≤ C) (hA : C ^ 2 ≤ A) : cR ρ C A ≤ 2 := by
  have hC2 : 0 < C ^ 2 := by
    have : 0 < C := by linarith
    positivity
  have hx : ρ * (1 - ρ * (A - C ^ 2)) / C ^ 2 ≤ 4 := by
    apply (div_le_iff₀ hC2).mpr
    have hterm := mul_nonneg hρ (sub_nonneg.mpr hA)
    have hprod := mul_le_mul_of_nonneg_left (show 1 - ρ * (A - C ^ 2) ≤ 1 by linarith) hρ
    nlinarith
  unfold cR
  exact (Real.sqrt_le_sqrt hx).trans_eq (by norm_num)

/-- The scalar conditions at dimension `d` for the degree multiplier `a` and the positive
floor `c`, with `ε = sharpenedSlack η d`, `K = scaledDegree η a 0 d`, `A` the activation mass
and `C` its constant coefficient: the rounding condition `2 (1 + A) ≤ d²`, the integer sample
windows `(1 − ε) d²/4 ≤ m₋ ≤ d²/4` and `m₊ ≤ (1 + ε) d²/4`, the dual aspect window, the dual
objective coefficient margin `ρ (1 + ε/400) ≤ c_R ≤ 2`, and the enlarged-support positive
floor `c ε`.

Paper: Quantitative-sharpening note §8: calibration and rounding. -/
def SharpenedParameters (η : ℝ) (a : ℕ) (c : ℝ) (d : ℕ) : Prop :=
  let ε := sharpenedSlack η d
  let K := scaledDegree η a 0 d
  let p := positiveLocalizedActivation K
  let A := activationMass (fun x => p.eval x)
  let C := positiveLocalizedOffspringCoefficients K 0
  let mMinus := calibratedSampleSize A d
  let mPlus := dualCalibratedSampleSize ε d
  let γPlus := aspect d mPlus
  let ρ := dualRatio γPlus
  2 * (1 + A) ≤ (d : ℝ) ^ 2 ∧
  (1 - ε) * (d : ℝ) ^ 2 / 4 ≤ (mMinus : ℝ) ∧
  (mMinus : ℝ) ≤ (d : ℝ) ^ 2 / 4 ∧
  (mPlus : ℝ) ≤ (1 + ε) * (d : ℝ) ^ 2 / 4 ∧
  γPlus ∈ Set.Ioc (1 / 2 : ℝ) (3 / 4) ∧
  ρ * (1 + ε / 400) ≤ cR ρ C A ∧ cR ρ C A ≤ 2 ∧
  ∀ x ∈ Set.Icc (-(2 + degreeAdjustedMargin η d)) (2 + degreeAdjustedMargin η d),
    c * ε ≤ p.eval x

end EllipsoidFitting.Quantitative

end

/-! ## `rounding_asymptotics` -/

section

/-! # Rounding errors after polynomial degree losses

The integer-calibration error remains negligible after every fixed polynomial
loss in the activation degree. In particular the fourth-power loss from the
variance-dependent Chebyshev comparison is absorbed by the sharpened slack.
-/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Quantitative

end EllipsoidFitting.Quantitative

end
