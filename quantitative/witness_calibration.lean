import quantitative.endpoint
import graph.sharpened_truncation
import graph.unrestricted_wick_pairing_count
import quantitative.witness_geometry
import graph.construction.limits
import random_matrix.hermite_contractions

/-!
# Witness calibration

This module collects the following parts, each in its own section:

- `quadratic_degree`: Degree and error scales at the square-root logarithmic cutoff
- `sharpened_main`: The two halves of the main theorems
- `witness_calibration`: Integer sample calibration for an independently chosen degree
-/

/-! ## `quadratic_degree` -/

section

/-! # Degree and error scales at the square-root logarithmic cutoff -/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Quantitative


noncomputable def inverseDegreeCube (K : ℕ → ℕ) (d : ℕ) : ℝ := (K d : ℝ)^(-(3 : ℝ))
noncomputable def inverseDegreeEighth (K : ℕ → ℕ) (d : ℕ) : ℝ := (K d : ℝ)^(-(8 : ℝ))

namespace quadraticDegree

variable {c : ℝ}



theorem slack_pos {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∀ᶠ d in atTop, 0 < inverseDegreeCube K d := by
  filter_upwards [hK.eventually_gt_atTop 0] with d hk
  exact Real.rpow_pos_of_pos (by exact_mod_cast hk) _

theorem slack_tendsto {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    Tendsto (inverseDegreeCube K) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3)).comp (tendsto_natCast_atTop_atTop.comp hK)

theorem neg_power {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) {p : ℝ} (hp : 3 < p) :
    (fun d => (K d : ℝ)^(-p)) =o[atTop] inverseDegreeCube K := by
  apply isLittleO_of_tendsto'
  · exact (slack_pos hK).mono fun _ hd hz => (hd.ne' hz).elim
  apply ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
    (tendsto_natCast_atTop_atTop.comp hK)).congr'
  filter_upwards [hK.eventually_gt_atTop 0] with d hk
  change (K d : ℝ)^(-(p-3)) = _ / (K d : ℝ)^(-(3:ℝ))
  rw [show -(p-3) = -p - (-3 : ℝ) by ring, Real.rpow_sub (by exact_mod_cast hk)]

theorem geometric {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (fun d => r ^ K d) =o[atTop] inverseDegreeCube K := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop (neg_pos.mpr (Real.log_neg hr hr1)) (-3)).comp_tendsto
    (tendsto_natCast_atTop_atTop.comp hK)
  apply h.congr_left
  intro d
  simp [Function.comp_def, mul_comm (Real.log r), Real.exp_nat_mul, Real.exp_log hr]

/-- Every fixed polynomial of a sublogarithmic degree, divided by a dimension power,
is negligible on the inverse-cubic scale. -/
theorem pow_div_dimension {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hle : ∀ᶠ d in atTop, (K d : ℝ) ≤ Real.log d) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (fun d => (K d : ℝ)^n / (d : ℝ)^t) =o[atTop] inverseDegreeCube K := by
  apply isLittleO_of_tendsto'
  · exact (slack_pos hK).mono fun _ hd hz => (hd.ne' hz).elim
  have hlog := (isLittleO_log_rpow_rpow_atTop ((n+3 : ℕ) : ℝ) ht).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ hlog
  · exact Eventually.of_forall (fun d => div_nonneg (by positivity)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · filter_upwards [hle, hK.eventually_gt_atTop 0] with d hd hk
    unfold inverseDegreeCube
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat, div_inv_eq_mul]
    change (K d : ℝ)^n / (d : ℝ)^t * (K d : ℝ)^3 ≤ Real.log (d : ℝ)^((n+3 : ℕ):ℝ) / (d : ℝ)^t
    rw [div_mul_eq_mul_div, ← pow_add, Real.rpow_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hd _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)


end quadraticDegree
end EllipsoidFitting.Quantitative

end

/-! ## `sharpened_main` -/

section

/-!
# The two halves of the main theorems

Generic calibration lemmas: from construction control at the two calibrated sample sizes,
`primal_threshold_of_constructionControl`-style statements give threshold conclusions at the
slack carried by the witness. The main theorems instantiate them with the polynomial witness.
-/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Quantitative
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion
  EllipsoidFitting.Graph.VerticalTailVariance

private theorem eventually_radius_budget {η : ℝ} {e : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (he : e =o[atTop] sharpenedSlack η) :
    ∀ᶠ d in atTop, e d ≤ c * sharpenedSlack η d := by
  filter_upwards [he.def hc, eventually_sharpenedSlack_pos η] with d hd hε
  simp only [Real.norm_eq_abs, abs_of_pos hε] at hd
  exact (le_abs_self _).trans hd




end EllipsoidFitting.Quantitative

end

/-! ## `witness_calibration` -/

section

/-! # Integer sample calibration for an independently chosen degree -/

namespace EllipsoidFitting.Quantitative

/-- A quarter-window activation gap suffices for both samples, including the
smaller margin `δ` used in the dual objective and spectral floor. -/
theorem witnessCalibration_of_gap {K d : ℕ} {δ window τ floor : ℝ}
    (hd : 3 ≤ d) (hδ : 0 < δ) (hwin : δ ≤ window) (hwin1 : window ≤ 1/2)
    (hround : 8 ≤ window * (d : ℝ)^2)
    (hmass : activationMass (fun x => (positiveLocalizedActivation K).eval x) ≤ 1 + window/4)
    (hC : 1/2 ≤ positiveLocalizedOffspringCoefficients K 0)
    (hfloor : ∀ x ∈ Set.Icc (-(2+τ)) (2+τ),
      floor * δ ≤ (positiveLocalizedActivation K).eval x) :
    WitnessCalibration δ window τ floor K d (dualCalibratedSampleSize window d) := by
  let A := activationMass (fun x => (positiveLocalizedActivation K).eval x)
  let C := positiveLocalizedOffspringCoefficients K 0
  let γ := aspect d (dualCalibratedSampleSize window d)
  change A ≤ 1 + window/4 at hmass
  change 1/2 ≤ C at hC
  have hA : 1 ≤ A := by
    have hg := positiveLocalizedActivation_gap_nonneg K
    change 0 ≤ A - 1 at hg
    linarith
  have hw := hδ.trans_le hwin
  have hγ := dualCalibratedSampleSize_aspect (by omega : 0 < d) hw hwin1 hround
  have hγhalf : 1/2 < γ := hγ.2.2.1
  have hγupper : γ ≤ 3/4 := hγ.2.2.2
  have hρ : 0 < dualRatio γ := dualRatio_pos (by linarith) (by linarith)
  have hρ1 : dualRatio γ ≤ 1 := ((dualRatio_lt_one_iff (by linarith)).mpr hγhalf).le
  have hgap : δ/4 ≤ 1 - dualRatio γ * A := by
    have hg : window/4 ≤ 1 - dualRatio γ * A :=
      dualCalibratedSampleSize_gap (by omega : 0 < d) hw hwin1 hround hmass
    linarith
  have hCabs : |C| ≤ 5 := activationCoefficients_abs_le K 0
  have hC25 : C^2 ≤ 25 := by
    have h := abs_le.mp hCabs
    nlinarith
  have hC2A : C^2 ≤ A := by
    dsimp [C, A]
    rw [← positiveLocalizedOffspringCoefficients_mass]
    exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ 0)
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsize : 2 * (1 + A) ≤ (d : ℝ)^2 := by
    nlinarith [sq_nonneg ((d : ℝ) - 3)]
  exact ⟨hsize, calibratedSampleSize_large hA (by linarith) (by linarith) hround,
    calibratedSampleSize_le_quarter hA d, (dualCalibratedSampleSize_bounds hw.le hround).2,
    ⟨hγhalf, hγupper⟩, cR_relative_margin hρ.le hρ1 (by linarith) hC25 hδ.le
      (by linarith) hgap, cR_le_two hρ.le hρ1 hC hC2A, hfloor⟩

end EllipsoidFitting.Quantitative

end
