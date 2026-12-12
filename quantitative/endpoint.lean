import graph.sharpened_truncation
import graph.unrestricted_wick_pairing_count
import quantitative.witness_geometry
import graph.vertical.limits

/-!
# Endpoint

This module collects the following parts, each in its own section:

- `endpoint_setup`: Calibrated witnesses with an independently chosen activation degree
- `endpoint_degree`: Constant multiples of the endpoint degree
- `endpoint_calibration`: Integer sample calibration at the fixed-constant endpoint
-/

/-! ## `endpoint_setup` -/

section

/-! # Calibrated witnesses with an independently chosen activation degree

The sample gap may have a fixed positive prefactor, while every error is measured
against the original slack. This separates selection of the degree from the scalar
and probabilistic estimates for the two witnesses.
-/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Quantitative
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion

/-- Scalar witness geometry with asymptotic errors measured at the base slack. -/
structure CalibratedWitness (η : ℝ) (slack : ℕ → ℝ := sharpenedSlack η)
    (margin : ℕ → ℝ := degreeAdjustedMargin η) extends WitnessGeometry η slack margin where
  slack_tendsto : Tendsto slack atTop (𝓝 0)
  degree_geometric : ∀ {r : ℝ}, 0 < r → r < 1 →
    (fun d => r ^ degree d) =o[atTop] slack
  defect_fourth_isLittleO_slack :
    (fun d => witnessDefect cutoff (degree d) d * (12 * degree d + 3 : ℝ)^4)
      =o[atTop] slack
  eventually_comparison_parameters : ∀ᶠ d in atTop,
    0 ≤ margin d + witnessDefect cutoff (degree d) d ∧
    margin d + witnessDefect cutoff (degree d) d ≤ 1/8 ∧
    ((12 * degree d + 2 : ℕ) : ℝ)^2 *
      (margin d + witnessDefect cutoff (degree d) d) ≤ 1


namespace CalibratedWitness





end CalibratedWitness

end EllipsoidFitting.Quantitative

end

/-! ## `endpoint_degree` -/

section

/-! # Constant multiples of the endpoint degree -/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Quantitative


namespace endpointDegree
variable {c : ℝ}








private theorem log_power_div_dimension (p t : ℝ) (ht : 0 < t) :
    (fun d : ℕ => Real.log (d : ℝ)^p / (d : ℝ)^t) =o[atTop] sharpenedSlack 0 := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_sharpenedSlack_pos 0] with d hd hz using (hd.ne' hz).elim
  have h := (isLittleO_log_rpow_rpow_atTop (p+3/4) ht).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [tendsto_log_dimension.eventually_gt_atTop 0] with d hd
  simp [sharpenedSlack, Real.rpow_add hd, div_eq_mul_inv, mul_comm, mul_assoc]


end endpointDegree
end EllipsoidFitting.Quantitative

end

/-! ## `endpoint_calibration` -/

section

/-! # Integer sample calibration at the fixed-constant endpoint -/

open Filter Topology Asymptotics MeasureTheory

namespace EllipsoidFitting.Quantitative
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion

/-- The sixth-power kernel is nonnegative on both sides of its left endpoint.
Integrating twice gives the same positive floor on the whole real line. -/
theorem positiveLocalizedActivation_global_floor (K : ℕ) (x : ℝ) :
    localizedFloor K ≤ (positiveLocalizedActivation K).eval x := by
  rcases le_total (-2 : ℝ) x with hx | hx
  · exact positiveLocalizedActivation_floor K hx
  have hs (t : ℝ) (ht : t ≤ -2) : (localizedSlope K).eval t ≤ 0 := by
    rw [localizedSlope_eval, intervalIntegral.integral_symm]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) (localizedKernelMass_pos K).le)
      (neg_nonpos.mpr (intervalIntegral.integral_nonneg_of_forall ht (localizedKernel_nonneg K)))
  have hn := intervalIntegral.integral_nonneg (μ := volume) hx
    (f := fun t => -(localizedSlope K).eval t) (fun t ht => neg_nonneg.mpr (hs t ht.2))
  rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_symm] at hn
  rw [positiveLocalizedActivation_eval, localizedActivation_eval]
  linarith

namespace endpointDegree
variable {c : ℝ}


theorem defect_bound {C : ℝ} (hC : 0 ≤ C) {K d : ℕ} (hk : 1 ≤ K)
    (hm : activationMass (fun x => (positiveLocalizedActivation K).eval x) ≤ 2) :
    witnessDefect C K d * (12 * K + 3 : ℝ)^4 ≤
      (3*15^4 : ℝ) * (K : ℝ)^(-(12:ℝ)) +
      (6*(C+1)*15^4) * ((K:ℝ)^5 / (d:ℝ)^2) := by
  have hkR : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hk0 : (0:ℝ) < K := by linarith
  have hs := (localizedSizeCutoff_bounds hC K).2
  have hround : witnessRoundingLoss C K d ≤ (C+1) * K * (6/(d:ℝ)^2) := by
    unfold witnessRoundingLoss
    have hA : 0 ≤ activationMass (fun x => (positiveLocalizedActivation K).eval x) := by
      linarith [positiveLocalizedActivation_gap_nonneg K]
    exact mul_le_mul (by nlinarith) (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
      (by positivity) (by positivity)
  have hnon : 0 ≤ witnessDefect C K d := by
    have hm0 := positiveLocalizedActivation_gap_nonneg K
    have hmass : 0 ≤ activationMass (fun x => (positiveLocalizedActivation K).eval x) := by linarith
    unfold witnessDefect witnessRoundingLoss
    positivity
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 12*(K:ℝ)+3)
    (show 12*(K:ℝ)+3 ≤ 15*K by linarith) 4
  have hid : (K : ℝ)^(-(16:ℝ)) * (K : ℝ)^4 = (K : ℝ)^(-(12:ℝ)) := by
    rw [← Real.rpow_ofNat (K:ℝ) 4, ← Real.rpow_add hk0]
    norm_num
  calc
    _ ≤ (3 * (K : ℝ)^(-(16:ℝ)) + (C+1) * K * (6/(d:ℝ)^2)) * (15*(K:ℝ))^4 :=
      mul_le_mul (show witnessDefect C K d ≤ _ from add_le_add_right hround _) hpow (by positivity)
        (add_nonneg (by positivity) (by positivity))
    _ = _ := by rw [← hid]; ring



end endpointDegree
end EllipsoidFitting.Quantitative

end
