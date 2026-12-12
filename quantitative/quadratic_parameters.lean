import quantitative.endpoint
import quantitative.witness_calibration
import graph.fixed.cost

/-!
# Quadratic parameters

This module collects the following parts, each in its own section:

- `endpoint_parameters`: A common degree and a fixed slack constant for both threshold witnesses
- `quadratic_parameters`: Calibrated primal and dual witnesses with inverse-cubic slack
-/

/-! ## `endpoint_parameters` -/

section

/-! # A common degree and a fixed slack constant for both threshold witnesses -/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Quantitative
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion

private theorem exists_endpoint_degree_for_cost (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ B * c^4 < 1/4 := by
  let t := max 1 B
  have ht : 1 ≤ t := le_max_left _ _
  have hb : B ≤ t := le_max_right _ _
  let c : ℝ := 1 / (8*t)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; apply (div_le_one (by positivity)).mpr; linarith
  have h4 : c^4 ≤ c := by simpa using pow_le_pow_of_le_one hc.le hc1 (by norm_num : 1 ≤ 4)
  have ht0 : 0 < t := by linarith
  refine ⟨c, hc, hc1, ?_⟩
  calc
    B*c^4 ≤ t*c^4 := mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ t*c := mul_le_mul_of_nonneg_left h4 ht0.le
    _ = 1/8 := by dsimp only [c]; field_simp
    _ < 1/4 := by norm_num


end EllipsoidFitting.Quantitative

end

/-! ## `quadratic_parameters` -/

section

/-! # Calibrated primal and dual witnesses with inverse-cubic slack -/

open Filter Topology Asymptotics
namespace EllipsoidFitting.Quantitative
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion

/-- The additive half-width coefficient for a quadratic graph budget `E`.
The activation mass contributes the first factor, and the degree prefactor
`1 / (3 * √(max 1 E))` contributes the inverse cube. -/
noncomputable def quadraticSlackCoefficient (E : ℝ) : ℝ :=
  ((4 * 16386^2 + 8 * 16386 + 9) / 8) * (3 * Real.sqrt (max 1 E))^3


namespace quadraticDegree

theorem defect_nonneg (C : ℝ) (K d : ℕ) : 0 ≤ witnessDefect C K d := by
  have hmass : 0 ≤ activationMass (fun x => (positiveLocalizedActivation K).eval x) := by
    linarith only [positiveLocalizedActivation_gap_nonneg K]
  unfold witnessDefect witnessRoundingLoss
  positivity

theorem defect_fourth_of_rounding {C : ℝ} (hC : 0 ≤ C) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hround : (fun d => (K d : ℝ)^5 / (d : ℝ)^2) =o[atTop] inverseDegreeCube K) :
    (fun d => witnessDefect C (K d) d * (12*K d+3 : ℝ)^4) =o[atTop] inverseDegreeCube K := by
  have hsum := ((neg_power hK (by norm_num : (3:ℝ)<12)).const_mul_left (3*15^4 : ℝ)).add
    (hround.const_mul_left (6*(C+1)*15^4))
  apply IsBigO.trans_isLittleO _ hsum
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hK.eventually_ge_atTop 1,
    (positiveLocalizedActivation_mass_tendsto.comp hK).eventually_le_const (by norm_num : (1:ℝ)<2)]
    with d hk hm
  rw [Real.norm_of_nonneg (mul_nonneg (defect_nonneg C _ _) (by positivity))]
  simpa only [Real.rpow_two] using endpointDegree.defect_bound hC (d := d) hk hm





end quadraticDegree

/-- The scalar witness at any degree schedule for which rounding and trace errors fit the
inverse-cubic window. Both logarithmic and polynomial schedules use this calibration. -/
noncomputable def inverseCubeWitness {K : ℕ → ℕ} {τ : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (htrunc : ∀ᶠ k : ℕ in atTop, SharpenedTruncation k C 16)
    (hK : Tendsto K atTop atTop)
    (hdim : (fun d : ℕ => 1 / (d:ℝ)^2) =o[atTop] inverseDegreeCube K)
    (hdefect : (fun d => witnessDefect C (K d) d * (12*K d+3 : ℝ)^4) =o[atTop] inverseDegreeCube K)
    (hcomparison : ∀ᶠ d in atTop, 0 ≤ τ d + witnessDefect C (K d) d ∧
      τ d + witnessDefect C (K d) d ≤ 1/8 ∧
      ((12*K d+2 : ℕ) : ℝ)^2 * (τ d + witnessDefect C (K d) d) ≤ 1) :
    CalibratedWitness 0 (inverseDegreeCube K) τ := by
  let δ := inverseDegreeCube K
  let A : ℝ := 4 * 16386^2 + 8*16386 + 9
  let w := 4*(A/8)
  have hw : 1 ≤ w := by norm_num [w, A]
  let plus := fun d => dualCalibratedSampleSize (w*δ d) d
  have hround : ∀ᶠ d in atTop, 8 ≤ δ d * (d:ℝ)^2 := by
    have hh := hdim.def
      (by norm_num : (0:ℝ)<1/8)
    filter_upwards [hh, quadraticDegree.slack_pos hK, eventually_gt_atTop 0] with d hd hs hdpos
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hs.le] at hd
    have h := (div_le_iff₀ (sq_pos_of_pos (by exact_mod_cast hdpos : 0 < (d:ℝ)))).mp hd
    change (1:ℝ) ≤ 1/8 * δ d * (d:ℝ)^2 at h
    linarith only [h]
  have hcal : ∀ᶠ d in atTop, WitnessCalibration (δ d) (w*δ d) (τ d) (1/32) (K d) d (plus d) := by
    filter_upwards [quadraticDegree.slack_pos hK, eventually_ge_atTop 3,
      ((quadraticDegree.slack_tendsto hK).const_mul w).eventually_le_const (by norm_num : w*0 < 1/2),
      hround, hK.eventually_ge_atTop 1, hK.eventually positiveLocalizedOffspringCoefficients_zero_eventually_half]
      with d hδ hd hwin hr hk hzero
    have hwide : δ d ≤ w*δ d := le_mul_of_one_le_left hδ.le hw
    refine witnessCalibration_of_gap hd hδ hwide hwin
      (hr.trans (mul_le_mul_of_nonneg_right hwide (sq_nonneg _))) ?_ hzero ?_
    · have hmass := positiveLocalizedActivation_gap_le (K d)
      change _ ≤ A / (2*(K d:ℝ)+1)^3 at hmass
      have hδeq : δ d = ((K d:ℝ)^3)⁻¹ := by
        dsimp [δ,inverseDegreeCube]; rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat]
      have hsmall : A / (2*(K d:ℝ)+1)^3 ≤ (A/8) / (K d:ℝ)^3 := by
        calc
          _ ≤ A / (2*(K d:ℝ))^3 := by gcongr; linarith
          _ = _ := by rw [mul_pow]; ring
      rw [hδeq]
      change _ ≤ 1 + 4*(A/8)*((K d:ℝ)^3)⁻¹/4
      linarith only [hmass.trans hsmall,
        show (A/8) / (K d:ℝ)^3 = (A/8)*((K d:ℝ)^3)⁻¹ by rfl]
    · intro x _
      apply le_trans _ (positiveLocalizedActivation_global_floor (K d) x)
      have hkR : (1:ℝ) ≤ K d := by exact_mod_cast hk
      dsimp [δ, inverseDegreeCube, localizedFloor]
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat]
      have hpow := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*(K d:ℝ)+1)
        (show 2*(K d:ℝ)+1 ≤ 3*K d by linarith) 3
      field_simp
      nlinarith only [hpow, pow_nonneg (Nat.cast_nonneg (α:=ℝ) (K d)) 3]
  exact {
    degree := K, samplePlus := plus, cutoff := C, cutoff_pos := hC,
    width := w, width_ge_one := hw, floor := 1/32, floor_pos := by norm_num,
    degree_tendsto := hK, slack_pos := quadraticDegree.slack_pos hK,
    slack_tendsto := quadraticDegree.slack_tendsto hK,
    degree_geometric := quadraticDegree.geometric hK,
    defect_fourth_isLittleO_slack := hdefect,
    eventually_comparison_parameters := hcomparison,
    parameters := (hK.eventually htrunc).and hcal }


end EllipsoidFitting.Quantitative

end
