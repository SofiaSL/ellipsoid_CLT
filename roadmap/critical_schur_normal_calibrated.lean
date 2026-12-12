import roadmap.critical_schur_normal_schedule
import roadmap.critical_window_construction

open Filter Matrix MeasureTheory Topology
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  polynomialWitness VerticalLongNormalOccupied VerticalLongFiniteCoefficients HorizontalSpaceSupport
open private near_trial_gates calibrated_backtrack_inputs from roadmap.critical_window_construction

local notation "horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

private theorem normal_horizon_factor {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ d : ℕ in atTop, 2*primitiveFrobConstant*((horizon d:ℝ)+1) ≤ (d:ℝ)^(ε/4) := by
  have hp : 0<ε/8 := by positivity
  have h := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually_ge_atTop (2*primitiveFrobConstant),horizon_fourth_rpow hp,eventually_gt_atTop (0:ℕ)] with d hc hN hd
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have h0 : (0:ℝ)≤ horizon d := Nat.cast_nonneg _
  have hle : (horizon d:ℝ)+1≤((horizon d:ℝ)+2)^4 := by
    exact (by linarith only [h0] : (horizon d:ℝ)+1≤(horizon d:ℝ)+2).trans
      (le_self_pow₀ (by linarith only [h0]) (by decide : 4≠0))
  have h1 : 2*primitiveFrobConstant*((horizon d:ℝ)+1)≤(d:ℝ)^(ε/8)*(d:ℝ)^(ε/8) :=
    mul_le_mul hc (hle.trans hN) (by positivity) (Real.rpow_nonneg hd'.le _)
  apply h1.trans_eq
  rw [←Real.rpow_add hd']
  congr 1
  ring

/-- On both calibrated schedules the full MP propagation of the initial occupied-row
normal forcing fits inside the near-critical seed radius. -/
theorem calibrated_initial_normal_response {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ→ℕ} {c : ℕ→ℕ→ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => QFBound
      (initialNormalResponse v (aspect d (m d)) (source ε c S d) (horizon d)) (seedRate ε d)) := by
  intro S
  let P := witness hε hu
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact P.endpointPrimalAdmissible
    · exact P.endpointDualAdmissible
  have hgood := initial_normal_response_good (m:=m) (N:=horizon) hε (fun d => aspect d (m d)) (source ε c S)
    (by filter_upwards [ha.aspect_range,feedback_dimensions ha] with d h hm; exact ⟨hm.2.2,h⟩)
    (by
      filter_upwards [calibrated_backtrack_inputs hε hu hs fam] with d h τ hτ
      exact InitialWrapHermite.degreeFourRows_of_horizontalShape (horizontalSpace_support
        (properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h.2.2.1)) τ hτ))
    (calibrated_deleted_source_energy hε hu hs fam) (normal_horizon_factor hε)
    ((near_trial_gates ha).mono (.of_forall fun _ _ h => h.1))
  simpa only [seedRate,show -(1/2-ε/2)=-1/2+ε/2 by ring] using hgood

end EllipsoidFitting.Roadmap.VerticalPolynomial
