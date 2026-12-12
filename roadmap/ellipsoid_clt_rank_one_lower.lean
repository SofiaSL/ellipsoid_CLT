import roadmap.ellipsoid_clt_shift_terminal
import roadmap.ellipsoid_clt_goe_limit
import roadmap.ellipsoid_clt_inward
import roadmap.ellipsoid_clt_separator_complete
import roadmap.ellipsoid_clt_support_gain
import roadmap.ellipsoid_clt_offset_directional

/-!
# The pilot law and the rank-one lower bound
-/
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace EllipsoidFitting.CriticalCLT
variable {m : ℕ → ℕ} {α : ℝ}

theorem pilotStep (hm : CriticalScale m α) : PilotStepEstimate m := by
  exact PilotWidth.pilotStep_of_truncation hm (PilotWidth.truncatedEstimate hm)
    (PilotWidth.localComparison hm (PilotWidth.Shift.simultaneous hm))

theorem pilotLaw (hm : CriticalScale m α) : PilotLaw m α :=
  pilotLaw_of_energy hm initialEnergyCLT (pilotStep hm)

theorem pilotCompletion (hm : CriticalScale m α) : PilotCompletion m :=
  pilotCompletion_of_support (Separator.separatorSpread hm)
    (Spectral.pilotSupport hm Spectral.inwardEstimate
      (PilotWidth.Shift.pilot_mixed hm (PilotWidth.Shift.simultaneous hm)))

/-- A fit exists on a pilot surplus with vanishing exceptional probability. -/
theorem rankOne_section_lower (hm : CriticalScale m α) : SectionLowerBound m α :=
  sectionLowerBound_of_pilot (pilotLaw hm) (pilotCompletion hm)

/-- The proposed one-leg centering gives the wrong threshold law for the real sample. -/
theorem not_reference_CLT :
    ¬ TendstoInDistribution standardizedThreshold atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 1) :=
  not_reference_CLT_of_sectionLowerBound floor_center_criticalScale
    (rankOne_section_lower floor_center_criticalScale)

theorem not_actualFitProfile : ¬ ActualFitProfile :=
  not_actualFitProfile_of_sectionLowerBound floor_center_criticalScale
    (rankOne_section_lower floor_center_criticalScale)

end EllipsoidFitting.CriticalCLT
