import Ellipsoid.CLT.goe_limit
import Ellipsoid.CLT.inward
import Ellipsoid.CLT.offset_directional
import Ellipsoid.CLT.separator_complete
import Ellipsoid.CLT.shift_terminal

/-! # The pilot law and the rank-one lower bound -/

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

end EllipsoidFitting.CriticalCLT
