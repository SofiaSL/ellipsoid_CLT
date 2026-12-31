import Ellipsoid.CLT.goe_limit
import Ellipsoid.CLT.row_truncated
import Ellipsoid.CLT.shift_terminal
import Ellipsoid.CLT.inward
import Ellipsoid.CLT.offset_directional
import Ellipsoid.CLT.separator_complete

/-! # The dimension surplus and completion on a surplus -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace EllipsoidFitting.CriticalCLT
variable {m : ℕ → ℕ} {α : ℝ}

/-- The one-row characteristic function estimate, with errors summable up to the reserve.
Paper: Lemma 5.14. -/
theorem pilotStep (hm : CriticalScale m α) : PilotStepEstimate m := by
  exact PilotWidth.pilotStep_of_truncation hm (PilotWidth.truncatedEstimate hm)
    (PilotWidth.localComparison hm (PilotWidth.Shift.simultaneous hm))

/-- The dimension surplus Z_d converges in law to N(x, σ²) in the critical window.
Paper: Proposition 1.2. -/
theorem surplus_CLT {x : ℝ} (hm : CriticalScale m x) :
    TendstoInDistribution (fun d => pilotSurplusRV (d := d) (m := m d))
      atTop id (fun d => pilotLawMeasure d (m d)) (gaussianReal x sigmaSq.toNNReal) :=
  surplus_CLT_of_energy hm initialEnergyCLT (pilotStep hm)

/-- Read the closed upper tails of the surplus limit.
Paper: Proposition 1.2. -/
theorem pilotLaw (hm : CriticalScale m α) : PilotLaw m α :=
  pilotLaw_of_surplus_CLT (surplus_CLT hm)

/-- A positive surplus permits a capped fit at level four.
Paper: Proposition 2.5. -/
theorem pilotCompletion (hm : CriticalScale m α) : PilotCompletion m :=
  pilotCompletion_of_support (Separator.separatorSpread hm)
    (Spectral.pilotSupport hm Spectral.inwardEstimate
      (PilotWidth.Shift.pilot_mixed hm (PilotWidth.Shift.simultaneous hm)))

end EllipsoidFitting.CriticalCLT
