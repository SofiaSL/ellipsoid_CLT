import Ellipsoid.CLT.joint_coupling
import Ellipsoid.CLT.joint_transport
import Ellipsoid.CLT.joint_uncap
import Ellipsoid.CLT.score_limits

/-! # Unrestricted ellipsoid fitting in the critical window -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace EllipsoidFitting.CriticalCLT
variable {m : ℕ → ℕ} {α a : ℝ}

namespace Level.Joint

theorem transport_limit (hm : CriticalScale m α) (ha : a ∈ Icc (3:ℝ) 5) :
    Transport a m :=
  transport hm ha (coupling ha) (Shift.bandEstimate a hm) (Shift.bandEstimate 4 hm)

theorem uncap_limit (hm : CriticalScale m α) (ha : a ∈ Icc (3:ℝ) 5) :
    Uncap a m :=
  uncap hm ha (capControl a) (freeControl a) (prepared hm (Shift.bandEstimate a hm))

end Level.Joint

theorem Offset.freeEstimate (hm : CriticalScale m α) : Offset.Score.FreeEstimate m :=
  Offset.Score.freeEstimate hm fun a ha =>
    ⟨Level.Shift.bandEstimate a hm,Level.Joint.transport_limit hm ha,
      Level.Joint.uncap_limit hm ha⟩

theorem Offset.scoreEstimate (hm : CriticalScale m α) : Offset.ScoreEstimate m :=
  Offset.scoreEstimate_of_free hm (Offset.freeEstimate hm)

/-- On a fixed deficit, the two signed tests exclude a fit at any trace level.
Paper: Proposition 2.8. -/
theorem pilotExclusion (hm : CriticalScale m α) : PilotExclusion m :=
  Offset.exclusion_of_scores hm (Offset.scoreEstimate hm)

/-- Exact critical fitting probability for unrestricted Gaussian samples.
Paper: Theorem 1.1. -/
theorem fitProfile : FitProfile :=
  fun _ _ hm => fit_limit_of_pilot (pilotLaw hm) (pilotCompletion hm) (pilotExclusion hm)

end EllipsoidFitting.CriticalCLT
