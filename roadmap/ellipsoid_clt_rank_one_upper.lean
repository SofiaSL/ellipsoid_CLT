import roadmap.ellipsoid_clt_rank_one_lower
import roadmap.ellipsoid_clt_joint_coupling
import roadmap.ellipsoid_clt_joint_transport
import roadmap.ellipsoid_clt_joint_uncap
import roadmap.ellipsoid_clt_score_limits

/-!
# Unrestricted ellipsoid fitting in the critical window

Use the same cloud at each of the fixed levels. Stopped second moments
control the centered dimension difference. The nonnegative cost of
removing the cap only needs a first moment. Together they give the
calibrated score estimate and exclude unrestricted fits on a deficit.
-/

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

theorem pilotExclusion (hm : CriticalScale m α) : PilotExclusion m :=
  Offset.exclusion_of_scores hm (Offset.scoreEstimate hm)

/-- Exact critical fitting probability for unrestricted Gaussian samples. -/
theorem shiftedFitProfile : ShiftedFitProfile :=
  fun _ _ hm => (section_limit_iff_pilotExclusion (pilotLaw hm) (pilotCompletion hm)).mpr
    (pilotExclusion hm)

theorem rankOne_section_upper (hm : CriticalScale m α) : SectionUpperBound m α :=
  (tendsto_order.mp (shiftedFitProfile m α hm)).2

end EllipsoidFitting.CriticalCLT
