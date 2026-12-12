import roadmap.critical_window_construction
import roadmap.critical_interface_ordinary

/-! # The near-optimal construction and its first-collision trace estimate -/

open Filter Topology MeasureTheory
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph

/-- The untruncated second moment of the linear Gram score on the upper calibrated sample. -/
theorem first_collision_variance_gap {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) :
    ∀ᶠ d : ℕ in atTop,
      (∫ v, (dualGramScore hε hu .linear d v)^2 ∂gaussianSample d ((witness hε hu).samplePlus d)) ≤
        (d : ℝ)^(1 + ε/2) := by
  exact FirstFluctuation.dual_first_collision_ordinary_moment hε hu hs

/-- The linear test is the trace of the first collision. Clipping the square
at d² bounds the contribution of extreme realizations. -/
theorem first_collision_trace_moment {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) :
    CriticalGram.ClippedSecondMoment (ε/2) (dualGramScore hε hu .linear) :=
  clipped_of_second_moment (fun d => by unfold dualGramScore; exact CriticalGram.score_poly _ _ _)
    (first_collision_variance_gap hε hu hs)

end EllipsoidFitting.Roadmap
