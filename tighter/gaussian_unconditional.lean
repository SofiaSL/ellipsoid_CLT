import tighter.gaussian_corollaries_conditional
import tighter.gaussian_final_conditional
import tighter.gordon_escape
import tighter.gordon_minmax_matE

/-!
# The Gaussian side, unconditionally

Coordinator-owned integration file. It instantiates the Gaussian gap (GAP_G) results of
`tighter.gaussian_corollaries_conditional` and `tighter.gaussian_final_conditional` with the proved
Gordon escape statement `gordonEscapeStatement` (A01). The Gaussian fit (FIT_G) is already
unconditional as `fit_final_unconditional` (A04).
-/

open MeasureTheory

namespace EllipsoidFitting.TighterWindow

/-- GAP_G with no remaining hypotheses beyond the scalar ones. -/
theorem gap_final_unconditional {d k : ℕ} {f β : ℝ}
    (hβ : 0 ≤ β) (hd : 5 ≤ d) (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hfd : 252 ≤ f * (d : ℝ) ^ 2)
    (hn_lo : (1 + f) * muD d ≤ ((k + 1 : ℕ) : ℝ))
    (hn_hi : ((k + 1 : ℕ) : ℝ) ≤ (1 + f) * muD d + 1) :
    designMeasure (MatE d) (k + 1)
        {X | ridgePhi (traceDomain d) frobPair frobRidge (featG X) β < f ^ 2 / 98}
      ≤ ENNReal.ofReal (Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392))) :=
  gap_final_conditional (gordonEscapeStatement (MatE d)) hβ hd hf0 hf1 hfd hn_lo hn_hi

/-- The expectation form of GAP_G used by the comparison assemblies, unconditionally. -/
theorem gap_barrier_expectation_unconditional {d k : ℕ} {f β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hd : 5 ≤ d) (hf0 : 0 < f) (hf1 : f ≤ 1 / 2)
    (hfd : 252 ≤ f * (d : ℝ) ^ 2)
    (hn_lo : (1 + f) * muD d ≤ ((k + 1 : ℕ) : ℝ))
    (hn_hi : ((k + 1 : ℕ) : ℝ) ≤ (1 + f) * muD d + 1) :
    f ^ 2 / 98 * (1 - Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392))) ≤
      ∫ X, barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier (featG X) β γ
        ∂(designMeasure (MatE d) (k + 1)) :=
  gap_barrier_expectation_gordon_only (gordonEscapeStatement (MatE d)) hβ hγ hd hf0 hf1 hfd
    hn_lo hn_hi

end EllipsoidFitting.TighterWindow
