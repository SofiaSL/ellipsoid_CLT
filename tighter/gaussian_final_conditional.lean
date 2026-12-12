import tighter.gaussian_opnorm
import tighter.features_gaussian

/-!
# GAP_G in expectation with the integrability hypothesis discharged (A06's
`integrable_barrierPhi_featG`); conditional only on `GordonEscapeStatement`.
-/

open MeasureTheory ProbabilityTheory Matrix

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

/-- **GAP_G in expectation for the barrier objective, only Gordon escape assumed.** -/
theorem gap_barrier_expectation_gordon_only (hG : GordonEscapeStatement (MatE d)) {k : ℕ}
    {f β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hd : 5 ≤ d) (hf0 : 0 < f) (hf1 : f ≤ 1 / 2)
    (hfd : 252 ≤ f * (d : ℝ) ^ 2)
    (hn_lo : (1 + f) * muD d ≤ ((k + 1 : ℕ) : ℝ))
    (hn_hi : ((k + 1 : ℕ) : ℝ) ≤ (1 + f) * muD d + 1) :
    f ^ 2 / 98 * (1 - Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392))) ≤
      ∫ X, barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier (featG X) β γ
        ∂(designMeasure (MatE d) (k + 1)) :=
  gap_barrier_expectation_conditional hG hβ hγ hd hf0 hf1 hfd hn_lo hn_hi
    (integrable_barrierPhi_featG (by omega) hβ hγ)

end EllipsoidFitting.TighterWindow
