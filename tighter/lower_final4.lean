import Mathlib
import tighter.lower_final3
import tighter.gordon_minmax_matE

/-!
# Lower side, round 5 with Gordon's min–max theorem discharged (worker A03)

Remaining named hypotheses: `LowerKSMeanInput`, `KSUpperHyp`, `KS44Hyp`, `KSLightTailHyp`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace EllipsoidFitting.TighterWindow

theorem lower_tendsto_one_final4 {K Cm n0 : ℝ} (hK : 0 < K) (hCm : 0 ≤ Cm)
    (hmean : LowerKSMeanInput Cm n0) (hup : KSUpperHyp (mMinus (fK K)))
    (h44 : KS44Hyp (mMinus (fK K))) (hlt : KSLightTailHyp (mMinus (fK K)))
    (n : ℕ → ℕ) (hn : ∀ᶠ d in atTop, (n d : ℝ) ≤ (1 - fK K d) * center d) :
    Tendsto (fun d => fitProb d (n d)) atTop (𝓝 1) :=
  lower_tendsto_one_final3 hK hCm (fun _ => gordonMinMax_holds) hmean hup h44 hlt n hn

end EllipsoidFitting.TighterWindow
