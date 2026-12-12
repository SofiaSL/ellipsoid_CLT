import Mathlib
import tighter.lower_generic_domain
import tighter.exact_sparse

/-!
# Lower side, integration round 5 (worker A03)

Successor of `lower_tendsto_one_final2` with further hypotheses discharged:

* Gordon's min–max statement is kept as `hG` here; it is discharged by A04's `gordonMinMax_holds` in `lower_final4` (pending a name clash in A01's `gordon_escape_compact`);
* KS (26) on the box: `lowerKSVarianceInput_holds` (generalized A06 Efron–Stein argument);
* the box `L²`/integrability side conditions: `lowerBoxIntegrability_holds`;
* KS Proposition 3.3 reduced to the a priori event (44): A06's `ksSparseHyp_of_ks44`.

Remaining named hypotheses: `LowerKSMeanInput` (KS (25) on the box), `KSUpperHyp`
(KS Prop. 3.1 (45)), `KS44Hyp` (KS (44)), `KSLightTailHyp` (KS Prop. 3.4).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

theorem lower_tendsto_one_final3 {K Cm n0 : ℝ} (hK : 0 < K) (hCm : 0 ≤ Cm)
    (hG : ∀ d : ℕ, GordonMinMaxStatement (MatE d)) (hmean : LowerKSMeanInput Cm n0) (hup : KSUpperHyp (mMinus (fK K)))
    (h44 : KS44Hyp (mMinus (fK K))) (hlt : KSLightTailHyp (mMinus (fK K)))
    (n : ℕ → ℕ) (hn : ∀ᶠ d in atTop, (n d : ℝ) ≤ (1 - fK K d) * center d) :
    Tendsto (fun d => fitProb d (n d)) atTop (𝓝 1) :=
  lower_tendsto_one_final2 hK hCm hG hmean
    (lowerKSVarianceInput_holds n0) lowerBoxIntegrability_holds hup (ksSparseHyp_of_ks44 h44)
    hlt n hn

end EllipsoidFitting.TighterWindow
