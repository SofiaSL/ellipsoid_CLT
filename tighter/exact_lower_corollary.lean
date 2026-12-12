import Mathlib
import tighter.exact_sparse
import tighter.lower_final
import tighter.exact_sparse_log2

/-!
# Lower side with `KSSparseHyp` replaced by the a priori event (44)

`lower_tendsto_one_final_ks44`: A03's `lower_tendsto_one_final`, with the hypothesis
`KSSparseHyp` (KS Proposition 3.3, (48)) discharged by `ksSparseHyp_of_ks44` from the named
hypothesis `KS44Hyp` (KS Proposition 3.1, (44): ALPTJ restricted isometry for `Q_I` and the
`X_I` operator-norm bound).
-/

open Filter Topology

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

theorem lower_tendsto_one_final_ks44 {K : ℝ} (hK : 0 < K)
    (hcmp : KSBoxComparisonHyp (mMinus (fK K)) betaL (lowerBoxK K)
      (fun d => refFeatureSample d (mMinus (fK K) d)))
    (hwit : GaussianWitnessHyp (mMinus (fK K)) (lowerBoxK K)
      (fun d => refFeatureSample d (mMinus (fK K) d)))
    (hdual : KSDualityLemma) (hup : KSUpperHyp (mMinus (fK K)))
    (h44 : KS44Hyp (mMinus (fK K))) (hlt : KSLightTailHyp (mMinus (fK K)))
    (n : ℕ → ℕ) (hn : ∀ᶠ d in atTop, (n d : ℝ) ≤ (1 - fK K d) * center d) :
    Tendsto (fun d => fitProb d (n d)) atTop (𝓝 1) :=
  lower_tendsto_one_final hK hcmp hwit hdual hup (ksSparseHyp_of_ks44 h44) hlt n hn

/-- The lower side with `KSSparseHyp` discharged from the correct (44), `KS44HypLog2`. -/
theorem lower_tendsto_one_final_ks44Log2 {K : ℝ} (hK : 0 < K)
    (hcmp : KSBoxComparisonHyp (mMinus (fK K)) betaL (lowerBoxK K)
      (fun d => refFeatureSample d (mMinus (fK K) d)))
    (hwit : GaussianWitnessHyp (mMinus (fK K)) (lowerBoxK K)
      (fun d => refFeatureSample d (mMinus (fK K) d)))
    (hdual : KSDualityLemma) (hup : KSUpperHyp (mMinus (fK K)))
    (h44 : KS44HypLog2 (mMinus (fK K))) (hlt : KSLightTailHyp (mMinus (fK K)))
    (n : ℕ → ℕ) (hn : ∀ᶠ d in atTop, (n d : ℝ) ≤ (1 - fK K d) * center d) :
    Tendsto (fun d => fitProb d (n d)) atTop (𝓝 1) :=
  lower_tendsto_one_final hK hcmp hwit hdual hup (ksSparseHyp_of_ks44Log2 h44) hlt n hn

end EllipsoidFitting.TighterWindow
