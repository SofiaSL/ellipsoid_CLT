import Mathlib
import tighter.ks_mean_discharge

/-!
# Two-sided window with the KS mean inputs reduced to the per-row input (worker A03)

Corollary of `two_sided_window_conditional` with `UpperKSMeanInput` and `LowerKSMeanInput`
discharged by A02's `KSMeanGen.upperKSMeanInput_of_rowInput` / `lowerKSMeanInput_of_rowInput`.

Remaining named hypotheses (owner): the per-row leave-one-out input `KSRowInput` on `R_d°`
(`hrowU`) and on the moving box (`hrowL`) (A05); `KSUpperHyp`, `KS44Hyp` (A04);
`KSLightTailHyp` (A11/A03).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

theorem two_sided_window_rowInput {n0U n0L C8 cV : ℝ} (hC8 : 0 < C8) (hcV : 0 ≤ cV)
    (hrowU : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ →
      n0U ≤ (n : ℝ) * γ →
      ∃ V : ℝ, 0 < V ∧ Real.sqrt V ≤ cV / β * (d * Real.sqrt d) ∧
        KSMeanGen.KSRowInput (traceDomain d) logDetBarrier n β γ C8 V)
    (hrowL : ∀ (d n : ℕ) (β γ f : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ →
      n0L ≤ (n : ℝ) * γ → 0 < f → f < 1 →
      ∃ V : ℝ, 0 < V ∧ Real.sqrt V ≤ cV / β * (d * Real.sqrt d) ∧
        KSMeanGen.KSRowInput (boxDomain d (f / 98) (2450 / f)) (boxBarrier (f / 98) (2450 / f))
          n β γ C8 V)
    (hup : ∀ K : ℝ, 0 < K → KSUpperHyp (mMinus (fK K)))
    (h44 : ∀ K : ℝ, 0 < K → KS44Hyp (mMinus (fK K)))
    (hlt : ∀ K : ℝ, 0 < K → KSLightTailHyp (mMinus (fK K))) :
    ∃ K : ℝ, 0 < K ∧ RelativeWindow (fK K) := by
  have hcm : 0 ≤ KSMeanGen.cmOf C8 480 cV := by
    unfold KSMeanGen.cmOf; positivity
  exact two_sided_window_conditional hcm hcm (KSMeanGen.upperKSMeanInput_of_rowInput hC8 hcV hrowU)
    (KSMeanGen.lowerKSMeanInput_of_rowInput hC8 hcV hrowL) hup h44 hlt

end EllipsoidFitting.TighterWindow
