import Mathlib
import tighter.lower_final4
import tighter.upper_integrated6
import tighter.gordon_escape
import tighter.window_bridge

/-!
# The two-sided window at `f_K = K d^(-1/14) L^(5/14)` (integration target, worker A03)

**Conditional module.** Combines A02's upper theorem `Upper.upper_tendsto_zero_integrated6`
(Gordon escape discharged by A01's `gordonEscapeStatement`, small ball by A07) with A03's
`lower_tendsto_one_final4` (Gordon min–max by A04, FIT_G, Hanson–Wright, KS Lemma 2.2, KS (26)
on the box, box integrability, Prop 3.3 ⇐ (44)), at `K = upperK0 CmU 1 + 1`.

Remaining named hypotheses (owner):
* `hmeanU` — KS (25) mean bound on `R_d°` with `-log det`, repository sample (A02, `KSRowStep`/
  `KSRowLocal` chain; A05 for the leave-one-out row localisation);
* `hmeanL : LowerKSMeanInput CmL n0L` — KS (25) on the moving box `R_d^(f/98, 2450/f)` (A02,
  domain-generic chain);
* `hup : KSUpperHyp` — KS Prop. 3.1 (45), ALPTJ Theorem 3.3 (A04);
* `h44 : KS44Hyp` — KS (44), same ALPTJ input (A04);
* `hlt : KSLightTailHyp` — KS Prop. 3.4 (A11).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- The upper side's KS (25) input (A02's `hmean` of `Upper.upper_tendsto_zero_integrated6`). -/
def UpperKSMeanInput (Cm n0 : ℝ) : Prop :=
  ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
    KSMeanBound (gaussianSample d n) (designMeasure (MatE d) n) (traceDomain d)
      logDetBarrier β γ (fun v => Upper.wArr v) (fun X => featG (d := d) X)
      (Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n))

/-- **Two-sided window at the `d^(-1/14) L^(5/14)` scale (conditional).** -/
theorem two_sided_window_conditional {CmU n0U CmL n0L : ℝ} (hCmU : 0 ≤ CmU) (hCmL : 0 ≤ CmL)
    (hmeanU : UpperKSMeanInput CmU n0U)
    (hmeanL : LowerKSMeanInput CmL n0L)
    (hup : ∀ K : ℝ, 0 < K → KSUpperHyp (mMinus (fK K)))
    (h44 : ∀ K : ℝ, 0 < K → KS44Hyp (mMinus (fK K)))
    (hlt : ∀ K : ℝ, 0 < K → KSLightTailHyp (mMinus (fK K))) :
    ∃ K : ℝ, 0 < K ∧ RelativeWindow (fK K) := by
  obtain ⟨hK0, hupper⟩ := Upper.upper_tendsto_zero_integrated6 (n0 := n0U) hCmU
    (fun d => gordonEscapeStatement (MatE d)) hmeanU
  set K := Upper.upperK0 CmU 1 + 1
  have hK : 0 < K := by positivity
  refine ⟨K, hK, relativeWindow_of_endpoints ?_ ?_⟩
  · refine lower_tendsto_one_final4 hK hCmL hmeanL (hup K hK) (h44 K hK) (hlt K hK) _ ?_
    filter_upwards [eventually_fK_le K (show (0 : ℝ) < 1 by norm_num)] with d hd
    exact mMinus_le hd
  · exact hupper K (by linarith) _ (Eventually.of_forall fun d => le_mPlus)

/-- Corollary: every fixed exponent `0 < c < 1/14`. -/
theorem two_sided_window_rpow_conditional {CmU n0U CmL n0L : ℝ} (hCmU : 0 ≤ CmU)
    (hCmL : 0 ≤ CmL)
    (hmeanU : UpperKSMeanInput CmU n0U)
    (hmeanL : LowerKSMeanInput CmL n0L)
    (hup : ∀ K : ℝ, 0 < K → KSUpperHyp (mMinus (fK K)))
    (h44 : ∀ K : ℝ, 0 < K → KS44Hyp (mMinus (fK K)))
    (hlt : ∀ K : ℝ, 0 < K → KSLightTailHyp (mMinus (fK K))) {c : ℝ} (hc : c < 1 / 14) :
    RelativeWindow (fun d => (d : ℝ) ^ (-c)) := by
  obtain ⟨K, -, hW⟩ := two_sided_window_conditional hCmU hCmL hmeanU hmeanL hup h44 hlt
  exact relativeWindow_rpow_of_fK hW hc

/-- Corollary: the exponent `1/15`. -/
theorem two_sided_window_one_fifteenth_conditional {CmU n0U CmL n0L : ℝ} (hCmU : 0 ≤ CmU)
    (hCmL : 0 ≤ CmL)
    (hmeanU : UpperKSMeanInput CmU n0U)
    (hmeanL : LowerKSMeanInput CmL n0L)
    (hup : ∀ K : ℝ, 0 < K → KSUpperHyp (mMinus (fK K)))
    (h44 : ∀ K : ℝ, 0 < K → KS44Hyp (mMinus (fK K)))
    (hlt : ∀ K : ℝ, 0 < K → KSLightTailHyp (mMinus (fK K))) :
    RelativeWindow (fun d => (d : ℝ) ^ (-(1 / 15 : ℝ))) := by
  obtain ⟨K, -, hW⟩ := two_sided_window_conditional hCmU hCmL hmeanU hmeanL hup h44 hlt
  exact relativeWindow_one_fifteenth_of_fK hW

end EllipsoidFitting.TighterWindow
