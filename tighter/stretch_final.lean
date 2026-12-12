import tighter.stretch_discharge
import tighter.small_ball_hybrid
import tighter.stretch_ks_moment

/-!
# The `d^(-1/8)` window with the hybrid small ball discharged (worker A08)

A10's `Hybrid.hybridSmallBallHyp` removes `HybridSmallBallHyp`.
`stretch_window_of_rowInput`: the remaining named hypotheses are the shared per-row KS input
`KSRowInputS` (Prop. 2.14/2.16 row structure for the true leave-one-out scale, shared with A02's
route) and the uniform KS Section 3 inputs.
-/

open Filter

namespace EllipsoidFitting.TighterWindow.Stretch

open EllipsoidFitting EllipsoidFitting.TighterWindow

/-- **Two-sided window `K d^(-1/8)`, conditional only on Theorem 2.9' and KS Section 3.** -/
theorem stretch_window_of_KS_final {C n0 CU K γ C44 : ℝ} (hC : 0 ≤ C) (hCU : 0 < CU) (hK : 0 < K)
    (hγ : 0 < γ) (hC44 : 0 < C44) (hks : KSMomentForm C n0) (hup : KSUpperUniform CU)
    (h44 : KS44Uniform (5 * K) C44) (hlt : KSLightTailUniform K γ (5 * K)) :
    ∃ K' : ℝ, 0 < K' ∧ RelativeWindow (fun d => K' * (d : ℝ) ^ (-(1 / 8 : ℝ))) :=
  stretch_window_of_KS hC (by norm_num) (by norm_num) (by norm_num) (by norm_num) hCU hK hγ hC44
    hks Hybrid.hybridSmallBallHyp hup h44 hlt

theorem cmMom_nonneg {C8 cV M : ℝ} (hC8 : 0 ≤ C8) (hcV : 0 ≤ cV) (hM : 0 ≤ M) :
    0 ≤ cmMom C8 cV M := by unfold cmMom; positivity

/-- **Two-sided window `K d^(-1/8)`, conditional only on the shared per-row KS input and the
uniform KS Section 3 inputs.** -/
theorem stretch_window_of_rowInput {C8 cV n0 CU K γ C44 : ℝ} (hC8 : 0 < C8) (hcV : 0 ≤ cV)
    (hrow : KSRowInputS C8 cV n0) (hCU : 0 < CU) (hK : 0 < K) (hγ : 0 < γ) (hC44 : 0 < C44)
    (hup : KSUpperUniform CU) (h44 : KS44Uniform (5 * K) C44)
    (hlt : KSLightTailUniform K γ (5 * K)) :
    ∃ K' : ℝ, 0 < K' ∧ RelativeWindow (fun d => K' * (d : ℝ) ^ (-(1 / 8 : ℝ))) := by
  have hA : (0 : ℝ) < 10 ^ 14 := by norm_num
  have hc : (0 : ℝ) < 1 / 16384 := by norm_num
  have hCf : (0 : ℝ) ≤ 2 := by norm_num
  have hq0 : (0 : ℝ) < 1 / 30000000 := by norm_num
  exact stretch_window_kv
    (cmMom_nonneg hC8.le hcV (mainConst_nonneg hA hc hCf)) (by norm_num) hA hc hCf hq0
    (by norm_num) (exConst_pos hγ).le
    (ksMeanVarAt_of_rowInput hC8 hcV hrow hA hc hCf hq0 Hybrid.hybridSmallBallHyp)
    Hybrid.hybridSmallBallHyp hGapNear_holds gaussMeanBoxHyp_holds looHansonWrightUniform_holds
    (exactifierUniform_of_KS hCU hK hγ hC44 hup h44 hlt)

end EllipsoidFitting.TighterWindow.Stretch
