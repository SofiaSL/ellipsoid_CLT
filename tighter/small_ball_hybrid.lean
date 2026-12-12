import tighter.small_ball_hybrid_conditional
import tighter.small_ball_hybrid_sym

/-!
# Hybrid small ball, unconditional (worker A10)

`hybridSmallBall`: A08's `HybridSmallBallHyp` holds with `A = 10^14`, `c = 1/16384`, `Cf = 2`,
`q0 = 1/30000000`, `dR = 10000`. It combines the assembly `hybridSmallBallHyp_of_expSup` with
the expected-supremum bound `Sym.integral_iSup_devFam_le`.
-/

namespace EllipsoidFitting.TighterWindow.Hybrid

theorem expSupBound : ExpSupBound := by
  intro d n N hd hn p i R b τ hτ hR hRt hb
  exact Sym.integral_iSup_devFam_le hd hn p i R b hτ hR hRt hb

theorem hybridSmallBallHyp :
    Stretch.HybridSmallBallHyp (10 ^ 14) (1 / 16384) 2 (1 / 30000000) 10000 :=
  hybridSmallBallHyp_of_expSup expSupBound

/-- **Lemma B (hybrid small ball), unconditional**, in the form requested by A08. -/
theorem hybridSmallBall : ∃ (A c Cf q0 : ℝ) (dR : ℕ), 0 < A ∧ 0 < c ∧ 0 ≤ Cf ∧ 0 < q0 ∧
    Stretch.HybridSmallBallHyp A c Cf q0 dR :=
  ⟨10 ^ 14, 1 / 16384, 2, 1 / 30000000, 10000, by norm_num, by norm_num, by norm_num, by norm_num,
    hybridSmallBallHyp⟩

end EllipsoidFitting.TighterWindow.Hybrid
