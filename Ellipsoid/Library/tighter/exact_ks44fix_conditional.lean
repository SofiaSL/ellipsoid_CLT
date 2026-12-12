import Mathlib
import Ellipsoid.Library.tighter.exact_covering_final
import Ellipsoid.Library.tighter.exact_lighttail_uniform
import Ellipsoid.Library.tighter.exact_sparse_log2
import Ellipsoid.Library.tighter.exact_upper44_uniform_conditional
import Ellipsoid.Library.tighter.ks_prop_2_16_inputs
import Ellipsoid.Library.tighter.small_ball_hybrid_conc
import Ellipsoid.Library.tighter.small_ball_hybrid_laws

/-! # Corrected window theorems on KS (44) with `‖X_I‖_op ≤ C √d log d` (worker A15) -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

end EllipsoidFitting.TighterWindow

namespace EllipsoidFitting.TighterWindow.Stretch

open EllipsoidFitting EllipsoidFitting.TighterWindow

/-- Corrected KS Proposition 3.1 (44) (A04's `KS44GoodLog2`), uniform in `m ≤ 3d²/10`. -/
def KS44UniformLog2 (C0 C : ℝ) : Prop :=
  ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
    Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ KS44GoodLog2 C C0 v}) atTop (𝓝 0)

end EllipsoidFitting.TighterWindow.Stretch

namespace EllipsoidFitting.TighterWindow

end EllipsoidFitting.TighterWindow

namespace EllipsoidFitting.TighterWindow

/-- The uniform corrected KS (44): exactly the conclusion type of A04's
`ks44UniformLog2_of_alptj`. -/
def KS44UniformLog2Hyp : Prop :=
  ∀ C0 : ℝ, 0 < C0 → ∃ C : ℝ, 0 < C ∧ Stretch.KS44UniformLog2 C0 C

/-- A11's `ksLightTailUniform_of_alptj_cov` with `ALPTJ33` replaced by `KSFrobUpperHyp` and the
covering discharged. -/
theorem ksLightTailUniform_of_frob (hF : KSFrobUpperHyp) :
    ∃ Cu K γ : ℝ, 0 < Cu ∧ 0 < K ∧ 0 < γ ∧ Stretch.KSUpperUniform Cu ∧
      ∀ C0 : ℝ, 0 < C0 → Stretch.KSLightTailUniform K γ C0 := by
  obtain ⟨Cu, hCu, hup⟩ := ksUpperUniform_of_frob hF
  obtain ⟨K, γ, τ, hK, hγ, hτ, hfp⟩ := ksFixedPairUniform_of_hyps hF nucCoveringHyp_holds hCu
  exact ⟨Cu, K, γ, hCu, hK, hγ, hup, fun C0 hC0 =>
    ksLightTailUniform_of_fixedPair hCu hγ hτ hup hfp hC0⟩

end EllipsoidFitting.TighterWindow
