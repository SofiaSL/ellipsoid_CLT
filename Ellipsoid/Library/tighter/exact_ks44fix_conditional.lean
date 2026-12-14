import Mathlib
import Ellipsoid.Library.tighter.stretch_discharge
import Ellipsoid.Library.tighter.exact_sparse_log2
import Ellipsoid.Library.tighter.exact_upper44_uniform_conditional
import Ellipsoid.Library.tighter.ks_prop_2_16_inputs
import Ellipsoid.Library.tighter.small_ball_hybrid_conc
import Ellipsoid.Library.tighter.small_ball_hybrid_laws

/-! # Uniform sparse Gram and column bounds -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.Stretch

open EllipsoidFitting EllipsoidFitting.TighterWindow

/-- Corrected KS Proposition 3.1 (44) (A04's `KS44GoodLog2`), uniform in `m ≤ 3d²/10`. -/
def KS44UniformLog2 (C0 C : ℝ) : Prop :=
  ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
    Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ KS44GoodLog2 C C0 v}) atTop (𝓝 0)

end EllipsoidFitting.TighterWindow.Stretch

namespace EllipsoidFitting.TighterWindow

/-- The uniform corrected KS (44): exactly the conclusion type of A04's
`ks44UniformLog2_of_alptj`. -/
def KS44UniformLog2Hyp : Prop :=
  ∀ C0 : ℝ, 0 < C0 → ∃ C : ℝ, 0 < C ∧ Stretch.KS44UniformLog2 C0 C

end EllipsoidFitting.TighterWindow
