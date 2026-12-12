import Mathlib
import Ellipsoid.Library.graph.vertical.gaussian.linear_hilbert_moment
import Ellipsoid.Library.proof.radial.matrix_stein_moment_bound
import Ellipsoid.Library.tighter.comparison_variance
import Ellipsoid.Library.tighter.exact_sparse
import Ellipsoid.Library.tighter.gaussian_opnorm
import Ellipsoid.Library.tighter.gordon_escape_bridge
import Ellipsoid.Library.tighter.lower_duality
import Ellipsoid.Library.tighter.lower_hw

/-! # Discharging the `d^(-1/8)` Gaussian, leave-one-out and exactifier hypotheses (worker A08) -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.Stretch

open EllipsoidFitting EllipsoidFitting.TighterWindow

variable {d n : ℕ}

/-- KS Proposition 3.1 (45) (A03's `UpperGood`), with one constant for all `m ≤ 3d²/10`. -/
def KSUpperUniform (C : ℝ) : Prop :=
  ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
    Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ UpperGood C v}) atTop (𝓝 0)

/-- KS Proposition 3.4 (A03's `LightTailGood`), uniform in `m`. -/
def KSLightTailUniform (K γ C0 : ℝ) : Prop :=
  ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
    Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ LightTailGood K γ C0 v}) atTop (𝓝 0)

/-- The exactifier constant `C_T(C, K, γ, C₄₄)`. -/
noncomputable def exConst (C K γ C44 : ℝ) : ℝ :=
  max ((1 + C / γ) / (1 / (C44 ^ 2 + 2 * C44 ^ 3 * Real.sqrt (5 * K) + 2 * (5 * K))))
    (max (1 / γ) (2 / (1 / (C44 ^ 2 + 2 * C44 ^ 3 * Real.sqrt (5 * K) + 2 * (5 * K)))))

theorem exConst_pos {C K γ C44 : ℝ} (hγ : 0 < γ) : 0 < exConst C K γ C44 :=
  lt_of_lt_of_le (div_pos one_pos hγ) ((le_max_left _ _).trans (le_max_right _ _))

end EllipsoidFitting.TighterWindow.Stretch
