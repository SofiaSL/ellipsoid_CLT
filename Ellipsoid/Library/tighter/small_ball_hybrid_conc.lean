import Mathlib
import Ellipsoid.Library.graph.vertical.gaussian.linear_hilbert_moment
import Ellipsoid.Library.proof.radial.matrix_stein_moment_bound
import Ellipsoid.Library.tighter.comparison_anchor
import Ellipsoid.Library.tighter.features_regularity
import Ellipsoid.Library.tighter.gaussian_design
import Ellipsoid.Library.tighter.gordon_escape_tis
import Ellipsoid.Library.tighter.lower_exactifier
import Ellipsoid.Library.tighter.lower_hw
import Ellipsoid.Library.tighter.small_ball_opnorm

/-! # Hybrid small ball: Gaussian concentration for functions Lipschitz on a good set (worker A10) -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.Hybrid.Conc

open EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Concentration

lemma dist_toLp_eq {N : ℕ} (x y : Fin N → ℝ) :
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin N)) (WithLp.toLp 2 y) =
      Real.sqrt (∑ c, (x c - y c) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Real.dist_eq, sq_abs]

end EllipsoidFitting.TighterWindow.Hybrid.Conc
