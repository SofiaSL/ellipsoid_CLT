import Mathlib
import Ellipsoid.Library.graph.product_gaussian_polynomial_ibp

/-! # Recurrence -/

section

open Filter Topology

namespace EllipsoidFitting.Graph.OriginalEstimatesProof


end EllipsoidFitting.Graph.OriginalEstimatesProof

end

section

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open ProperRecursion

theorem matrix_aeval_isSymm {d : ℕ} {Y : Mat d} (hY : Y.IsSymm) (p : ℝ[X]) :
    (aeval Y p).IsSymm := by
  change (aeval Y p)ᵀ = _
  rw [Polynomial.aeval_eq_sum_range, Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.transpose_smul, (hY.pow l).eq]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

section

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open ProperRecursion

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
