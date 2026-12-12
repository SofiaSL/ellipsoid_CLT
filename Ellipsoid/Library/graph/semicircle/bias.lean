import Mathlib
import Ellipsoid.Library.random_matrix.trace_method
import Ellipsoid.Library.graph.semicircle.recurrence

/-! # Bias -/

section

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open ProperRecursion

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

section

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open ProperRecursion

/-- The reference moment of the actual variance-one semicircle density. -/
noncomputable def unitSemicircleMoment (k : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ k * semicircleDensity x

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
