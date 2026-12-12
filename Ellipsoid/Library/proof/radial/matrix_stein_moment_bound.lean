import Mathlib
import Ellipsoid.Library.graph.gaussian.centered_quadratic_moment
import Ellipsoid.Library.graph.semicircle.coarse_moment_transfer
import Ellipsoid.Library.graph.vertical.original_source_ibp
import Ellipsoid.Library.model.monotone

/-! # Matrix stein moment bound -/

section

open Matrix MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

variable {d m : ℕ}

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

section

open Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
variable {d m : ℕ}

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
variable {d : ℕ}

@[fun_prop] theorem continuous_matrix_trace {E : Type*} [TopologicalSpace E]
    {F : E → Mat d} (hF : Continuous F) : Continuous (fun x => (F x).trace) := by
  let L : Mat d →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap
  exact L.continuous.comp hF

end EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

end

section

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RadialMatrixMoment
open CompressedLiftGram RemainingScaffold
variable {d : ℕ}

end EllipsoidFitting.Graph.RadialMatrixMoment

end

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
variable {d m : ℕ}

end EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

end

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
variable {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

end EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

end

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
variable {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

end EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

end
