import graph.vertical.occupied_receiver_transfer
import graph.vertical.row.number
import graph.vertical.universal_wrap_differential

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
variable {d m n : ℕ}

noncomputable def rowOccupancyPolyMatrix (r : Fin m) :
    PolyMat (Fin m × Fin d) n →ₗ[ℝ] PolyMat (Fin m × Fin d) n :=
  (rowOccupancyLinear r).mapMatrix

theorem rowOccupancyPolyMatrix_apply (r : Fin m)
    (H : PolyMat (Fin m × Fin d) n) :
    rowOccupancyPolyMatrix r H = (1 / 4 : ℝ) • rowNumberPolyMatrix r H := by
  apply Matrix.ext
  intro i j
  rfl

noncomputable def rowResponseCommutator (r : Fin m)
    (G H : PolyMat (Fin m × Fin d) n) (p : ℝ[X]) : PolyMat (Fin m × Fin d) n :=
  rowOccupancyPolyMatrix r (aeval G p * H) - aeval G p * rowOccupancyPolyMatrix r H

theorem eval_rowResponseCommutator (r : Fin m)
    (G H : PolyMat (Fin m × Fin d) n) (z : Fin m × Fin d → ℝ) (p : ℝ[X]) :
    evalPolyMatrix z (rowResponseCommutator r G H p) =
      (1 / 4 : ℝ) • (matrixInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (rowNumberPolyMatrix r G)) * evalPolyMatrix z H -
        (d : ℝ)⁻¹ • (∑a : Fin d, matrixSecondInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (partialPolyMatrix (r, a) G)) * evalPolyMatrix z H) -
        (2 * (d : ℝ)⁻¹) • ∑a : Fin d,
          matrixInsertion (evalPolyMatrix z G) p (evalPolyMatrix z (partialPolyMatrix (r, a) G)) *
            evalPolyMatrix z (partialPolyMatrix (r, a) H)) := by
  rw [rowResponseCommutator, rowOccupancyPolyMatrix_apply, rowOccupancyPolyMatrix_apply]
  simp only [map_sub, map_smul, map_mul, eval_rowNumber_matrix_polynomial_source,
    eval_aeval_matrix, mul_smul_comm]
  module

noncomputable def fullCollisionGatePolyMatrix (r : Fin m) (a b : Fin d) :
    PolyMat (Fin m × Fin d) n →ₗ[ℝ] PolyMat (Fin m × Fin d) n :=
  (fullCollisionGateLinear r a b).mapMatrix

theorem fullCollisionGatePolyMatrix_apply (r : Fin m) (a b : Fin d)
    (H : PolyMat (Fin m × Fin d) n) :
    fullCollisionGatePolyMatrix r a b H = rowOccupancyPolyMatrix r H +
      coordinateUnionPolyMatrix a b H -
        rowOccupancyPolyMatrix r (coordinateUnionPolyMatrix a b H) := by
  apply Matrix.ext
  intro i j
  rfl

noncomputable def coordinateResponseCommutator (a b : Fin d)
    (G H : PolyMat (Fin m × Fin d) n) (p : ℝ[X]) : PolyMat (Fin m × Fin d) n :=
  coordinateUnionPolyMatrix a b (aeval G p * H) -
    aeval G p * coordinateUnionPolyMatrix a b H

/-- The complete row/coordinate collision union is commuted through the
whole polynomial response. The simultaneous-hit correction is present in
both remaining terms and no collision branch is discarded. -/
theorem fullCollisionGate_response_commutator (r : Fin m) (a b : Fin d)
    (G H : PolyMat (Fin m × Fin d) n) (p : ℝ[X]) :
    fullCollisionGatePolyMatrix r a b (aeval G p * H) -
        aeval G p * fullCollisionGatePolyMatrix r a b H =
      rowResponseCommutator r G H p + coordinateResponseCommutator a b G H p -
        rowOccupancyPolyMatrix r (coordinateResponseCommutator a b G H p) -
        rowResponseCommutator r G (coordinateUnionPolyMatrix a b H) p := by
  simp only [fullCollisionGatePolyMatrix_apply, rowResponseCommutator,
    coordinateResponseCommutator, map_sub, mul_add, mul_sub]
  abel

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP
