import graph.vertical.gram_column_number
import graph.vertical.angular.matrix_insertion
import graph.vertical.row.number_occupancy

/-!
# Occupied receiver transfer

This module collects the following parts, each in its own section:

- `number_operator_matrix_chain`
- `column_occupancy_commutator`
- `occupied_receiver_transfer`
-/

/-! ## `number_operator_matrix_chain` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP

theorem eval_partial_matrix_pow_twice {σ : Type*} {n : ℕ}
    (i : σ) (G : PolyMat σ n) (z : σ → ℝ) (r : ℕ) :
    evalPolyMatrix z (partialPolyMatrix i (partialPolyMatrix i (G ^ r))) =
      insertionWord (evalPolyMatrix z G) r
          (evalPolyMatrix z (partialPolyMatrix i (partialPolyMatrix i G))) +
        secondInsertionWord (evalPolyMatrix z G) r
          (evalPolyMatrix z (partialPolyMatrix i G)) := by
  induction r with
  | zero => simp only [pow_zero, partialPolyMatrix_one, map_zero,
      insertionWord_zero, LinearMap.zero_apply, secondInsertionWord, add_zero]
  | succ r ih =>
      rw [pow_succ', partialPolyMatrix_mul, map_add, partialPolyMatrix_mul,
        partialPolyMatrix_mul]
      simp only [map_add, map_mul, map_pow, eval_partial_matrix_pow, ih,
        insertionWord_succ, secondInsertionWord, two_smul, mul_add]
      abel

theorem eval_partial_aeval_matrix_twice {σ : Type*} {n : ℕ}
    (i : σ) (G : PolyMat σ n) (z : σ → ℝ) (p : ℝ[X]) :
    evalPolyMatrix z (partialPolyMatrix i (partialPolyMatrix i (aeval G p))) =
      matrixInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (partialPolyMatrix i (partialPolyMatrix i G))) +
        matrixSecondInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (partialPolyMatrix i G)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [map_add, LinearMap.add_apply, matrixSecondInsertion_add, ihp, ihq]
      abel
  | monomial r c =>
      rw [aeval_monomial, matrixInsertion_monomial, matrixSecondInsertion_monomial]
      simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
        LinearMap.smul_apply, eval_partial_matrix_pow_twice, smul_add]

variable {d m n : ℕ}

noncomputable def columnNumberPolyMatrix (c : Fin d) :
    PolyMat (Fin m × Fin d) n →ₗ[ℝ] PolyMat (Fin m × Fin d) n :=
  (columnNumberLinear c).mapMatrix

@[simp] theorem columnNumberPolyMatrix_apply (c : Fin d)
    (G : PolyMat (Fin m × Fin d) n) (i j : Fin n) :
    columnNumberPolyMatrix c G i j = columnNumberOperator c (G i j) := rfl

theorem eval_columnNumberPolyMatrix (c : Fin d)
    (G : PolyMat (Fin m × Fin d) n) (z : Fin m × Fin d → ℝ) :
    evalPolyMatrix z (columnNumberPolyMatrix c G) =
      ∑r : Fin m, (z (r, c) • evalPolyMatrix z (partialPolyMatrix (r, c) G) -
        (d : ℝ)⁻¹ • evalPolyMatrix z (partialPolyMatrix (r, c) (partialPolyMatrix (r, c) G))) := by
  ext i j
  simp only [evalPolyMatrix_apply, columnNumberPolyMatrix_apply, columnNumberOperator,
    map_sum, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.smul_eval,
    Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    partialPolyMatrix_apply]

/-- The full column number operator on a noncommuting polynomial has its
true Gram direction and its kernel Hessian as two separate exact terms. -/
theorem eval_columnNumber_aeval_matrix (c : Fin d)
    (G : PolyMat (Fin m × Fin d) n) (z : Fin m × Fin d → ℝ) (p : ℝ[X]) :
    evalPolyMatrix z (columnNumberPolyMatrix c (aeval G p)) =
      matrixInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (columnNumberPolyMatrix c G)) -
        (d : ℝ)⁻¹ • ∑r : Fin m, matrixSecondInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (partialPolyMatrix (r, c) G)) := by
  rw [eval_columnNumberPolyMatrix, eval_columnNumberPolyMatrix, map_sum]
  simp only [eval_partial_aeval_matrix, eval_partial_aeval_matrix_twice,
    map_sub, map_smul, smul_add, Finset.sum_sub_distrib, Finset.smul_sum,
    Finset.sum_add_distrib]
  abel

theorem columnNumberPolyMatrix_mul (c : Fin d)
    (G H : PolyMat (Fin m × Fin d) n) :
    columnNumberPolyMatrix c (G * H) =
      columnNumberPolyMatrix c G * H + G * columnNumberPolyMatrix c H -
        (2 * (d : ℝ)⁻¹) • ∑r : Fin m,
          partialPolyMatrix (r, c) G * partialPolyMatrix (r, c) H := by
  apply Matrix.ext
  intro i j
  simp only [columnNumberPolyMatrix_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, partialPolyMatrix_apply]
  have hsum := map_sum (columnNumberLinear (m := m) c)
    (fun k : Fin n => G i k * H k j) Finset.univ
  change columnNumberOperator c (∑k : Fin n, G i k * H k j) =
    ∑k : Fin n, columnNumberOperator c (G i k * H k j) at hsum
  rw [hsum]
  simp only [columnNumberOperator_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.smul_sum, Finset.sum_comm]

/-- Exact Gaussian column-number chain rule on the whole actual response.
The source derivative is retained in the cross term. -/
theorem eval_columnNumber_matrix_polynomial_source (c : Fin d)
    (G H : PolyMat (Fin m × Fin d) n) (z : Fin m × Fin d → ℝ) (p : ℝ[X]) :
    evalPolyMatrix z (columnNumberPolyMatrix c (aeval G p * H)) =
      matrixInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (columnNumberPolyMatrix c G)) * evalPolyMatrix z H +
        aeval (evalPolyMatrix z G) p * evalPolyMatrix z (columnNumberPolyMatrix c H) -
        (d : ℝ)⁻¹ • (∑r : Fin m, matrixSecondInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (partialPolyMatrix (r, c) G)) * evalPolyMatrix z H) -
        (2 * (d : ℝ)⁻¹) • ∑r : Fin m,
          matrixInsertion (evalPolyMatrix z G) p (evalPolyMatrix z (partialPolyMatrix (r, c) G)) *
            evalPolyMatrix z (partialPolyMatrix (r, c) H) := by
  rw [columnNumberPolyMatrix_mul]
  simp only [map_sub, map_add, map_mul, map_smul, map_sum,
    eval_columnNumber_aeval_matrix, eval_aeval_matrix, eval_partial_aeval_matrix,
    sub_mul, smul_mul_assoc, Finset.sum_mul]
  abel

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `column_occupancy_commutator` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
variable {d m n : ℕ}

noncomputable def columnOccupancyPolyMatrix (c : Fin d) :
    PolyMat (Fin m × Fin d) n →ₗ[ℝ] PolyMat (Fin m × Fin d) n :=
  (columnOccupancyLinear c).mapMatrix

theorem columnOccupancyPolyMatrix_apply (c : Fin d)
    (H : PolyMat (Fin m × Fin d) n) :
    columnOccupancyPolyMatrix c H = (1 / 2 : ℝ) •
      ((3 : ℝ) • columnNumberPolyMatrix c H -
        columnNumberPolyMatrix c (columnNumberPolyMatrix c H)) := by
  apply Matrix.ext
  intro i j
  rfl

noncomputable def columnResponseCommutator (c : Fin d)
    (G H : PolyMat (Fin m × Fin d) n) (p : ℝ[X]) : PolyMat (Fin m × Fin d) n :=
  columnNumberPolyMatrix c (aeval G p * H) - aeval G p * columnNumberPolyMatrix c H

/-- The quadratic column-occupancy projector has an exact commutator
expressed through the checked number-operator commutator. Both source
derivatives survive, including the second application of the number operator. -/
theorem columnOccupancy_response_commutator (c : Fin d)
    (G H : PolyMat (Fin m × Fin d) n) (p : ℝ[X]) :
    columnOccupancyPolyMatrix c (aeval G p * H) -
        aeval G p * columnOccupancyPolyMatrix c H =
      (1 / 2 : ℝ) • ((3 : ℝ) • columnResponseCommutator c G H p -
        columnNumberPolyMatrix c (columnResponseCommutator c G H p) -
        columnResponseCommutator c G (columnNumberPolyMatrix c H) p) := by
  simp only [columnOccupancyPolyMatrix_apply, columnResponseCommutator,
    map_sub, mul_sub, mul_smul_comm, smul_sub]
  module

theorem eval_columnResponseCommutator (c : Fin d)
    (G H : PolyMat (Fin m × Fin d) n) (z : Fin m × Fin d → ℝ) (p : ℝ[X]) :
    evalPolyMatrix z (columnResponseCommutator c G H p) =
      matrixInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (columnNumberPolyMatrix c G)) * evalPolyMatrix z H -
        (d : ℝ)⁻¹ • (∑r : Fin m, matrixSecondInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (partialPolyMatrix (r, c) G)) * evalPolyMatrix z H) -
        (2 * (d : ℝ)⁻¹) • ∑r : Fin m,
          matrixInsertion (evalPolyMatrix z G) p (evalPolyMatrix z (partialPolyMatrix (r, c) G)) *
            evalPolyMatrix z (partialPolyMatrix (r, c) H) := by
  rw [columnResponseCommutator, map_sub, eval_columnNumber_matrix_polynomial_source,
    map_mul, eval_aeval_matrix]
  abel

noncomputable def coordinateUnionPolyMatrix (a b : Fin d) :
    PolyMat (Fin m × Fin d) n →ₗ[ℝ] PolyMat (Fin m × Fin d) n :=
  columnOccupancyPolyMatrix a + columnOccupancyPolyMatrix b -
    (columnOccupancyPolyMatrix a).comp (columnOccupancyPolyMatrix b)

noncomputable def occupancyResponseCommutator (c : Fin d)
    (G H : PolyMat (Fin m × Fin d) n) (p : ℝ[X]) : PolyMat (Fin m × Fin d) n :=
  columnOccupancyPolyMatrix c (aeval G p * H) - aeval G p * columnOccupancyPolyMatrix c H

/-- The complete union of the two old-coordinate gates commutes through
the actual response once, with its intersection subtracted exactly once. -/
theorem coordinateUnion_response_commutator (a b : Fin d)
    (G H : PolyMat (Fin m × Fin d) n) (p : ℝ[X]) :
    coordinateUnionPolyMatrix a b (aeval G p * H) -
        aeval G p * coordinateUnionPolyMatrix a b H =
      occupancyResponseCommutator a G H p + occupancyResponseCommutator b G H p -
        columnOccupancyPolyMatrix a (occupancyResponseCommutator b G H p) -
        occupancyResponseCommutator a G (columnOccupancyPolyMatrix b H) p := by
  simp only [coordinateUnionPolyMatrix, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, occupancyResponseCommutator, map_sub, mul_add, mul_sub]
  abel

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `occupied_receiver_transfer` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy

variable {d m : ℕ}

/-- Exact Gaussian Dirichlet identity on one literal sample row. -/
 theorem expectation_mul_rowNumber (r : Fin m) (P Q : SamplePoly d m) :
    expectation d m (P*rowNumberOperator r Q)=
      (d : ℝ)⁻¹*∑a : Fin d,
        expectation d m (MvPolynomial.pderiv (r,a) P*MvPolynomial.pderiv (r,a) Q) := by
  unfold rowNumberOperator
  rw [Finset.mul_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have h:=expectation_X_mul (r,a) (P*MvPolynomial.pderiv (r,a) Q)
  rw [MvPolynomial.pderiv_mul,map_add] at h
  have he : P*(MvPolynomial.X (r,a)*MvPolynomial.pderiv (r,a) Q-
      (d : ℝ)⁻¹ • MvPolynomial.pderiv (r,a) (MvPolynomial.pderiv (r,a) Q))=
      MvPolynomial.X (r,a)*(P*MvPolynomial.pderiv (r,a) Q)-
        (d : ℝ)⁻¹ • (P*MvPolynomial.pderiv (r,a) (MvPolynomial.pderiv (r,a) Q)) := by
    simp only [mul_sub,mul_smul_comm]
    ring
  rw [he,map_sub,map_smul]
  simp only [smul_eq_mul]
  linarith only [h]

 theorem expectation_rowNumber_mul (r : Fin m) (P Q : SamplePoly d m) :
    expectation d m (rowNumberOperator r P*Q)=expectation d m (P*rowNumberOperator r Q) := by
  calc
    _=expectation d m (Q*rowNumberOperator r P):=congrArg (expectation d m) (mul_comm _ _)
    _=(d : ℝ)⁻¹*∑a : Fin d,
        expectation d m (MvPolynomial.pderiv (r,a) Q*MvPolynomial.pderiv (r,a) P):=
      expectation_mul_rowNumber r Q P
    _=(d : ℝ)⁻¹*∑a : Fin d,
        expectation d m (MvPolynomial.pderiv (r,a) P*MvPolynomial.pderiv (r,a) Q):=by
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_comm]
    _=_:=(expectation_mul_rowNumber r P Q).symm

 theorem rowNumberOperator_X_self (r : Fin m) (a : Fin d) :
    rowNumberOperator r (MvPolynomial.X (r,a) : SamplePoly d m)=MvPolynomial.X (r,a) := by
  have h:=rowNumberOperator_sampleHermite (d:=d) r r a 1
  simpa only [sampleHermite_one,aeval_X,ite_eq_left (Eq.refl r),ite_true,Nat.cast_one,one_smul] using h

 theorem row_derivative_coordinate_product (r : Fin m) (a b : Fin d) (Q : SamplePoly d m) :
    (∑c : Fin d,
      MvPolynomial.pderiv (r,c) (MvPolynomial.X (r,a)*MvPolynomial.X (r,b))*
        MvPolynomial.pderiv (r,c) Q)=
      MvPolynomial.X (r,a)*MvPolynomial.pderiv (r,b) Q+
        MvPolynomial.X (r,b)*MvPolynomial.pderiv (r,a) Q := by
  simp only [MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,Pi.single_apply,
    Prod.mk.injEq,true_and,add_mul,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
    Finset.sum_add_distrib]
  simp
  ring

 theorem rowNumberOperator_coordinate_product (r : Fin m) (a b : Fin d) :
    rowNumberOperator r (MvPolynomial.X (r,a)*MvPolynomial.X (r,b) : SamplePoly d m)=
      2 • (MvPolynomial.X (r,a)*MvPolynomial.X (r,b))-
        (2*(d : ℝ)⁻¹) • (if a=b then 1 else 0) := by
  rw [rowNumberOperator_mul,rowNumberOperator_X_self,rowNumberOperator_X_self]
  have hcross : (∑c : Fin d,
      MvPolynomial.pderiv (r,c) (MvPolynomial.X (r,a) : SamplePoly d m)*
        MvPolynomial.pderiv (r,c) (MvPolynomial.X (r,b)))=if a=b then 1 else 0 := by
    simp only [MvPolynomial.pderiv_X,Pi.single_apply,Prod.mk.injEq,true_and]
    by_cases hab : a=b
    · subst b
      simp
    · simp [hab]
  rw [hcross,two_smul]

/-- The original two root ports are differentiated explicitly. The diagonal
contraction is retained here, so the statement holds without graph assumptions. -/
 theorem rowNumberOperator_coordinate_product_mul (r : Fin m) (a b : Fin d)
    (Q : SamplePoly d m) :
    rowNumberOperator r (MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*Q)=
      MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*rowNumberOperator r Q+
      2 • (MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*Q)-
      (2*(d : ℝ)⁻¹) • ((if a=b then 1 else 0)*Q)-
      (2*(d : ℝ)⁻¹) • (MvPolynomial.X (r,a)*MvPolynomial.pderiv (r,b) Q+
        MvPolynomial.X (r,b)*MvPolynomial.pderiv (r,a) Q) := by
  rw [rowNumberOperator_mul,rowNumberOperator_coordinate_product,row_derivative_coordinate_product]
  simp only [sub_mul,MvPolynomial.smul_eq_C_mul,nsmul_eq_mul]
  ring

/-- Literal occupied-source weight, transferred to the receiver/test.
There is no source-gradient oracle and no newly assumed collision remainder. -/
 theorem occupied_source_receiver_transfer (τ : FramedShape) (hτ : τ.DegreeFourRows)
    (r : Fin m) (Q : SamplePoly d m) :
    4*expectation d m (sourceOccupiedPolynomial τ r*Q)=
      ∑a : Fin d,∑b : Fin d,
        expectation d m (τ.toShape.matrixPolynomial d m a b*
          rowNumberOperator r (MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*Q)) := by
  have h:=congrArg (fun P : SamplePoly d m=>expectation d m (P*Q))
    (sourceOccupied_eq_rowNumber (d:=d) τ hτ r)
  rw [smul_mul_assoc,map_smul] at h
  change 4*expectation d m (sourceOccupiedPolynomial τ r*Q)=_ at h
  rw [h]
  simp only [sourceConstraintRow,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,map_sum,
    rowNumberPolyMatrix_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  calc
    _=expectation d m (rowNumberOperator r (τ.toShape.matrixPolynomial d m a b)*
        (MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*Q)):=by
      congr 1
      ring
    _=_:=expectation_rowNumber_mul r _ _

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
