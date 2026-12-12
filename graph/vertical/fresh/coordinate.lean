import graph.vertical.full.collision_gate_commutator
import graph.fresh_boundary_pair_contractions
import graph.vertical.occupied_receiver_transfer

/-!
# Coordinate

This module collects the following parts, each in its own section:

- `coordinate_operator_bridge`
- `coordinate_ward`
-/

/-! ## `coordinate_operator_bridge` -/

section

open Matrix Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 800000
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy ProperRecursion OriginalEstimatesProof
  WrapProductBridge SeedFirstWrapContractions FreshBoundaryPairContractions
variable {d m : ℕ}

/-- The actual fresh-row coordinate collision gate. Both endpoint hits
are unioned first and their simultaneous occupied-row hit is subtracted. -/
noncomputable def freshCoordinateGateLinear (r : Fin m) (i j : Fin d) :
    SamplePoly d m →ₗ[ℝ] SamplePoly d m :=
  coordinateUnionLinear i j-(rowOccupancyLinear r).comp (coordinateUnionLinear i j)

noncomputable def freshCoordinateGatePolyMatrix (r : Fin m) (i j : Fin d) :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] PolyMat (Fin m×Fin d) d :=
  (freshCoordinateGateLinear r i j).mapMatrix

theorem freshCoordinateGatePolyMatrix_eq (r : Fin m) (i j : Fin d)
    (K : PolyMat (Fin m×Fin d) d) :
    freshCoordinateGatePolyMatrix r i j K=coordinateUnionPolyMatrix i j K-
      rowOccupancyPolyMatrix r (coordinateUnionPolyMatrix i j K) := by
  apply Matrix.ext
  intro a b
  rfl

theorem freshCoordinateGate_sourceLabel (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (S : Fin τ.squares ↪ Fin m)
    (C : Fin (τ.interior+2) ↪ Fin d) (r : Fin m) (i j : Fin d) :
    freshCoordinateGateLinear r i j (sourceLabelPolynomial τ S C)=
      if r∉Set.range S ∧ (i∈Set.range C ∨ j∈Set.range C) then
        sourceLabelPolynomial τ S C else 0 := by
  simp only [freshCoordinateGateLinear,LinearMap.sub_apply,LinearMap.comp_apply,
    coordinateUnion_sourceLabel τ hcol]
  by_cases hc : i∈Set.range C ∨ j∈Set.range C
  · simp only [hc,ite_true,and_true]
    rw [rowOccupancy_sourceLabel τ hrow]
    by_cases hr : r∈Set.range S <;> simp [hr]
  · simp only [hc,ite_false,map_zero,sub_zero,and_false]

noncomputable def freshCoordinateRootRow (r : Fin m) (i j : Fin d) :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K := ∑a : Fin d,∑b : Fin d,
    MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*
      freshCoordinateGateLinear r i j (K a b)
  map_add' K L := by
    simp only [Matrix.add_apply,map_add,mul_add,Finset.sum_add_distrib]
  map_smul' c K := by
    simp only [Matrix.smul_apply,map_smul,mul_smul_comm,Finset.smul_sum,RingHom.id_apply]

/-- The fresh-only branch is the literal plain root applied to the full
coordinate union followed by the unoccupied-row projection. -/
theorem freshCoordinateRootRow_eq_plainRootRow (r : Fin m) (i j : Fin d)
    (K : PolyMat (Fin m×Fin d) d) :
    freshCoordinateRootRow r i j K=
      plainRootRow r i j (coordinateUnionPolyMatrix i j K-
        rowOccupancyPolyMatrix r (coordinateUnionPolyMatrix i j K)) := by
  rw [←freshCoordinateGatePolyMatrix_eq]
  simp only [freshCoordinateRootRow,plainRootRow,sourceConstraintRow,
    LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change _=MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
    (MvPolynomial.X (r,a)*freshCoordinateGateLinear r i j (K a b)*MvPolynomial.X (r,b))
  ring

theorem gatedRootRow_eq_occupied_add_fresh (r : Fin m) (i j : Fin d)
    (K : PolyMat (Fin m×Fin d) d) :
    gatedRootRow r i j K=plainRootRow r i j (rowOccupancyPolyMatrix r K)+
      freshCoordinateRootRow r i j K := by
  simp only [gatedRootRow,plainRootRow,sourceConstraintRow,freshCoordinateRootRow,
    LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change _=MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
    (MvPolynomial.X (r,a)*rowOccupancyLinear r (K a b)*MvPolynomial.X (r,b)) + _
  simp only [fullCollisionGateLinear,freshCoordinateGateLinear,
    LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply]
  ring

theorem freshCoordinateRootRow_single (r : Fin m) (i j a b : Fin d) (P : SamplePoly d m) :
    freshCoordinateRootRow r i j (Matrix.single a b P)=
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*
        freshCoordinateGateLinear r i j P := by
  simp only [freshCoordinateRootRow,LinearMap.coe_mk,AddHom.coe_mk,Matrix.single_apply,
    apply_ite,map_zero,mul_zero,ite_and]
  simp

theorem freshCoordinateRootRow_source (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (r : Fin m) (i j : Fin d) :
    freshCoordinateRootRow r i j (τ.toShape.matrixPolynomial d m)=
      ∑S : Fin τ.squares ↪ Fin m,∑C : Fin (τ.interior+2) ↪ Fin d,
        if r∉Set.range S ∧ (i∈Set.range C ∨ j∈Set.range C) then
          MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*MvPolynomial.X (r,C 0)*MvPolynomial.X (r,C 1)*
            sourceLabelPolynomial τ S C else 0 := by
  rw [source_matrixPolynomial_eq_label_singles,map_sum]
  simp only [map_sum,freshCoordinateRootRow_single,
    freshCoordinateGate_sourceLabel τ hrow hcol,mul_ite,mul_zero]

noncomputable def freshCoordinateCollisionPolynomial :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] PolyMat (Fin m×Fin d) d where
  toFun K := fun i j=>if i=j then 0 else ∑r : Fin m,freshCoordinateRootRow r i j K
  map_add' K L := by
    apply Matrix.ext
    intro i j
    change (if i=j then 0 else ∑r : Fin m,freshCoordinateRootRow r i j (K+L))=
      (if i=j then 0 else ∑r : Fin m,freshCoordinateRootRow r i j K)+
      (if i=j then 0 else ∑r : Fin m,freshCoordinateRootRow r i j L)
    by_cases hij : i=j <;> simp [hij,map_add,Finset.sum_add_distrib]
  map_smul' c K := by
    apply Matrix.ext
    intro i j
    change (if i=j then 0 else ∑r : Fin m,freshCoordinateRootRow r i j (c • K))=
      c • (if i=j then 0 else ∑r : Fin m,freshCoordinateRootRow r i j K)
    by_cases hij : i=j <;> simp [hij,map_smul,Finset.smul_sum]

@[simp] theorem freshCoordinateCollisionPolynomial_apply
    (K : PolyMat (Fin m×Fin d) d) (i j : Fin d) :
    freshCoordinateCollisionPolynomial K i j=
      if i=j then 0 else ∑r : Fin m,freshCoordinateRootRow r i j K := rfl

noncomputable def occupiedRootCollisionPolynomial
    (K : PolyMat (Fin m×Fin d) d) : PolyMat (Fin m×Fin d) d :=
  fun i j=>if i=j then 0 else ∑r : Fin m,plainRootRow r i j (rowOccupancyPolyMatrix r K)

/-- The fresh-only polynomial is obtained from the actual full union by
subtracting its occupied-row part, without deleting simultaneous hits. -/
theorem fullCollisionOperator_eq_occupied_add_fresh
    (K : PolyMat (Fin m×Fin d) d) :
    fullCollisionOperator K=occupiedRootCollisionPolynomial K+freshCoordinateCollisionPolynomial K := by
  apply Matrix.ext
  intro i j
  change (if i=j then 0 else ∑r : Fin m,gatedRootRow r i j K)=
    (if i=j then 0 else ∑r : Fin m,plainRootRow r i j (rowOccupancyPolyMatrix r K))+
      (if i=j then 0 else ∑r : Fin m,freshCoordinateRootRow r i j K)
  by_cases hij : i=j <;>
    simp only [hij,ite_true,ite_false,gatedRootRow_eq_occupied_add_fresh,
      Finset.sum_add_distrib,zero_add]

/-- Evaluation gives the existing injective-label fresh-coordinate matrix,
with both endpoint hits and the old-row exclusion unchanged. -/
theorem freshCoordinateCollisionPolynomial_eval_source
    (τ : FramedShape) (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (freshCoordinateCollisionPolynomial (τ.toShape.matrixPolynomial d m))=
      freshSampleCoordinateCollision τ v := by
  apply Matrix.ext
  intro i j
  by_cases hij : i=j
  · simp only [evalPolyMatrix_apply,freshCoordinateCollisionPolynomial_apply,
      freshSampleCoordinateCollision,hij,ite_true,map_zero]
  · simp only [evalPolyMatrix_apply,freshCoordinateCollisionPolynomial_apply,
      freshSampleCoordinateCollision,ite_eq_right hij,map_sum,
      freshCoordinateRootRow_source τ hrow hcol]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro C _
    split_ifs
    · simp only [map_mul,MvPolynomial.eval_X,sourceLabelPolynomial_eval,interaction]
      have hl : τ.toShape.left=(0 : Fin (τ.interior+2)) := rfl
      have hr : τ.toShape.right=(1 : Fin (τ.interior+2)) := by
        apply Fin.ext
        change 1=1%(τ.interior+2)
        rw [Nat.mod_eq_of_lt (by omega : 1<τ.interior+2)]
      rw [hl,hr]
    · exact map_zero _

/-- The two literal fresh-coordinate branches are identified, not replaced
by a residual chosen after the fact. -/
theorem freshCoordinateCollisionPolynomial_eval_pair_add_other
    (τ : FramedShape) (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (freshCoordinateCollisionPolynomial (τ.toShape.matrixPolynomial d m))=
      boundaryPairCollision τ v+otherFreshCoordinateCollision τ v := by
  rw [freshCoordinateCollisionPolynomial_eval_source τ hrow hcol,
    freshCoordinateCollision_eq_pair_add_other]

/-- The occupied polynomial is exactly the repeated-sample branch of the
same original injective source. -/
theorem occupiedRootCollisionPolynomial_eval_source
    (τ : FramedShape) (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (occupiedRootCollisionPolynomial (τ.toShape.matrixPolynomial d m))=
      repeatedSampleCollision τ v := by
  have hh := congrArg (evalPolyMatrix (fun rc=>v rc.1 rc.2))
    (fullCollisionOperator_eq_occupied_add_fresh (τ.toShape.matrixPolynomial d m))
  rw [map_add,fullCollisionOperator_eval_source τ hrow hcol v,
    freshCoordinateCollisionPolynomial_eval_source τ hrow hcol v,
    wrapCollision_eq_repeated_add_fresh] at hh
  exact add_right_cancel hh.symm

/-- All original signs and coefficient aggregation are retained. -/
theorem freshCoordinateCollisionPolynomial_eval_framedPolynomial
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (freshCoordinateCollisionPolynomial (framedPolynomial d m H))=
      ∑τ∈H.support,H τ • freshSampleCoordinateCollision τ v := by
  simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [freshCoordinateCollisionPolynomial_eval_source τ (hrow τ hτ) (hcol τ hτ) v]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `coordinate_ward` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy ProperRecursion OriginalEstimatesProof SeedFirstWrapContractions
variable {d m : ℕ}

/-- The literal coordinate union, with composition reversed for its
Gaussian adjoint. No commutation of the coordinate operators is assumed. -/
noncomputable def coordinateUnionAdjointLinear (i j : Fin d) :
    SamplePoly d m →ₗ[ℝ] SamplePoly d m :=
  columnOccupancyLinear i+columnOccupancyLinear j-
    (columnOccupancyLinear j).comp (columnOccupancyLinear i)

/-- The complete fresh-source gate adjoint: first retain the full test
minus its occupied-row part, then apply the reversed coordinate union. -/
noncomputable def freshCoordinateGateAdjoint (r : Fin m) (i j : Fin d) :
    SamplePoly d m →ₗ[ℝ] SamplePoly d m :=
  (coordinateUnionAdjointLinear i j).comp (LinearMap.id-rowOccupancyLinear r)

theorem freshCoordinateGateAdjoint_apply (r : Fin m) (i j : Fin d) (Q : SamplePoly d m) :
    freshCoordinateGateAdjoint r i j Q=
      columnOccupancyLinear i (Q-rowOccupancyLinear r Q)+
      columnOccupancyLinear j (Q-rowOccupancyLinear r Q)-
      columnOccupancyLinear j (columnOccupancyLinear i (Q-rowOccupancyLinear r Q)) := rfl

/-- Gaussian Dirichlet identity on the actual full physical column. -/
theorem expectation_mul_columnNumber (a : Fin d) (P Q : SamplePoly d m) :
    expectation d m (P*columnNumberOperator a Q)=
      (d : ℝ)⁻¹*∑r : Fin m,
        expectation d m (MvPolynomial.pderiv (r,a) P*MvPolynomial.pderiv (r,a) Q) := by
  unfold columnNumberOperator
  rw [Finset.mul_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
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

theorem expectation_columnNumber_mul (a : Fin d) (P Q : SamplePoly d m) :
    expectation d m (columnNumberOperator a P*Q)=
      expectation d m (P*columnNumberOperator a Q) := by
  calc
    _=expectation d m (Q*columnNumberOperator a P) := congrArg (expectation d m) (mul_comm _ _)
    _=(d : ℝ)⁻¹*∑r : Fin m,
        expectation d m (MvPolynomial.pderiv (r,a) Q*MvPolynomial.pderiv (r,a) P) :=
      expectation_mul_columnNumber a Q P
    _=(d : ℝ)⁻¹*∑r : Fin m,
        expectation d m (MvPolynomial.pderiv (r,a) P*MvPolynomial.pderiv (r,a) Q) := by
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      rw [mul_comm]
    _=_ := (expectation_mul_columnNumber a P Q).symm

theorem expectation_columnOccupancy_mul (a : Fin d) (P Q : SamplePoly d m) :
    expectation d m (columnOccupancyLinear a P*Q)=
      expectation d m (P*columnOccupancyLinear a Q) := by
  have hN:=expectation_columnNumber_mul a P Q
  have hNN : expectation d m (columnNumberOperator a (columnNumberOperator a P)*Q)=
      expectation d m (P*columnNumberOperator a (columnNumberOperator a Q)) :=
    (expectation_columnNumber_mul a (columnNumberOperator a P) Q).trans
      (expectation_columnNumber_mul a P (columnNumberOperator a Q))
  change expectation d m (((1/2 : ℝ) • ((3 : ℝ) • columnNumberOperator a P-
    columnNumberOperator a (columnNumberOperator a P)))*Q)=
      expectation d m (P*((1/2 : ℝ) • ((3 : ℝ) • columnNumberOperator a Q-
        columnNumberOperator a (columnNumberOperator a Q))))
  simp only [smul_mul_assoc,mul_smul_comm,map_smul,sub_mul,mul_sub,map_sub,smul_eq_mul,hN,hNN]

theorem expectation_rowOccupancy_mul (r : Fin m) (P Q : SamplePoly d m) :
    expectation d m (rowOccupancyLinear r P*Q)=expectation d m (P*rowOccupancyLinear r Q) := by
  change expectation d m (((1/4 : ℝ) • rowNumberOperator r P)*Q)=
    expectation d m (P*((1/4 : ℝ) • rowNumberOperator r Q))
  simp only [smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,expectation_rowNumber_mul]

theorem expectation_coordinateUnion_mul (i j : Fin d) (P Q : SamplePoly d m) :
    expectation d m (coordinateUnionLinear i j P*Q)=
      expectation d m (P*coordinateUnionAdjointLinear i j Q) := by
  simp only [coordinateUnionLinear,coordinateUnionAdjointLinear,LinearMap.sub_apply,
    LinearMap.add_apply,LinearMap.comp_apply,add_mul,sub_mul,mul_add,mul_sub,map_add,map_sub]
  rw [expectation_columnOccupancy_mul i P Q,expectation_columnOccupancy_mul j P Q,
    expectation_columnOccupancy_mul i (columnOccupancyLinear j P) Q,
    expectation_columnOccupancy_mul j P (columnOccupancyLinear i Q)]

/-- The whole fresh gate transfers to the full test, with the simultaneous
coordinate hit and the row-coordinate overlap both retained. -/
theorem expectation_freshCoordinateGate_mul (r : Fin m) (i j : Fin d) (P Q : SamplePoly d m) :
    expectation d m (freshCoordinateGateLinear r i j P*Q)=
      expectation d m (P*freshCoordinateGateAdjoint r i j Q) := by
  simp only [freshCoordinateGateLinear,freshCoordinateGateAdjoint,LinearMap.sub_apply,
    LinearMap.comp_apply,LinearMap.id_apply,sub_mul,map_sub,mul_sub]
  rw [expectation_rowOccupancy_mul,expectation_coordinateUnion_mul,expectation_coordinateUnion_mul]

/-- Literal entrywise Ward identity for the actual fresh-coordinate
collision operator. The four root coordinates remain inside the adjoint
acting on Q, which may contain the entire response and all moment copies. -/
theorem expectation_freshCoordinateCollisionPolynomial_mul
    (K : PolyMat (Fin m×Fin d) d) (i j : Fin d) (hij : i≠j) (Q : SamplePoly d m) :
    expectation d m (freshCoordinateCollisionPolynomial K i j*Q)=
      ∑r : Fin m,∑a : Fin d,∑b : Fin d,
        expectation d m (K a b*freshCoordinateGateAdjoint r i j
          (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*Q)) := by
  simp only [freshCoordinateCollisionPolynomial_apply,ite_eq_right hij,
    freshCoordinateRootRow,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have he : (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*
      freshCoordinateGateLinear r i j (K a b))*Q=
      freshCoordinateGateLinear r i j (K a b)*
        (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*Q) := by ring
  rw [he,expectation_freshCoordinateGate_mul]

/-- The original injective-label fresh collision, with no independence
hypothesis on the full polynomial test. -/
theorem integral_freshSampleCoordinateCollision_mul_test
    (τ : FramedShape) (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns)
    (i j : Fin d) (hij : i≠j) (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ,freshSampleCoordinateCollision τ v i j*
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      ∑r : Fin m,∑a : Fin d,∑b : Fin d,
        expectation d m (τ.toShape.matrixPolynomial d m a b*freshCoordinateGateAdjoint r i j
          (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*Q)) := by
  have he (v : Fin m → Fin d → ℝ) :
      MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (freshCoordinateCollisionPolynomial (τ.toShape.matrixPolynomial d m) i j)=
          freshSampleCoordinateCollision τ v i j := by
    exact congrArg (fun M : Mat d=>M i j) (freshCoordinateCollisionPolynomial_eval_source τ hrow hcol v)
  calc
    _=expectation d m (freshCoordinateCollisionPolynomial (τ.toShape.matrixPolynomial d m) i j*Q) := by
      simp only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_mul,he]
    _=_ := expectation_freshCoordinateCollisionPolynomial_mul _ i j hij Q

/-- All original signed coefficients remain inside the source polynomial;
no triangle inequality or separate-source estimate is used. -/
theorem integral_signedFreshSampleCoordinateCollision_mul_test
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns)
    (i j : Fin d) (hij : i≠j) (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ,(∑τ∈H.support,H τ • freshSampleCoordinateCollision τ v) i j*
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      ∑r : Fin m,∑a : Fin d,∑b : Fin d,
        expectation d m (framedPolynomial d m H a b*freshCoordinateGateAdjoint r i j
          (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*Q)) := by
  have he (v : Fin m → Fin d → ℝ) :
      MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (freshCoordinateCollisionPolynomial (framedPolynomial d m H) i j)=
          (∑τ∈H.support,H τ • freshSampleCoordinateCollision τ v) i j := by
    exact congrArg (fun M : Mat d=>M i j)
      (freshCoordinateCollisionPolynomial_eval_framedPolynomial H hrow hcol v)
  calc
    _=expectation d m (freshCoordinateCollisionPolynomial (framedPolynomial d m H) i j*Q) := by
      simp only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_mul,he]
    _=_ := expectation_freshCoordinateCollisionPolynomial_mul _ i j hij Q

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
