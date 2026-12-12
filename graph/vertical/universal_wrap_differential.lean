import graph.vertical.occupied_receiver_transfer
import graph.vertical.gram_column_number
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Universal wrap differential

This module collects the following parts, each in its own section:

- `constraint_column_bridge`
- `universal_wrap_differential`
-/

/-! ## `constraint_column_bridge` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy
variable {d m : ℕ}

 theorem columnNumberOperator_sum {I : Type*} (c : Fin d) (s : Finset I)
    (P : I→ SamplePoly d m) :
    columnNumberOperator c (∑i∈s,P i)=∑i∈s,columnNumberOperator c (P i) :=
  map_sum (columnNumberLinear c) P s

 theorem column_derivative_coordinate_product (c a b : Fin d) (r : Fin m)
    (Q : SamplePoly d m) :
    (∑s : Fin m,MvPolynomial.pderiv (s,c)
      (MvPolynomial.X (r,a)*MvPolynomial.X (r,b))*MvPolynomial.pderiv (s,c) Q)=
      (if a=c then MvPolynomial.X (r,b)*MvPolynomial.pderiv (r,c) Q else 0)+
        (if b=c then MvPolynomial.X (r,a)*MvPolynomial.pderiv (r,c) Q else 0) := by
  simp only [MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,Pi.single_apply,
    Prod.mk.injEq,ite_and,add_mul,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

 theorem columnNumberOperator_coordinate_product (c a b : Fin d) (r : Fin m) :
    columnNumberOperator c (MvPolynomial.X (r,a)*MvPolynomial.X (r,b) : SamplePoly d m)=
      (if a=c then MvPolynomial.X (r,a)*MvPolynomial.X (r,b) else 0)+
      (if b=c then MvPolynomial.X (r,a)*MvPolynomial.X (r,b) else 0)-
      (2*(d : ℝ)⁻¹) • (if a=c ∧ b=c then 1 else 0) := by
  rw [columnNumberOperator_mul,columnNumberOperator_X,columnNumberOperator_X]
  have hc : (∑s : Fin m,
      MvPolynomial.pderiv (s,c) (MvPolynomial.X (r,a) : SamplePoly d m)*
        MvPolynomial.pderiv (s,c) (MvPolynomial.X (r,b)))=
      if a=c ∧ b=c then 1 else 0 := by
    simp only [MvPolynomial.pderiv_X,Pi.single_apply,Prod.mk.injEq,ite_and,
      ite_mul,mul_ite,one_mul,zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    by_cases hac : a=c <;> by_cases hbc : b=c <;> simp [hac,hbc]
  rw [hc]
  by_cases hac : a=c <;> by_cases hbc : b=c <;> simp [hac,hbc]

/-- Exact column-number product rule through BOTH quadratic boundary
factors. Coincident boundary and differentiated-source terms stay literal. -/
 theorem columnNumberOperator_coordinate_product_mul (c a b : Fin d) (r : Fin m)
    (Q : SamplePoly d m) :
    columnNumberOperator c (MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*Q)=
      MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*columnNumberOperator c Q+
      (if a=c then MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*Q else 0)+
      (if b=c then MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*Q else 0)-
      (2*(d : ℝ)⁻¹) • ((if a=c ∧ b=c then 1 else 0)*Q)-
      (2*(d : ℝ)⁻¹) •
        ((if a=c then MvPolynomial.X (r,b)*MvPolynomial.pderiv (r,c) Q else 0)+
         (if b=c then MvPolynomial.X (r,a)*MvPolynomial.pderiv (r,c) Q else 0)) := by
  rw [columnNumberOperator_mul,columnNumberOperator_coordinate_product,column_derivative_coordinate_product]
  simp only [sub_mul,add_mul,MvPolynomial.smul_eq_C_mul]
  by_cases hac : a=c <;> by_cases hbc : b=c <;> simp only [hac,hbc,ite_true,ite_false] <;> ring

noncomputable def sourceConstraintColumnBoundary (r : Fin m) (c : Fin d)
    (K : PolyMat (Fin m×Fin d) d) : SamplePoly d m :=
  (∑b : Fin d,MvPolynomial.X (r,c)*K c b*MvPolynomial.X (r,b))+
    ∑a : Fin d,MvPolynomial.X (r,a)*K a c*MvPolynomial.X (r,c)

noncomputable def sourceConstraintColumnDerivative (r : Fin m) (c : Fin d)
    (K : PolyMat (Fin m×Fin d) d) : SamplePoly d m :=
  (∑b : Fin d,MvPolynomial.X (r,b)*MvPolynomial.pderiv (r,c) (K c b))+
    ∑a : Fin d,MvPolynomial.X (r,a)*MvPolynomial.pderiv (r,c) (K a c)

/-- The actual d-by-d source constraint and m-dimensional response are
connected by the full column-number commutator. The diagonal contraction
is retained, and both orientations of the source derivative are explicit. -/
 theorem columnNumber_sourceConstraintRow (c : Fin d) (r : Fin m)
    (K : PolyMat (Fin m×Fin d) d) :
    columnNumberOperator c (sourceConstraintRow r K)=
      sourceConstraintRow r (columnNumberPolyMatrix c K)+sourceConstraintColumnBoundary r c K-
        (2*(d : ℝ)⁻¹) • K c c-
        (2*(d : ℝ)⁻¹) • sourceConstraintColumnDerivative r c K := by
  have ht (a b : Fin d) :
      columnNumberOperator c (MvPolynomial.X (r,a)*K a b*MvPolynomial.X (r,b))=
        MvPolynomial.X (r,a)*columnNumberOperator c (K a b)*MvPolynomial.X (r,b)+
        (if a=c then MvPolynomial.X (r,c)*K c b*MvPolynomial.X (r,b) else 0)+
        (if b=c then MvPolynomial.X (r,a)*K a c*MvPolynomial.X (r,c) else 0)-
        (2*(d : ℝ)⁻¹) • (if a=c ∧ b=c then K c c else 0)-
        (2*(d : ℝ)⁻¹) •
          ((if a=c then MvPolynomial.X (r,b)*MvPolynomial.pderiv (r,c) (K c b) else 0)+
           (if b=c then MvPolynomial.X (r,a)*MvPolynomial.pderiv (r,c) (K a c) else 0)) := by
    rw [show MvPolynomial.X (r,a)*K a b*MvPolynomial.X (r,b)=
      MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*K a b by ring,
      columnNumberOperator_coordinate_product_mul]
    by_cases hac : a=c <;> by_cases hbc : b=c <;>
      simp_all only [and_self,and_true,and_false,ite_true,ite_false,
        one_mul,zero_mul,smul_zero,add_zero,zero_add,MvPolynomial.smul_eq_C_mul] <;> ring
  simp only [sourceConstraintRow,LinearMap.coe_mk,AddHom.coe_mk,columnNumberOperator_sum,ht,
    columnNumberPolyMatrix_apply,sourceConstraintColumnBoundary,sourceConstraintColumnDerivative,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.smul_sum]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const_zero]
  abel

noncomputable def sourceConstraintColumnCommutator (r : Fin m) (c : Fin d) :
    PolyMat (Fin m×Fin d) d→ₗ[ℝ]SamplePoly d m :=
  (columnNumberLinear c).comp (sourceConstraintRow r)-
    (sourceConstraintRow r).comp (columnNumberPolyMatrix c)

 theorem sourceConstraintColumnCommutator_apply (r : Fin m) (c : Fin d)
    (K : PolyMat (Fin m×Fin d) d) :
    sourceConstraintColumnCommutator r c K=sourceConstraintColumnBoundary r c K-
      (2*(d : ℝ)⁻¹) • K c c-(2*(d : ℝ)⁻¹) • sourceConstraintColumnDerivative r c K := by
  change columnNumberOperator c (sourceConstraintRow r K)-sourceConstraintRow r (columnNumberPolyMatrix c K)=_
  rw [columnNumber_sourceConstraintRow]
  abel

/-- The quadratic occupancy commutator follows without deleting the
second number-operator action or any differentiated-source term. -/
 theorem columnOccupancy_sourceConstraintRow_commutator (c : Fin d) (r : Fin m)
    (K : PolyMat (Fin m×Fin d) d) :
    columnOccupancyLinear c (sourceConstraintRow r K)-
        sourceConstraintRow r (columnOccupancyPolyMatrix c K)=
      (1/2 : ℝ) • ((3 : ℝ) • sourceConstraintColumnCommutator r c K-
        columnNumberOperator c (sourceConstraintColumnCommutator r c K)-
        sourceConstraintColumnCommutator r c (columnNumberPolyMatrix c K)) := by
  let A : SamplePoly d m→ₗ[ℝ]SamplePoly d m:=columnNumberLinear c
  let B : PolyMat (Fin m×Fin d) d→ₗ[ℝ]PolyMat (Fin m×Fin d) d:=columnNumberPolyMatrix c
  let S:=sourceConstraintRow (d:=d) r
  rw [columnOccupancyPolyMatrix_apply]
  change (1/2 : ℝ) • ((3 : ℝ) • A (S K)-A (A (S K)))-
      S ((1/2 : ℝ) • ((3 : ℝ) • B K-B (B K)))=
    (1/2 : ℝ) • ((3 : ℝ) • (A (S K)-S (B K))-
      A (A (S K)-S (B K))-(A (S (B K))-S (B (B K))))
  simp only [map_sub,map_smul]
  module

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `universal_wrap_differential` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy CompressedLiftGram WrapProductBridge WrapTelescope

variable {d m : ℕ}

noncomputable def rowOccupancyLinear (r : Fin m) : SamplePoly d m →ₗ[ℝ] SamplePoly d m :=
  (1/4 : ℝ) • rowNumberLinear r

 theorem rowOccupancy_sourceLabel (τ : FramedShape) (hτ : τ.DegreeFourRows)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) (r : Fin m) :
    rowOccupancyLinear r (sourceLabelPolynomial τ s c)=
      if r∈Set.range s then sourceLabelPolynomial τ s c else 0 := by
  change (1/4 : ℝ) • rowNumberOperator r (sourceLabelPolynomial τ s c)=_
  rw [rowNumberOperator_sourceLabel_degreeFour r τ hτ]
  by_cases hr : r∈Set.range s <;> simp [hr,smul_smul]

noncomputable def coordinateUnionLinear (i j : Fin d) : SamplePoly d m →ₗ[ℝ] SamplePoly d m :=
  columnOccupancyLinear i+columnOccupancyLinear j-
    (columnOccupancyLinear i).comp (columnOccupancyLinear j)

 theorem coordinateUnion_sourceLabel (τ : FramedShape) (hτ : τ.RegularColumns)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) :
    coordinateUnionLinear i j (sourceLabelPolynomial τ s c)=
      if i∈Set.range c ∨ j∈Set.range c then sourceLabelPolynomial τ s c else 0 := by
  simp only [coordinateUnionLinear,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    columnOccupancy_sourceLabel τ hτ]
  by_cases hi : i∈Set.range c <;> by_cases hj : j∈Set.range c <;>
    simp [hi,hj,columnOccupancy_sourceLabel τ hτ]

noncomputable def fullCollisionGateLinear (r : Fin m) (i j : Fin d) :
    SamplePoly d m →ₗ[ℝ] SamplePoly d m :=
  rowOccupancyLinear r+coordinateUnionLinear i j-
    (rowOccupancyLinear r).comp (coordinateUnionLinear i j)

/-- The WHOLE literal forbidden-label union is represented, including
simultaneous old-row and old-circle repetitions exactly once. -/
 theorem fullCollisionGate_sourceLabel (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) (r : Fin m) (i j : Fin d) :
    fullCollisionGateLinear r i j (sourceLabelPolynomial τ s c)=
      if r∈Set.range s ∨ i∈Set.range c ∨ j∈Set.range c then sourceLabelPolynomial τ s c else 0 := by
  simp only [fullCollisionGateLinear,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    rowOccupancy_sourceLabel τ hrow,coordinateUnion_sourceLabel τ hcol]
  by_cases hr : r∈Set.range s <;> by_cases hi : i∈Set.range c <;> by_cases hj : j∈Set.range c <;>
    simp [hr,hi,hj,rowOccupancy_sourceLabel τ hrow]

noncomputable def gatedRootRow (r : Fin m) (i j : Fin d) :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K:=∑a : Fin d,∑b : Fin d,
    MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*
      fullCollisionGateLinear r i j (K a b)
  map_add' K L:=by
    simp only [Matrix.add_apply,map_add,mul_add,Finset.sum_add_distrib]
  map_smul' c K:=by
    simp only [Matrix.smul_apply,map_smul,mul_smul_comm,Finset.smul_sum,RingHom.id_apply]

 theorem gatedRootRow_single (r : Fin m) (i j a b : Fin d) (P : SamplePoly d m) :
    gatedRootRow r i j (Matrix.single a b P)=
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*
        fullCollisionGateLinear r i j P := by
  simp only [gatedRootRow,LinearMap.coe_mk,AddHom.coe_mk,Matrix.single_apply,
    apply_ite,map_zero,mul_zero,ite_and]
  simp

noncomputable def fullCollisionOperator :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] PolyMat (Fin m × Fin d) d where
  toFun K:=fun i j=>if i=j then 0 else ∑r : Fin m,gatedRootRow r i j K
  map_add' K L:=by
    apply Matrix.ext
    intro i j
    change (if i=j then 0 else ∑r : Fin m,gatedRootRow r i j (K+L))=
      (if i=j then 0 else ∑r : Fin m,gatedRootRow r i j K)+
        (if i=j then 0 else ∑r : Fin m,gatedRootRow r i j L)
    by_cases hij : i=j <;> simp [hij,map_add,Finset.sum_add_distrib]
  map_smul' c K:=by
    apply Matrix.ext
    intro i j
    change (if i=j then 0 else ∑r : Fin m,gatedRootRow r i j (c • K))=
      c • (if i=j then 0 else ∑r : Fin m,gatedRootRow r i j K)
    by_cases hij : i=j <;> simp [hij,map_smul,Finset.smul_sum]

 theorem gatedRootRow_source (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (r : Fin m) (i j : Fin d) :
    gatedRootRow r i j (τ.toShape.matrixPolynomial d m)=
      ∑s : Fin τ.squares ↪ Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,
        if r∈Set.range s ∨ i∈Set.range c ∨ j∈Set.range c then
          MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*MvPolynomial.X (r,c 0)*MvPolynomial.X (r,c 1)*
            sourceLabelPolynomial τ s c else 0 := by
  rw [source_matrixPolynomial_eq_label_singles,map_sum]
  simp only [map_sum,gatedRootRow_single,fullCollisionGate_sourceLabel τ hrow hcol,mul_ite,mul_zero]

/-- Actual graph collision equals the universal differential operator on
its ORIGINAL source matrix; no collision count or response assumption occurs. -/
 theorem fullCollisionOperator_eval_source (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (fullCollisionOperator (τ.toShape.matrixPolynomial d m))=
      wrapCollision τ v := by
  apply Matrix.ext
  intro i j
  change MvPolynomial.eval (fun rc=>v rc.1 rc.2)
    (if i=j then 0 else ∑r : Fin m,gatedRootRow r i j (τ.toShape.matrixPolynomial d m))=_
  by_cases hij : i=j
  · subst j
    simp only [ite_true,map_zero,wrapCollision]
  · rw [ite_eq_right hij,wrapCollision_apply_of_ne τ v i j hij]
    simp only [map_sum,gatedRootRow_source τ hrow hcol]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    split_ifs
    · simp only [map_mul,MvPolynomial.eval_X,sourceLabelPolynomial_eval,interaction]
      have hl : τ.toShape.left=(0 : Fin (τ.interior+2)):=rfl
      have hr : τ.toShape.right=(1 : Fin (τ.interior+2)):=by
        apply Fin.ext
        change 1=1%(τ.interior+2)
        rw [Nat.mod_eq_of_lt (by omega : 1<τ.interior+2)]
      rw [hl,hr]
    · exact map_zero _

noncomputable def plainRootRow (r : Fin m) (i j : Fin d) :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K:=MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*sourceConstraintRow r K
  map_add' K L:=by rw [map_add,mul_add]
  map_smul' c K:=by rw [map_smul,mul_smul_comm];rfl

noncomputable def offdiagConstraintPoly :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] PolyMat (Fin m × Fin d) d where
  toFun K:=fun i j=>if i=j then 0 else ∑r : Fin m,plainRootRow r i j K
  map_add' K L:=by
    apply Matrix.ext
    intro i j
    change (if i=j then 0 else ∑r : Fin m,plainRootRow r i j (K+L))=
      (if i=j then 0 else ∑r : Fin m,plainRootRow r i j K)+
        (if i=j then 0 else ∑r : Fin m,plainRootRow r i j L)
    by_cases hij : i=j <;> simp [hij,map_add,Finset.sum_add_distrib]
  map_smul' c K:=by
    apply Matrix.ext
    intro i j
    change (if i=j then 0 else ∑r : Fin m,plainRootRow r i j (c • K))=
      c • (if i=j then 0 else ∑r : Fin m,plainRootRow r i j K)
    by_cases hij : i=j <;> simp [hij,map_smul,Finset.smul_sum]

 theorem offdiagConstraintPoly_eval (K : PolyMat (Fin m × Fin d) d)
    (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (offdiagConstraintPoly K)=
      offdiagLiftConstraint v (evalPolyMatrix (fun rc=>v rc.1 rc.2) K) := by
  rw [offdiagLiftConstraint_eq_comp,LinearMap.comp_apply]
  apply Matrix.ext
  intro i j
  change MvPolynomial.eval (fun rc=>v rc.1 rc.2)
    (if i=j then 0 else ∑r : Fin m,plainRootRow r i j K)=
      if i=j then 0 else (liftMap v (constraintMap v (evalPolyMatrix (fun rc=>v rc.1 rc.2) K))) i j
  by_cases hij : i=j
  · simp only [ite_eq_left hij,map_zero]
  · simp only [ite_eq_right hij,map_sum,plainRootRow,LinearMap.coe_mk,AddHom.coe_mk,map_mul,
      MvPolynomial.eval_X,sourceConstraintRow_eval,liftMap_apply,Matrix.sum_apply,Matrix.smul_apply,
      vecMulVec_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring

noncomputable def differentialWrap :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] PolyMat (Fin m × Fin d) d :=
  offdiagConstraintPoly-fullCollisionOperator

 theorem differentialWrap_eval_source (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (differentialWrap (τ.toShape.matrixPolynomial d m))=
      τ.wrap.toShape.matrix v := by
  rw [differentialWrap,LinearMap.sub_apply,map_sub,offdiagConstraintPoly_eval,
    fullCollisionOperator_eval_source τ hrow hcol]
  have he : evalPolyMatrix (fun rc=>v rc.1 rc.2) (τ.toShape.matrixPolynomial d m)=τ.toShape.matrix v := by
    apply Matrix.ext
    intro i j
    exact BipartiteShape.matrixPolynomial_eval τ.toShape v i j
  rw [he,wrap_matrix_eq_offdiag_lift_constraint_sub]
  rfl

/-- A universal linear Gaussian differential realization of ACTUAL wrap.
Consequently every proper stem is an iterate of this SAME operator. -/
 theorem source_matrixPolynomial_wrap_eq_differential (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) :
    τ.wrap.toShape.matrixPolynomial d m=differentialWrap (τ.toShape.matrixPolynomial d m) := by
  apply Matrix.ext
  intro i j
  apply MvPolynomial.funext
  intro x
  let v : Fin m → Fin d → ℝ:=fun r a=>x (r,a)
  have h:=congrArg (fun K : Mat d=>K i j) (differentialWrap_eval_source τ hrow hcol v)
  change MvPolynomial.eval x (differentialWrap (τ.toShape.matrixPolynomial d m) i j)=
    τ.wrap.toShape.matrix v i j at h
  rw [h]
  exact BipartiteShape.matrixPolynomial_eval τ.wrap.toShape v i j

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
