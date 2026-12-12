import proof.vertical.long_single_normal
import proof.vertical.long_double_source_transport
import proof.vertical.long_single_occupied_branch_moments
import graph.vertical.universal_wrap_differential
import proof.vertical.long_single_defect_response

/-!
# Long single defect moment

This module collects the following parts, each in its own section:

- `long_single_centered_join`
- `long_single_boundary_number`
- `long_single_defect_moment`
-/

/-! ## `long_single_centered_join` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  GaussianMehler GaussianCreationMoment DoubleHit SingleHitMoments
  WrapProductBridge SeedFirstWrapContractions FreshBoundaryCovariance
  HorizontalMPEvolution MPForcedRecurrence VerticalLongFiniteCoefficients
  VerticalLongNormalOccupied WrapTelescope CompressedLiftGram
variable {d m : ℕ}

theorem freshSingleBCollision_eq_transpose_singleA (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    freshSingleBCollision τ v = (freshSingleACollision τ v)ᵀ := by
  apply Matrix.ext
  intro i j
  by_cases hij : i=j
  · subst j
    simp only [freshSingleACollision,freshSingleBCollision,Matrix.transpose_apply,ite_true]
  · simp only [freshSingleACollision,freshSingleBCollision,Matrix.transpose_apply,
      ite_eq_right hij,ite_eq_right (Ne.symm hij)]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    split_ifs
    · simp only [interaction]
      ring
    · rfl

theorem boundaryPairLeadingMatrix_transpose (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    (boundaryPairLeadingMatrix τ v)ᵀ = boundaryPairLeadingMatrix τ v := by
  simp only [boundaryPairLeadingMatrix,Matrix.transpose_smul,Matrix.transpose_add,
    Matrix.transpose_transpose,add_comm]

/-- The two single-hit branches, with both literal finite zero-creation
counterterms removed before the source primitive is decomposed. -/
noncomputable def jointCreatedOperator :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] PolyMat (Fin m×Fin d) d where
  toFun K := fun i j => oneCreatedFull i j K + oneCreatedFull j i K
  map_add' K L := by
    apply Matrix.ext
    intro i j
    change oneCreatedFull i j (K+L)+oneCreatedFull j i (K+L)=
      (oneCreatedFull i j K+oneCreatedFull j i K)+(oneCreatedFull i j L+oneCreatedFull j i L)
    simp only [map_add]
    abel
  map_smul' a K := by
    apply Matrix.ext
    intro i j
    change oneCreatedFull i j (a • K)+oneCreatedFull j i (a • K)=
      a • (oneCreatedFull i j K+oneCreatedFull j i K)
    simp only [map_smul,smul_add]

theorem jointCreatedOperator_source_eval (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (jointCreatedOperator (τ.toShape.matrixPolynomial d m)) =
      freshSingleACollision τ v+freshSingleBCollision τ v-
        (boundaryPairLeadingMatrix τ v+boundaryPairLeadingMatrix τ v) := by
  apply Matrix.ext
  intro i j
  change MvPolynomial.eval (fun rc=>v rc.1 rc.2)
    (oneCreatedFull i j (τ.toShape.matrixPolynomial d m)+
      oneCreatedFull j i (τ.toShape.matrixPolynomial d m))=_
  rw [map_add,←singleCreatedPolynomial_eq_full,←singleCreatedPolynomial_eq_full,
    singleCreatedPolynomial_source_eval τ hrow hcol v i j,
    singleCreatedPolynomial_source_eval τ hrow hcol v j i,
    freshSingleBCollision_eq_transpose_singleA]
  have hj := congrArg (fun M : Mat d=>M i j) (boundaryPairLeadingMatrix_transpose τ v)
  simp only [Matrix.transpose_apply] at hj
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.transpose_apply,hj]
  ring

/-- General exact transport from the original signed polynomial primitive
to the corresponding native source response. -/
theorem polynomial_operator_eval_actualPrimitive
    (F : PolyMat (Fin m×Fin d) d →ₗ[ℝ] PolyMat (Fin m×Fin d) d)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (n : ℕ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (F (actualFreshSourcePrimitivePolynomial H n)) =
      forcingPrimitive
        (boundaryInitialOf H (fun τ=>evalPolyMatrix (fun rc=>v rc.1 rc.2) (F (τ.toShape.matrixPolynomial d m))))
        (boundaryForcingOf H (fun τ=>evalPolyMatrix (fun rc=>v rc.1 rc.2) (F (τ.toShape.matrixPolynomial d m)))) n := by
  induction n with
  | zero =>
    simp only [actualFreshSourcePrimitivePolynomial,forcingPrimitive_zero,boundaryInitialOf,
      framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,map_neg,map_sum,map_smul]
  | succ n ih =>
    change evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (F (actualFreshSourceForcingPolynomial H n-actualFreshSourcePrimitivePolynomial H n))=_
    rw [map_sub,map_sub,ih,forcingPrimitive_succ]
    congr 1
    simp only [actualFreshSourceForcingPolynomial,map_neg,map_sum,map_smul,map_add]
    cases n with
    | zero => rfl
    | succ n => simp only [boundaryForcingOf,VerticalLongNormalOccupied.root_stem_succ]

noncomputable def jointCreatedRawResponse (P : ℕ → PolyMat (Fin m×Fin d) d)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  evalPolyMatrix (fun rc=>v rc.1 rc.2)
    (∑j∈Finset.range (T+1),(-1 : ℝ)^j •
      aeval offdiagConstraintPoly (rawMPPrimitivePolynomial γ (T-j)) (jointCreatedOperator (P j)))

theorem jointCreatedRawResponse_eq_native (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (hcol : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    jointCreatedRawResponse (actualFreshSourcePrimitivePolynomial H) v γ T =
      nativeFreshResponse H v γ T (fun τ=>freshSingleACollision τ v+freshSingleBCollision τ v-
        (boundaryPairLeadingMatrix τ v+boundaryPairLeadingMatrix τ v)) := by
  simp only [jointCreatedRawResponse,map_sum,map_smul,eval_offdiagConstraintPoly_aeval,
    polynomial_operator_eval_actualPrimitive,nativeFreshResponse,rawPrimitiveConvolution]
  apply Finset.sum_congr rfl
  intro j hj
  clear hj
  congr 2
  induction j with
  | zero =>
    simp only [forcingPrimitive_zero,boundaryInitialOf]
    congr 1
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [jointCreatedOperator_source_eval τ (hrow τ hτ) (hcol τ hτ)]
  | succ j ih =>
    rw [forcingPrimitive_succ,forcingPrimitive_succ,ih]
    congr 1
    cases j with
    | zero =>
      simp only [boundaryForcingOf]
      congr 1
      apply Finset.sum_congr rfl
      intro τ hτ
      rw [jointCreatedOperator_source_eval τ (hrow τ hτ) (hcol τ hτ),
        jointCreatedOperator_source_eval τ.wrap
          (FramedShape.wrap_degreeFourRows (hrow τ hτ))
          (FramedShape.wrap_regularColumns (hcol τ hτ))]
    | succ j =>
      simp only [boundaryForcingOf]
      congr 1
      apply Finset.sum_congr rfl
      intro τ hτ
      rw [jointCreatedOperator_source_eval _
          (FramedShape.stem_degreeFourRows j (FramedShape.wrap_degreeFourRows (hrow τ hτ)))
          (FramedShape.stem_regularColumns j (FramedShape.wrap_regularColumns (hcol τ hτ))),
        jointCreatedOperator_source_eval _
          (FramedShape.wrap_degreeFourRows (FramedShape.stem_degreeFourRows j (FramedShape.wrap_degreeFourRows (hrow τ hτ))))
          (FramedShape.wrap_regularColumns (FramedShape.stem_regularColumns j (FramedShape.wrap_regularColumns (hcol τ hτ))))]

theorem jointCreatedRawResponse_eq_single_sub_two_leading (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (hcol : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    jointCreatedRawResponse (actualFreshSourcePrimitivePolynomial H) v γ T =
      singleARaw H v γ T+singleBRaw H v γ T-
        (2 : ℝ) • boundaryPairLeadingRawResponse H v γ T := by
  rw [jointCreatedRawResponse_eq_native H hrow hcol, nativeFreshResponse_add_sub]
  have hh:=nativeFreshResponse_add_sub H v γ T
    (fun τ=>boundaryPairLeadingMatrix τ v) (fun τ=>boundaryPairLeadingMatrix τ v)
    (fun _=>0)
  simp only [sub_zero,nativeFreshResponse_zero_field] at hh
  rw [hh]
  change singleARaw H v γ T+singleBRaw H v γ T-
      (boundaryPairLeadingRawResponse H v γ T+boundaryPairLeadingRawResponse H v γ T)=_
  module

noncomputable def principalCreatedResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  jointCreatedRawResponse (fun j=>-stemSourcePolynomial H j) v γ T

noncomputable def centeredFiniteDefectResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  jointCreatedRawResponse (signedRootReturnDefectPrefix H) v γ T

/-- The finite boundary counterterms cancel inside the same actual
primitive, before separating its principal stem and finite root defect. -/
theorem single_sub_two_leading_eq_principal_created_add_defect
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    singleARaw H v γ T+singleBRaw H v γ T-
        (2 : ℝ) • boundaryPairLeadingRawResponse H v γ T =
      principalCreatedResponse H v γ T+centeredFiniteDefectResponse H v γ T := by
  rw [←jointCreatedRawResponse_eq_single_sub_two_leading H hrow hcol]
  simp only [jointCreatedRawResponse,principalCreatedResponse,centeredFiniteDefectResponse,
    actualFreshSourcePrimitivePolynomial_eq_stem_and_finite_defect,
    map_add,smul_add,Finset.sum_add_distrib]

/-- An exact expression for the remaining comparison with its zero-
creation terms eliminated and its finite defect still on the signed source.
This identity makes no probabilistic claim and does not identify insertion. -/
theorem singleInsertionJoin_eq_principal_created_join_add_centered_defect
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    singleInsertionJoin H v γ L =
      (aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ (L+1))
        (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)+
        principalCreatedResponse H v γ (L+2)-
        MPInsertion.actualFeatureInsertionLift v γ L (evaluateFramed v H))+
      centeredFiniteDefectResponse H v γ (L+2) := by
  have hh:=single_sub_two_leading_eq_principal_created_add_defect H hrow hcol v γ (L+2)
  unfold singleInsertionJoin
  rw [show aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ (L+1))
      (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)+
      singleARaw H v γ (L+2)+singleBRaw H v γ (L+2)-
      (2 : ℝ) • boundaryPairLeadingRawResponse H v γ (L+2)=
      aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ (L+1))
      (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)+
      (singleARaw H v γ (L+2)+singleBRaw H v γ (L+2)-
      (2 : ℝ) • boundaryPairLeadingRawResponse H v γ (L+2)) by abel,hh]
  abel

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_boundary_number` -/

section

open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
variable {d m : ℕ}

noncomputable def boundaryNumberOperator :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] PolyMat (Fin m×Fin d) d where
  toFun K := fun i j=>columnNumberOperator i (K i j)+columnNumberOperator j (K i j)
  map_add' K L := by
    apply Matrix.ext
    intro i j
    change columnNumberLinear i (K i j+L i j)+columnNumberLinear j (K i j+L i j)=
      (columnNumberLinear i (K i j)+columnNumberLinear j (K i j))+
        (columnNumberLinear i (L i j)+columnNumberLinear j (L i j))
    simp only [map_add]
    abel
  map_smul' a K := by
    apply Matrix.ext
    intro i j
    change columnNumberLinear i (a • K i j)+columnNumberLinear j (a • K i j)=
      a • (columnNumberLinear i (K i j)+columnNumberLinear j (K i j))
    simp only [map_smul,smul_add]

theorem source_matrix_columnNumber_boundary (τ : FramedShape) (hcol : τ.RegularColumns)
    (i j : Fin d) :
    columnNumberOperator i (τ.toShape.matrixPolynomial d m i j)=τ.toShape.matrixPolynomial d m i j ∧
    columnNumberOperator j (τ.toShape.matrixPolynomial d m i j)=τ.toShape.matrixPolynomial d m i j := by
  have hpoly : τ.toShape.matrixPolynomial d m i j=
      ∑s : Fin τ.squares ↪ Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,
        if c 0=i ∧ c 1=j then sourceLabelPolynomial τ s c else 0 := by
    have hh:=congrArg (fun K : PolyMat (Fin m×Fin d) d=>K i j)
      (source_matrixPolynomial_eq_label_singles (d:=d) (m:=m) τ)
    simpa only [Matrix.sum_apply,Matrix.single_apply] using hh
  constructor
  · rw [hpoly]
    simp only [columnNumberOperator_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : c 0=i ∧ c 1=j
    · rw [ite_eq_left hc,←hc.1,columnNumberOperator_sourceLabel_at,
        source_columnDegree_one_or_two τ hcol]
      norm_num
    · simp only [ite_eq_right hc]
      exact map_zero (columnNumberLinear i)
  · rw [hpoly]
    simp only [columnNumberOperator_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : c 0=i ∧ c 1=j
    · rw [ite_eq_left hc,←hc.2,columnNumberOperator_sourceLabel_at,
        source_columnDegree_one_or_two τ hcol]
      have h1 : (1 : Fin (τ.interior+2)).val<2 := by norm_num
      rw [ite_eq_left h1,one_smul]
    · simp only [ite_eq_right hc]
      exact map_zero (columnNumberLinear j)

/-- Actual source boundaries have exact column-chaos degree one at each
end. This includes every fixed stem and preserves the signed source. -/
theorem boundaryNumberOperator_source (τ : FramedShape) (hcol : τ.RegularColumns) :
    boundaryNumberOperator (τ.toShape.matrixPolynomial d m)=(2 : ℝ) • τ.toShape.matrixPolynomial d m := by
  apply Matrix.ext
  intro i j
  change columnNumberOperator i (τ.toShape.matrixPolynomial d m i j)+
    columnNumberOperator j (τ.toShape.matrixPolynomial d m i j)=(2 : ℝ) • τ.toShape.matrixPolynomial d m i j
  rw [(source_matrix_columnNumber_boundary τ hcol i j).1,
    (source_matrix_columnNumber_boundary τ hcol i j).2]
  module

theorem boundaryNumberOperator_stemSourcePolynomial (H : FramedCombination)
    (hcol : ∀τ∈H.support,τ.RegularColumns) (n : ℕ) :
    boundaryNumberOperator (stemSourcePolynomial (d:=d) (m:=m) H n)=
      (2 : ℝ) • stemSourcePolynomial H n := by
  simp only [stemSourcePolynomial,map_sum,map_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [boundaryNumberOperator_source _ (FramedShape.stem_regularColumns n (hcol τ hτ))]
  exact smul_comm _ _ _

theorem boundaryNumberOperator_rootReturnDefectPolynomial (H : FramedCombination)
    (hcol : ∀τ∈H.support,τ.RegularColumns) (n : ℕ) :
    boundaryNumberOperator (rootReturnDefectPolynomial (d:=d) (m:=m) H n)=
      (2 : ℝ) • rootReturnDefectPolynomial H n := by
  simp only [rootReturnDefectPolynomial,map_sum,map_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [boundaryNumberOperator_source _ (FramedShape.stem_regularColumns n (hcol τ hτ))]
  module

theorem boundaryNumberOperator_actualFreshSourcePrimitivePolynomial (H : FramedCombination)
    (hcol : ∀τ∈H.support,τ.RegularColumns) (n : ℕ) :
    boundaryNumberOperator (actualFreshSourcePrimitivePolynomial (d:=d) (m:=m) H n)=
      (2 : ℝ) • actualFreshSourcePrimitivePolynomial H n := by
  rw [actualFreshSourcePrimitivePolynomial_eq_stem_and_finite_defect]
  simp only [map_add,map_neg,boundaryNumberOperator_stemSourcePolynomial H hcol,
    signedRootReturnDefectPrefix,map_sum,map_smul,boundaryNumberOperator_rootReturnDefectPolynomial H hcol,
    smul_add,smul_neg,Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

/-- Full outer-boundary number rule at a distinct matrix entry. The
receiver/source derivative terms are retained literally. -/
theorem boundaryNumber_outer_product (r : Fin m) (i j : Fin d) (hij : i≠j)
    (Q : SamplePoly d m) :
    columnNumberOperator i (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*Q)+
      columnNumberOperator j (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*Q)=
      (2 : ℝ) • (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*Q)+
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
        (columnNumberOperator i Q+columnNumberOperator j Q)-
      (2*(d : ℝ)⁻¹) •
        (MvPolynomial.X (r,j)*MvPolynomial.pderiv (r,i) Q+
          MvPolynomial.X (r,i)*MvPolynomial.pderiv (r,j) Q) := by
  have hj:=columnNumber_lifted_test r j i (Ne.symm hij) Q
  rw [mul_comm (MvPolynomial.X (r,j)) (MvPolynomial.X (r,i))] at hj
  rw [columnNumber_lifted_test r i j hij,hj]
  simp only [mul_add]
  module

noncomputable def boundaryNumberClosedSource (K : PolyMat (Fin m×Fin d) d) :
    PolyMat (Fin m×Fin d) d := fun i j=>if i=j then 0 else
      ∑r : Fin m,MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
        (columnNumberOperator i (sourceConstraintRow r K)+columnNumberOperator j (sourceConstraintRow r K))

noncomputable def boundaryNumberOuterDerivative (K : PolyMat (Fin m×Fin d) d) :
    PolyMat (Fin m×Fin d) d := fun i j=>if i=j then 0 else
      ∑r : Fin m,(MvPolynomial.X (r,j)*MvPolynomial.pderiv (r,i) (sourceConstraintRow r K)+
        MvPolynomial.X (r,i)*MvPolynomial.pderiv (r,j) (sourceConstraintRow r K))

/-- The exact column-number comparison for the physical constraint. No
source regularity is assumed, and the complete outer derivative remains. -/
theorem boundaryNumberOperator_offdiagConstraintPoly (K : PolyMat (Fin m×Fin d) d) :
    boundaryNumberOperator (offdiagConstraintPoly K)-
      (2 : ℝ) • offdiagConstraintPoly K=
      boundaryNumberClosedSource K-(2*(d : ℝ)⁻¹) • boundaryNumberOuterDerivative K := by
  apply Matrix.ext
  intro i j
  change columnNumberOperator i (if i=j then 0 else ∑r : Fin m,
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*sourceConstraintRow r K)+
    columnNumberOperator j (if i=j then 0 else ∑r : Fin m,
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*sourceConstraintRow r K)-
    (2 : ℝ) • (if i=j then 0 else ∑r : Fin m,
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*sourceConstraintRow r K)=
    (if i=j then 0 else ∑r : Fin m,MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
      (columnNumberOperator i (sourceConstraintRow r K)+columnNumberOperator j (sourceConstraintRow r K)))-
    (2*(d : ℝ)⁻¹) • (if i=j then 0 else ∑r : Fin m,
      (MvPolynomial.X (r,j)*MvPolynomial.pderiv (r,i) (sourceConstraintRow r K)+
       MvPolynomial.X (r,i)*MvPolynomial.pderiv (r,j) (sourceConstraintRow r K)))
  by_cases hij : i=j
  · simp only [ite_eq_left hij]
    change columnNumberLinear i 0+columnNumberLinear j 0-(2 : ℝ) • 0=0-(2*(d : ℝ)⁻¹) • 0
    simp only [map_zero,smul_zero,add_zero,sub_zero]
  · simp only [ite_eq_right hij,columnNumberOperator_sum]
    rw [←Finset.sum_add_distrib]
    simp_rw [boundaryNumber_outer_product _ i j hij]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.smul_sum]
    abel

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_defect_moment` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  SingleHitMoments DoubleHitMoments UsedBoundaryMoments VerticalLongNormalOccupied HomogeneousSourceSlices
  DoubleHit HorizontalSpaceSupport HorizontalMPEvolution MPForcedRecurrence
  VerticalLongFiniteCoefficients CompressedLiftGram
variable {d m : ℕ}

theorem jointCreatedOperator_eq_single_add_transpose (K : PolyMat (Fin m × Fin d) d) :
    jointCreatedOperator K = singleCreatedPolynomial K + (singleCreatedPolynomial K)ᵀ := by
  apply Matrix.ext
  intro i j
  change oneCreatedFull i j K + oneCreatedFull j i K = _
  rw [←singleCreatedPolynomial_eq_full, ←singleCreatedPolynomial_eq_full]
  rfl

/-- The two centered single-hit branches retain the one-created moment gain. -/
theorem jointCreatedOperator_moment_sixteen_le (hd : 0 < d)
    (D : ℕ) (hD : 1 ≤ D) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀a b, K a b ∈ chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial
      (fun ij : Fin d × Fin d => jointCreatedOperator K ij.1 ij.2)^16) ≤
      (4*(m : ℝ)*(d : ℝ)*singleHitMomentNumerator D/(d : ℝ)^4)^16 *
        expectation d m (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2)^16) := by
  let P : Fin d × Fin d → SamplePoly d m := fun ij => singleCreatedPolynomial K ij.1 ij.2
  have hJ : (fun ij : Fin d × Fin d => jointCreatedOperator K ij.1 ij.2) =
      fun ij => P ij + P (ij.2,ij.1) := by
    funext ij
    exact congrArg (fun M : PolyMat (Fin m × Fin d) d => M ij.1 ij.2)
      (jointCreatedOperator_eq_single_add_transpose K)
  rw [hJ]
  have hh := hs_add_sixteen_le (d:=d) (m:=m) (B:=Fin d × Fin d) P (fun ij => P (ij.2,ij.1))
  rw [hilbertEnergyPolynomial_transpose P] at hh
  have hm := singleCreatedPolynomial_moment_sixteen_le hd D hD K hK
  change expectation d m (hilbertEnergyPolynomial P^16) ≤ _ at hm
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add hm hm)
    (by positivity : (0:ℝ) ≤ 2^31))
  apply hh'.trans_eq
  generalize (expectation d m (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2)^16)) = E
  generalize singleHitMomentNumerator D = u
  ring

/-- The root-return defect is still a scalar multiple of the same whole
signed source after centering both single-hit branches. -/
theorem jointCreated_rootDefect_squareSlice (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (hcol : ∀τ∈H.support, τ.RegularColumns)
    (n j : ℕ) :
    jointCreatedOperator (rootReturnDefectPolynomial (d:=d) (m:=m) (framedSquareSlice H n) j) =
      (rootReturnCoefficientAt d n j-1) •
        jointCreatedOperator (stemSourcePolynomial (framedSquareSlice H n) j) := by
  rw [rootReturnDefectPolynomial_squareSlice H hrow hcol, map_smul]

/-- A genuine d^-6 creation/finite-defect energy bound, before the m*d
coefficient repetition. It applies to the actual centered root source. -/
theorem jointCreated_rootDefect_squareSlice_moment_sixteen_le
    (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (hcol : ∀τ∈H.support, τ.RegularColumns)
    (n j D : ℕ) (hD : 1 ≤ D) (hcapacity : 2*(n+j)+2 ≤ d)
    (hK : ∀a b, stemSourcePolynomial (d:=d) (m:=m) (framedSquareSlice H n) j a b ∈
      chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial (fun ij : Fin d × Fin d =>
      jointCreatedOperator (rootReturnDefectPolynomial (framedSquareSlice H n) j) ij.1 ij.2)^16) ≤
      (4*(m : ℝ)*(d : ℝ)*singleHitMomentNumerator D*(4*(n+j : ℕ)+3 : ℝ)^2/(d : ℝ)^6)^16 *
        expectation d m (hilbertEnergyPolynomial (fun ij : Fin d × Fin d =>
          stemSourcePolynomial (framedSquareSlice H n) j ij.1 ij.2)^16) := by
  let K := stemSourcePolynomial (d:=d) (m:=m) (framedSquareSlice H n) j
  have hd : 0 < d := by omega
  simp only [jointCreated_rootDefect_squareSlice H hrow hcol, Matrix.smul_apply]
  change expectation d m (hilbertEnergyPolynomial
    (fun ij : Fin d × Fin d => (rootReturnCoefficientAt d n j-1) •
      jointCreatedOperator K ij.1 ij.2)^16) ≤ _
  rw [expectation_hs_smul]
  have hδ := abs_rootReturnCoefficientAt_sub_one_le n j hcapacity
  have hs := pow_le_pow_left₀ (abs_nonneg (rootReturnCoefficientAt d n j-1)) hδ 2
  rw [sq_abs] at hs
  have he : 0 ≤ expectation d m (hilbertEnergyPolynomial
      (fun ij : Fin d × Fin d => jointCreatedOperator K ij.1 ij.2)^16) := by
    apply expectation_nonneg
    intro v
    simp only [hilbertEnergyPolynomial, map_pow, map_sum]
    positivity
  have hp := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg (rootReturnCoefficientAt d n j-1)) hs 16) he
  have hm := jointCreatedOperator_moment_sixteen_le hd D hD K hK
  apply (hp.trans (mul_le_mul_of_nonneg_left hm (by positivity))).trans_eq
  rw [←mul_assoc, ←mul_pow]
  congr 2
  field_simp

private theorem stem_succ_eq (τ : FramedShape) (j : ℕ) :
    FramedShape.stem (j+1) τ = FramedShape.stem j τ.wrap := by
  induction j with
  | zero => rfl
  | succ j ih => change (FramedShape.stem (j+1) τ).wrap = (FramedShape.stem j τ.wrap).wrap; rw [ih]

theorem stemSourcePolynomial_eq_sourceMap (H : FramedCombination) (j : ℕ) :
    stemSourcePolynomial (d:=d) (m:=m) H j =
      framedPolynomial d m (sourceMap H (FreshBoundaryCovariance.boundarySourceDepth j)) := by
  unfold framedPolynomial sourceMap
  rw [Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,stemSourcePolynomial]
  cases j with
  | zero => rfl
  | succ j => simp only [FreshBoundaryCovariance.boundarySourceDepth,Function.comp_apply,sourceShape,stem_succ_eq]

private theorem singleNumerator_le_double (D : ℕ) :
    singleHitMomentNumerator D ≤ doubleHitMomentNumerator D := by
  have hc : 1 ≤ columnOccupancyMomentConstant D := by
    unfold columnOccupancyMomentConstant
    have h : 1 ≤ 512*(D+1 : ℝ)^2+1 := by nlinarith [sq_nonneg (D+1 : ℝ)]
    nlinarith [sq_nonneg (512*(D+1 : ℝ)^2)]
  have hcn : 0 ≤ columnOccupancyMomentConstant D := by linarith
  unfold singleHitMomentNumerator doubleHitMomentNumerator
  apply mul_le_mul_of_nonneg_left _ (by unfold freshRowMomentConstant; positivity)
  nlinarith

/-- A full source moment estimate for the actual centered root-return
error. All hypotheses are source structure, calibration, and finite-size
conditions; no moment estimate is supplied as an input. -/
theorem integral_jointCreated_rootDefect_squareSlice_sixteen_le
    {Dv T : ℕ} (hd : 0 < d) (hm : (m : ℝ) ≤ (d : ℝ)^2)
    (H : FramedCombination) (hgrammar : ∀τ∈H.support, ProperHorizontalShape τ)
    (hsymm : ∀(n : ℕ) (v : Fin m → Fin d → ℝ), (evaluateFramed v (framedSquareSlice H n)).IsSymm)
    (hsize : ∀τ∈H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4) (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (hcapacity : 2*(Dv+T)+2 ≤ d) (n j : ℕ) (hn : n ≤ Dv) (hj : j ≤ T) :
    (∫v : Fin m → Fin d → ℝ,
      frobInner
        (evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (jointCreatedOperator (rootReturnDefectPolynomial (framedSquareSlice H n) j)))
        (evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (jointCreatedOperator (rootReturnDefectPolynomial (framedSquareSlice H n) j)))^16
          ∂gaussianSample d m) ≤
      (d : ℝ)^17*((2 : ℝ)^150*(Dv+T+2 : ℝ)^15*(A*4^Dv)/d)^32 := by
  by_cases hn0 : n=0
  · subst n
    rw [framedSquareSlice_zero_of_horizontal_support H hgrammar]
    simp only [rootReturnDefectPolynomial,Finsupp.support_zero,Finset.sum_empty,map_zero,
      frobInner_eq_sum,Matrix.zero_apply,mul_zero,Finset.sum_const_zero,
      zero_pow (by decide : 16≠0),integral_zero]
    positivity
  let G := framedSquareSlice H n
  let depth := FreshBoundaryCovariance.boundarySourceDepth j
  let D := 4*(n+j)
  let W : ℝ := Dv+T+2
  let K := stemSourcePolynomial (d:=d) (m:=m) G j
  let Num := doubleHitMomentNumerator D
  let c : ℝ := 4*(n+j : ℕ)+3
  have hrow : ∀τ∈H.support, τ.DegreeFourRows :=
    fun τ hτ => InitialWrapHermite.degreeFourRows_of_horizontalShape (hgrammar τ hτ)
  have hcol : ∀τ∈H.support, τ.RegularColumns :=
    fun τ hτ => InitialRootedWick.horizontal_source_regularColumns (hgrammar τ hτ)
  have hcost : sourceDepthCost depth=j := by cases j <;> rfl
  have hdepth : ∀r, depth=some r → r≤ T := by
    intro r hr
    cases j with
    | zero => simp [depth,FreshBoundaryCovariance.boundarySourceDepth] at hr
    | succ j =>
      simp only [depth,FreshBoundaryCovariance.boundarySourceDepth,Option.some.injEq] at hr
      omega
  have hK : ∀a b, K a b∈chaosSubmodule d D := by
    intro a b
    dsimp [K]
    rw [stemSourcePolynomial_eq_sourceMap]
    have hh := sourceMap_squareSlice_chaos (d:=d) (m:=m) H hgrammar n depth a b
    rw [hcost] at hh
    exact hh
  have hmoment := jointCreated_rootDefect_squareSlice_moment_sixteen_le
    H hrow hcol n j D (by dsimp [D]; omega) (by omega) hK
  have hNum : 0 ≤ Num := by
    dsimp [Num,doubleHitMomentNumerator,freshRowMomentConstant,columnOccupancyMomentConstant]
    positivity
  have hsingle : 0 ≤ singleHitMomentNumerator D := by
    dsimp [singleHitMomentNumerator,freshRowMomentConstant,columnOccupancyMomentConstant]
    positivity
  have hdR : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast (show 1≤ d by omega)
  have hcoef : 4*(m : ℝ)*(d : ℝ)*singleHitMomentNumerator D*c^2/(d : ℝ)^6 ≤
      (4*Num*c^2)/(d : ℝ)^2 := by
    calc
      _ ≤ 4*(d : ℝ)^2*(d : ℝ)*Num*c^2/(d : ℝ)^6 := by
        dsimp [Num]
        gcongr
        exact singleNumerator_le_double D
      _ = (4*Num*c^2)/(d : ℝ)^3 := by field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_right₀ hd1 (by norm_num : (2:ℕ)≤3)
  have hE : 0 ≤ expectation d m (hilbertEnergyPolynomial (fun ij : Fin d×Fin d => K ij.1 ij.2)^16) := by
    apply expectation_nonneg
    intro v
    simp only [map_pow,hilbertEnergyPolynomial,map_sum]
    positivity
  have hmom := hmoment.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hcoef 16) hE)
  have hG : ∀τ∈G.support,ProperHorizontalShape τ :=
    fun τ hτ => hgrammar τ (framedSquareSlice_support_subset H n hτ)
  have hsource := integral_sourceMap_frob16_of_support_le hd G hG (hsymm n)
    (fun τ hτ => hsize τ (framedSquareSlice_support_subset H n hτ)) hA
    ((framedSquareSlice_l1_le H n).trans hL1) hγ hγ1 hcal hsmall depth hdepth
  have hs : expectation d m (hilbertEnergyPolynomial (fun ij : Fin d×Fin d => K ij.1 ij.2)^16) ≤
      (d : ℝ)^17*(4*(A*4^Dv))^32 := by
    simpa only [K,stemSourcePolynomial_eq_sourceMap,expectation,LinearMap.coe_mk,AddHom.coe_mk,
      hilbertEnergyPolynomial,map_pow,map_sum,map_mul,Fintype.sum_prod_type,
      framedPolynomial_eval,frobInner_eq_sum,pow_two,depth] using hsource
  have hcp : 4*Num*c^2 ≤ (2*c*(Num+1))^2 := by
    have hn : Num≤(Num+1)^2 := by nlinarith only [sq_nonneg (Num + 1/2)]
    nlinarith only [mul_le_mul_of_nonneg_left hn (show 0≤4*c^2 by positivity)]
  have habs := normal_moment_prefactor_absorb (d:=(d:ℝ))
    (S:=4*Num*c^2) (B:=2*c*(Num+1)) (F:=A*4^Dv)
    hdR.le (by positivity) hcp hmom hs
  have hW : 1 ≤ W := by dsimp [W]; linarith [Nat.cast_nonneg Dv (α:=ℝ),Nat.cast_nonneg T (α:=ℝ)]
  have hD : (D+4 : ℝ) ≤ 4*W := by
    dsimp [D,W]
    exact_mod_cast (show 4*(n+j)+4 ≤ 4*(Dv+T+2) by omega)
  have hc : c ≤ 4*W := by
    dsimp [c,W]
    exact_mod_cast (show 4*(n+j)+3 ≤ 4*(Dv+T+2) by omega)
  have hN := doubleHit_source_constant_le hW hD
  change 4*(Num+1) ≤ (2:ℝ)^144*W^14 at hN
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hb : 4*(2*c*(Num+1)) ≤ (2:ℝ)^150*W^15 := by
    calc
      _ = (2*c)*(4*(Num+1)) := by ring
      _ ≤ (2*(4*W))*((2:ℝ)^144*W^14) := by gcongr
      _ ≤ _ := by
        have hp : 0≤ W^15 := by positivity
        ring_nf
        nlinarith only [hp]
  have hfinal := habs.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (show 4*(2*c*(Num+1))*(A*4^Dv)/d ≤ (2:ℝ)^150*W^15*(A*4^Dv)/d by
        gcongr) 32) (by positivity : 0≤(d:ℝ)^17))
  simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hilbertEnergyPolynomial,
    map_pow,map_sum,map_mul,Fintype.sum_prod_type,frobInner_eq_sum,pow_two,
    evalPolyMatrix_apply,W] using hfinal

noncomputable def centeredDefectSourceLinear (v : Fin m → Fin d → ℝ) (j : ℕ) :
    FramedCombination →ₗ[ℝ] Mat d :=
  (evalPolyMatrix (fun rc=>v rc.1 rc.2)).toLinearMap.comp
    (jointCreatedOperator.comp (Finsupp.linearCombination ℝ (fun τ : FramedShape =>
      (VerticalRepeatedRowSplit.rootPairCoefficient (FramedShape.stem j τ) d-1) •
        (FramedShape.stem j τ).toShape.matrixPolynomial d m)))

theorem centeredDefectSourceLinear_apply (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    centeredDefectSourceLinear v j H =
      evalPolyMatrix (fun rc=>v rc.1 rc.2) (jointCreatedOperator (rootReturnDefectPolynomial H j)) := rfl

theorem integral_jointCreated_rootDefect_sixteen_le
    {Dv T : ℕ} (hd : 0 < d) (hm : (m : ℝ) ≤ (d : ℝ)^2)
    (H : FramedCombination) (hgrammar : ∀τ∈H.support, ProperHorizontalShape τ)
    (hsymm : ∀(n : ℕ) (v : Fin m → Fin d → ℝ), (evaluateFramed v (framedSquareSlice H n)).IsSymm)
    (hsize : ∀τ∈H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4) (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (hcapacity : 2*(Dv+T)+2 ≤ d) (j : ℕ) (hj : j ≤ T) :
    (∫v : Fin m → Fin d → ℝ,
      frobInner (evalPolyMatrix (fun rc=>v rc.1 rc.2)
        (jointCreatedOperator (rootReturnDefectPolynomial H j)))
        (evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (jointCreatedOperator (rootReturnDefectPolynomial H j)))^16 ∂gaussianSample d m) ≤
      (d : ℝ)^17*((2 : ℝ)^150*(Dv+T+2 : ℝ)^16*(A*4^Dv)/d)^32 := by
  let W : ℝ := Dv+T+2
  let R : ℝ := (2 : ℝ)^150*W^15*(A*4^Dv)/d
  have hS : ∀τ∈H.support,τ.squares≤ Dv := by
    intro τ hτ
    have hv := hsize τ hτ
    change τ.squares+(τ.interior+2)≤ Dv at hv
    omega
  have hi (n : ℕ) (_hn : n∈Finset.range (Dv+1)) :
      Integrable (fun v : Fin m → Fin d → ℝ =>
        (∑ij : Fin d×Fin d,(centeredDefectSourceLinear v j (framedSquareSlice H n) ij.1 ij.2)^2)^16)
        (gaussianSample d m) := by
    have hfn (a b : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
        centeredDefectSourceLinear v j (framedSquareSlice H n) a b) :=
      ⟨jointCreatedOperator (rootReturnDefectPolynomial (framedSquareSlice H n) j) a b, fun _=>rfl⟩
    simpa only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two] using
      frob_pow_integrable (fun v : Fin m → Fin d → ℝ =>
        centeredDefectSourceLinear v j (framedSquareSlice H n)) hfn 16

  have hMom (n : ℕ) (hn : n∈Finset.range (Dv+1)) :
      (∫v : Fin m → Fin d → ℝ,
        (∑ij : Fin d×Fin d,(centeredDefectSourceLinear v j (framedSquareSlice H n) ij.1 ij.2)^2)^16
          ∂gaussianSample d m)≤(d : ℝ)^17*R^32 := by
    have hh := integral_jointCreated_rootDefect_squareSlice_sixteen_le hd hm H hgrammar hsymm hsize
      hA hL1 hγ hγ1 hcal hsmall hcapacity n j (by have hn' := Finset.mem_range.mp hn; omega) hj
    simpa only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two,R,W,
      centeredDefectSourceLinear_apply] using hh
  have hh := integral_hilbert_sum_sixteen_le (gaussianSample d m) (Finset.range (Dv+1))
    (fun n v (ij : Fin d×Fin d) => centeredDefectSourceLinear v j (framedSquareSlice H n) ij.1 ij.2)
    ((d : ℝ)^17) R hi hMom
  have hlin (v : Fin m → Fin d → ℝ) (ij : Fin d×Fin d) :
      centeredDefectSourceLinear v j H ij.1 ij.2=
        ∑n∈Finset.range (Dv+1),centeredDefectSourceLinear v j (framedSquareSlice H n) ij.1 ij.2 := by
    have hs := congrArg (fun G => centeredDefectSourceLinear v j G) (sum_framedSquareSlice H Dv hS)
    rw [map_sum] at hs
    simpa only [Matrix.sum_apply] using congrArg (fun M : Mat d => M ij.1 ij.2) hs.symm
  simp_rw [←hlin] at hh
  have hh' : (∫v : Fin m → Fin d → ℝ,
      frobInner (centeredDefectSourceLinear v j H) (centeredDefectSourceLinear v j H)^16
      ∂gaussianSample d m) ≤ (d : ℝ)^17*(((Finset.range (Dv+1)).card : ℝ)*R)^32 := by
    simpa only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two] using hh
  change (∫v : Fin m → Fin d → ℝ,
      frobInner (centeredDefectSourceLinear v j H) (centeredDefectSourceLinear v j H)^16
      ∂gaussianSample d m) ≤ _
  apply hh'.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg d) 17)
  apply pow_le_pow_left₀ (by dsimp [R,W]; positivity)
  have hcard : ((Finset.range (Dv+1)).card : ℝ)≤ W := by
    simp only [Finset.card_range,Nat.cast_add,Nat.cast_one]
    dsimp [W]
    linarith [Nat.cast_nonneg T (α:=ℝ)]
  have hR : 0≤ R := by dsimp [R,W]; positivity
  calc
    _ ≤ W*R := mul_le_mul_of_nonneg_right hcard hR
    _ = _ := by dsimp [R,W]; ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
