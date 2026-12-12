import graph.offdiag.schur.original.root_receiver_alphabet
import graph.vertical.actual.nonroot_comparison
import graph.offdiag.schur.tracefree_lift_energy
import graph.offdiag.lift
import graph.offdiag.schur.source.polynomial_moment

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.NonrootSampleOpening
open GramRankOne ProperRecursion WrapTelescope VerticalRepeatedRowSplit
  SeedFirstWrapContractions FreshBoundaryPairContractions VerticalMPCollision
  HorizontalMPEvolution VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening
  NonrootSourceSurrogate

variable {d m : ℕ}

/-- Forward application of the genuine vector opening identifies the
occupied lift. No injectivity of offdiagLift is used or asserted. -/
theorem sourceOccupiedSampleWeight_lift (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    offdiagLift v (sourceOccupiedSampleWeight τ v)=repeatedSampleCollision τ v := by
  have h:=freshRowLift_add_repeated τ v
  change freshRowLift τ v+repeatedSampleCollision τ v=
    offdiagLift v (constraintMap v (τ.toShape.matrix v)) at h
  rw [constraint_source_vector_opening,map_add,rootPairFreshSampleWeight_lift] at h
  exact (add_left_cancel h).symm

/-- Both the full original source and the occupied ORIGINAL row response
are kept under the SAME polynomial; no long-stem source bound is invoked. -/
theorem propagated_freshRowLift (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    aeval (offdiagLiftConstraint v) p (freshRowLift τ v)=
      offdiagLift v ((aeval (offdiagGram v) p)*ᵥ
        (constraintMap v (τ.toShape.matrix v)-sourceOccupiedSampleWeight τ v)) := by
  have hv : rootPairFreshSampleWeight τ v=
      constraintMap v (τ.toShape.matrix v)-sourceOccupiedSampleWeight τ v := by
    rw [constraint_source_vector_opening]
    abel
  rw [←rootPairFreshSampleWeight_lift,offdiagLift_matrix_polynomial_intertwine,hv]

theorem propagated_repeatedSampleCollision (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    aeval (offdiagLiftConstraint v) p (repeatedSampleCollision τ v)=
      offdiagLift v ((aeval (offdiagGram v) p)*ᵥsourceOccupiedSampleWeight τ v) := by
  rw [←sourceOccupiedSampleWeight_lift,offdiagLift_matrix_polynomial_intertwine]

/-- The non-repeated part includes BOTH original boundary orientations,
the finite used-row correction and every other fresh coordinate collision. -/
noncomputable def wrapBoundaryPart (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  boundaryPairRemainder τ v+otherFreshCoordinateCollision τ v-
    ((τ.squares : ℝ)/(d : ℝ)^2) •
      (τ.toShape.matrix v+(τ.toShape.matrix v).transpose)

theorem compensatedWrapCollision_eq_occupied_add_boundary (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    compensatedWrapCollision τ v=
      offdiagLift v (sourceOccupiedSampleWeight τ v)+wrapBoundaryPart τ v := by
  rw [sourceOccupiedSampleWeight_lift]
  unfold compensatedWrapCollision wrapBoundaryPart
  abel

theorem propagated_compensatedWrapCollision (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    aeval (offdiagLiftConstraint v) p (compensatedWrapCollision τ v)=
      offdiagLift v ((aeval (offdiagGram v) p)*ᵥsourceOccupiedSampleWeight τ v)+
        aeval (offdiagLiftConstraint v) p (wrapBoundaryPart τ v) := by
  rw [compensatedWrapCollision_eq_occupied_add_boundary,map_add,
    offdiagLift_matrix_polynomial_intertwine]

/-- The newest extracted root is absent, but every deeper repeated row,
source row and actual finite correction stays in this literal matrix. -/
noncomputable def remainderBoundaryPart (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  nonrootRepeatedSampleCollision τ v+boundaryPairRemainder τ.wrap v+
    otherFreshCoordinateCollision τ.wrap v-
    ((τ.wrap.squares : ℝ)/(d : ℝ)^2) •
      (τ.wrap.toShape.matrix v+(τ.wrap.toShape.matrix v).transpose)

theorem compensatedRemainder_eq_fresh_add_boundary (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    singleSourceCompensatedWrapRemainder τ v=
      rootPairCoefficient τ d • freshRowLift τ v+remainderBoundaryPart τ v := by
  unfold singleSourceCompensatedWrapRemainder remainderBoundaryPart
  abel

theorem propagated_compensatedRemainder (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    aeval (offdiagLiftConstraint v) p (singleSourceCompensatedWrapRemainder τ v)=
      rootPairCoefficient τ d •
        offdiagLift v ((aeval (offdiagGram v) p)*ᵥ
          (constraintMap v (τ.toShape.matrix v)-sourceOccupiedSampleWeight τ v))+
      aeval (offdiagLiftConstraint v) p (remainderBoundaryPart τ v) := by
  rw [compensatedRemainder_eq_fresh_add_boundary,map_add,map_smul,propagated_freshRowLift]

/-- The actual alternating lifted prefix is transported as ONE signed
sample vector. Its source definition and every original depth are unchanged. -/
theorem singleSourceLiftedPrefixRawResponse_eq_sample (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (N : ℕ) :
    singleSourceLiftedPrefixRawResponse τ v γ N=
      offdiagLift v (∑ r ∈ Finset.range N,(-1 : ℝ)^(r+1) •
        ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r+1))))*ᵥ
          constraintMap v (singleSourceAlternatingSourcePrefix τ v r))) := by
  have hterm (r : ℕ) :
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (N-(r+1)))
        (offdiagLiftConstraint v (singleSourceAlternatingSourcePrefix τ v r))=
      offdiagLift v ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r+1))))*ᵥ
        constraintMap v (singleSourceAlternatingSourcePrefix τ v r)) := by
    have hs : offdiagLiftConstraint v (singleSourceAlternatingSourcePrefix τ v r)=
        offdiagLift v (constraintMap v (singleSourceAlternatingSourcePrefix τ v r)) := by
      rw [offdiagLiftConstraint_eq_comp,LinearMap.comp_apply]
    rw [hs,offdiagLift_matrix_polynomial_intertwine]
  unfold singleSourceLiftedPrefixRawResponse
  simp_rw [hterm]
  simp only [map_sum,map_smul]

/-- Actual full source response. sigma_r is always the literal
stem r tau.wrap; it is never declared a new proper horizontal source. -/
noncomputable def rawNonrootSampleResponse (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Fin m → ℝ :=
  -((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (L+2)))*ᵥ
      sourceOccupiedSampleWeight τ v)+
    (∑ r ∈ Finset.range (L+2),(-1 : ℝ)^(r+1) •
      ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (L+2-(r+1))))*ᵥ
        constraintMap v (singleSourceAlternatingSourcePrefix τ v r)))+
    (aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (L+1)))*ᵥ
      sourceOccupiedSampleWeight τ.wrap v-
    ∑ r ∈ Finset.range (L+1),(-1 : ℝ)^r •
      (rootPairCoefficient (FramedShape.stem r τ.wrap) d •
        ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (L-r)))*ᵥ
          (constraintMap v ((FramedShape.stem r τ.wrap).toShape.matrix v)-
            sourceOccupiedSampleWeight (FramedShape.stem r τ.wrap) v)))

noncomputable def rawNonrootBoundaryResponse (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  -aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+2))
      (wrapBoundaryPart τ v)+
    aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+1))
      (wrapBoundaryPart τ.wrap v)-
    ∑ r ∈ Finset.range (L+1),(-1 : ℝ)^r •
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L-r))
        (remainderBoundaryPart (FramedShape.stem r τ.wrap) v)

/-- Exact nonroot opening; no calibration, dimension room, source grammar,
class-count condition, response gate or inverse is a hypothesis. -/
theorem singleSourceNonrootPrimitiveResponse_eq_source_opening (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    singleSourceNonrootPrimitiveResponse τ v γ L=
      offdiagLift v (rawNonrootSampleResponse τ v γ L)+
        rawNonrootBoundaryResponse τ v γ L := by
  unfold singleSourceNonrootPrimitiveResponse
  rw [propagated_compensatedWrapCollision,propagated_compensatedWrapCollision,
    singleSourceLiftedPrefixRawResponse_eq_sample]
  unfold singleSourceCompensatedRemainderResponse
  simp_rw [propagated_compensatedRemainder]
  simp only [rawNonrootSampleResponse,rawNonrootBoundaryResponse,map_add,map_sub,
    map_neg,map_sum,map_smul,smul_add,Finset.sum_add_distrib]
  abel

/-- The actual scalar kind=none source response, without replacing the
sample norm column by its mean or deleting a tracefree-projector channel. -/
theorem polynomial_source_scalar_channel (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    sampleNormVector v ⬝ᵥ ((aeval (offdiagGram v) p)*ᵥ
      constraintMap v (τ.toShape.matrix v))=
        diagonalSchurSourcePolynomial v p none τ := rfl

/-- The whole polynomial comparison on a common output matrix. The
source-source Schur feedback and the complete scalar projector are explicit.
This equality does NOT assert that any one of these terms is small. -/
theorem nonroot_sub_polynomial_surrogate_eq_opening (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ a : ℝ) (L : ℕ) (p : ℝ[X]) :
    let P:=aeval (offdiagGram v) p
    let u:=sourceCoordinates v P (τ.toShape.matrix v)
    let w:=P*ᵥ(traceFreeDiagonalCoordinates v*ᵥu)
    singleSourceNonrootPrimitiveResponse τ v γ L-
      sourceSurrogate v a P (τ.toShape.matrix v)=
      rawNonrootBoundaryResponse τ v γ L-Matrix.diagonal u+
        offdiagLift v (rawNonrootSampleResponse τ v γ L+w)-
      ((a*diagonalSchurSourcePolynomial v p none τ-
        sampleNormVector v ⬝ᵥ w)/(d : ℝ)) • projPerp v (1 : Mat d) := by
  dsimp only
  rw [singleSourceNonrootPrimitiveResponse_eq_source_opening,sourceSurrogate_explicit,
    polynomial_source_scalar_channel,map_add]
  abel

private theorem offdiagLift_entry (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ)
    (i j : Fin d) :
    offdiagLift v w i j=
      if i=j then 0 else ∑s : Fin m,w s*(v s i*v s j) := by
  simp only [offdiagLift_apply,SeedAlgebra.seedOffDiag,liftMap_apply,
    Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]

/-- Both original output roots are retained explicitly, even on the
matrix diagonal. The final scalar projected identity is not discarded. -/
theorem nonroot_polynomial_comparison_entry (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ a : ℝ) (L : ℕ) (p : ℝ[X]) (i j : Fin d) :
    let P:=aeval (offdiagGram v) p
    let u:=sourceCoordinates v P (τ.toShape.matrix v)
    let w:=P*ᵥ(traceFreeDiagonalCoordinates v*ᵥu)
    (singleSourceNonrootPrimitiveResponse τ v γ L-
      sourceSurrogate v a P (τ.toShape.matrix v)) i j=
      rawNonrootBoundaryResponse τ v γ L i j-(if i=j then u i else 0)+
        (if i=j then 0 else ∑s : Fin m,
          (rawNonrootSampleResponse τ v γ L+w) s*(v s i*v s j))-
      ((a*diagonalSchurSourcePolynomial v p none τ-
        sampleNormVector v ⬝ᵥ w)/(d : ℝ))*projPerp v (1 : Mat d) i j := by
  have h:=congrArg (fun M : Mat d=>M i j)
    (nonroot_sub_polynomial_surrogate_eq_opening τ v γ a L p)
  simpa only [Matrix.sub_apply,Matrix.add_apply,Matrix.diagonal_apply,
    Matrix.smul_apply,smul_eq_mul,offdiagLift_entry] using h

end EllipsoidFitting.Graph.CompressedLiftGram.NonrootSampleOpening
