import graph.vertical.source.boundary_derivatives
import graph.vertical.offdiag.actual_witness
import graph.horizontal.mp_single_source_collision_decomposition
import graph.vertical.root.pair.raw.combination_probability

/-!
# Nonroot comparison

This module collects the following parts, each in its own section:

- `source_derivative_transfer`
- `nonroot_comparison`
-/

/-! ## `source_derivative_transfer` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof
variable {d m : ℕ}

/-- An exact creation opening of the two actual matrix-boundary derivative
orientations, including the coincident mixed Hessian. -/
theorem sourceSingleDerivativeRow_eq_creation (r : Fin m)
    (K : PolyMat (Fin m × Fin d) d) :
    sourceSingleDerivativeRow r K=
      (∑a : Fin d,∑b : Fin d,
        (gaussianCreation (r,a) (MvPolynomial.pderiv (r,b) (K a b))+
          gaussianCreation (r,b) (MvPolynomial.pderiv (r,a) (K a b))))+
      (2*(d : ℝ)⁻¹) • sourceDoubleDerivativeRow r K :=by
  have ht (a b : Fin d) :
      MvPolynomial.X (r,a)*MvPolynomial.pderiv (r,b) (K a b)+
        MvPolynomial.X (r,b)*MvPolynomial.pderiv (r,a) (K a b)=
      gaussianCreation (r,a) (MvPolynomial.pderiv (r,b) (K a b))+
        gaussianCreation (r,b) (MvPolynomial.pderiv (r,a) (K a b))+
      (2*(d : ℝ)⁻¹) • MvPolynomial.pderiv (r,a) (MvPolynomial.pderiv (r,b) (K a b)) :=by
    unfold gaussianCreation
    rw [pderiv_comm (r,b) (r,a)]
    module
  have hh :=Finset.sum_congr (s₁:=Finset.univ) rfl
    (fun a (_ : a∈(Finset.univ : Finset (Fin d)))=>
      Finset.sum_congr (s₁:=Finset.univ) rfl
        (fun b (_ : b∈(Finset.univ : Finset (Fin d)))=>ht a b))
  simpa only [sourceSingleDerivativeRow,sourceDoubleDerivativeRow,LinearMap.coe_mk,AddHom.coe_mk,
    Finset.sum_add_distrib,Finset.smul_sum] using hh

/-- For the original proper source the boundary Hessian is zero, so its
literal derivative row is a pure creation contraction. -/
theorem proper_sourceSingleDerivativeRow_eq_creation (τ : FramedShape)
    (hτ : ProperHorizontalShape τ) (r : Fin m) :
    sourceSingleDerivativeRow r (τ.toShape.matrixPolynomial d m)=
      ∑a : Fin d,∑b : Fin d,
        (gaussianCreation (r,a) (MvPolynomial.pderiv (r,b) (τ.toShape.matrixPolynomial d m a b))+
          gaussianCreation (r,b) (MvPolynomial.pderiv (r,a) (τ.toShape.matrixPolynomial d m a b))) :=by
  rw [sourceSingleDerivativeRow_eq_creation,
    proper_source_matrix_mixed_boundary_hessian_zero τ hτ,smul_zero,add_zero]

/-- Every test derivative remains. The test can contain the actual response
and all the other copies of its high moment. -/
theorem expectation_proper_sourceSingleDerivativeRow (τ : FramedShape)
    (hτ : ProperHorizontalShape τ) (r : Fin m) (Q : SamplePoly d m) :
    expectation d m (sourceSingleDerivativeRow r (τ.toShape.matrixPolynomial d m)*Q)=
      (d : ℝ)⁻¹*∑a : Fin d,∑b : Fin d,
        expectation d m (
          MvPolynomial.pderiv (r,b) (τ.toShape.matrixPolynomial d m a b)*MvPolynomial.pderiv (r,a) Q+
          MvPolynomial.pderiv (r,a) (τ.toShape.matrixPolynomial d m a b)*MvPolynomial.pderiv (r,b) Q) :=by
  rw [proper_sourceSingleDerivativeRow_eq_creation τ hτ]
  simp only [Finset.sum_mul,map_sum,add_mul,map_add,expectation_creation_mul,
    Finset.mul_sum,mul_add]

/-- The exact derivative portion of initialOtherCollision has two powers
of variance after transfer, with no assumption on the full test. -/
theorem expectation_proper_sourceDerivative_branch (τ : FramedShape)
    (hτ : ProperHorizontalShape τ) (r : Fin m) (Q : SamplePoly d m) :
    expectation d m (((d : ℝ)⁻¹ • sourceSingleDerivativeRow r (τ.toShape.matrixPolynomial d m)-
      ((d : ℝ)⁻¹)^2 • sourceDoubleDerivativeRow r (τ.toShape.matrixPolynomial d m))*Q)=
      ((d : ℝ)⁻¹)^2*∑a : Fin d,∑b : Fin d,
        expectation d m (
          MvPolynomial.pderiv (r,b) (τ.toShape.matrixPolynomial d m a b)*MvPolynomial.pderiv (r,a) Q+
          MvPolynomial.pderiv (r,a) (τ.toShape.matrixPolynomial d m a b)*MvPolynomial.pderiv (r,b) Q) :=by
  rw [proper_source_matrix_mixed_boundary_hessian_zero τ hτ,smul_zero,sub_zero,
    smul_mul_assoc,map_smul,expectation_proper_sourceSingleDerivativeRow τ hτ]
  simp only [smul_eq_mul,pow_two,mul_assoc]

theorem horizontalSource_mixed_boundary_hessian_zero (H : FramedCombination)
    (hH : H∈horizontalSpace) (r : Fin m) :
    sourceDoubleDerivativeRow r (framedPolynomial d m H)=0 :=by
  simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  apply Finset.sum_eq_zero
  intro τ hτ
  rw [proper_source_matrix_mixed_boundary_hessian_zero τ (horizontalSpace_support hH τ hτ),smul_zero]

/-- The entire signed original horizontal source transfers at once; no
absolute-value decomposition of its original coefficients is taken. -/
theorem expectation_horizontalSource_derivative_branch (H : FramedCombination)
    (hH : H∈horizontalSpace) (r : Fin m) (Q : SamplePoly d m) :
    expectation d m (((d : ℝ)⁻¹ • sourceSingleDerivativeRow r (framedPolynomial d m H)-
      ((d : ℝ)⁻¹)^2 • sourceDoubleDerivativeRow r (framedPolynomial d m H))*Q)=
      ((d : ℝ)⁻¹)^2*∑a : Fin d,∑b : Fin d,
        expectation d m (
          MvPolynomial.pderiv (r,b) (framedPolynomial d m H a b)*MvPolynomial.pderiv (r,a) Q+
          MvPolynomial.pderiv (r,a) (framedPolynomial d m H a b)*MvPolynomial.pderiv (r,b) Q) :=by
  have hz :=horizontalSource_mixed_boundary_hessian_zero H hH (d:=d) (m:=m) r
  rw [hz,smul_zero,sub_zero,smul_mul_assoc,map_smul,sourceSingleDerivativeRow_eq_creation,
    hz,smul_zero,add_zero]
  simp only [Finset.sum_mul,map_sum,add_mul,map_add,expectation_creation_mul,
    Finset.mul_sum,mul_add,smul_eq_mul,pow_two,mul_assoc]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `nonroot_comparison` -/

section

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open CompressedLiftGram MPInverse VerticalMPCollision InitialWrapHermite
  ProperRecursion WrapTelescope VerticalRawEvaluation
open VerticalRootPairGramWick.FreeInterval
variable {d m : ℕ}

/-- The whole signed non-root primitive. Its boundary and lifted-prefix
terms are retained together, rather than assigned separate size bounds. -/
noncomputable def singleSourceNonrootPrimitiveResponse (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  -aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+2))
      (compensatedWrapCollision τ v)+
    singleSourceLiftedPrefixRawResponse τ v γ (L+2)+
    aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+1))
      (compensatedWrapCollision τ.wrap v)-
    singleSourceCompensatedRemainderResponse τ v γ L

theorem singleSourceRawMPError_eq_nonroot_sub_rootPair (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (L : ℕ)
    (hm : τ.squares+(L+2)  ≤  m) :
    singleSourceRawMPError τ v γ (L+2)=
      singleSourceNonrootPrimitiveResponse τ v γ L-
        rawRootPairSourceResponse τ γ L v := by
  rw [singleSourceRawMPError_eq_rootPair_decomposition τ v γ hcal L hm]
  unfold singleSourceNonrootPrimitiveResponse
  abel

/-- The source sum uses exactly the original coefficients of H. -/
noncomputable def nonrootPrimitiveCombination (H : FramedCombination)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  ∑ τ ∈ H.support,H τ • singleSourceNonrootPrimitiveResponse τ v γ L

theorem horizontalRawMPError_eq_nonroot_sub_rootPair (H : FramedCombination)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (hH : H ∈ horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (L : ℕ)
    (hm : ∀ τ ∈ H.support,τ.squares+(L+2)  ≤  m) :
    horizontalRawMPError H v γ (L+2)=
      nonrootPrimitiveCombination H v γ L-rawRootPairCombination H γ L v := by
  rw [horizontalRawMPError_eq_sum_singleSource H v γ hH hcal (L+2) hm]
  unfold nonrootPrimitiveCombination rawRootPairCombination
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [singleSourceRawMPError_eq_nonroot_sub_rootPair τ v γ hcal L (hm τ hτ),
    smul_sub]

/-- The actual projected diagonal correction is kept inside the whole
remaining response. No trace-free-source shortcut removes its scalar part. -/
noncomputable def projectedDiagonalNonrootComparison (H : FramedCombination)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  nonrootPrimitiveCombination H v γ L-
    (1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H))

/-- The original comparison consists of this whole combined response and
the already controlled root-pair combination, at the same literal cutoff. -/
theorem rawVerticalLeading_sub_actualWitness_eq_nonroot_sub_rootPair
    (H : FramedCombination) (v : Fin m  →  Fin d  →  ℝ) {γ : ℝ}
    (hγ : γ  ≠  1) (hH : H ∈ horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (L : ℕ)
    (hm : ∀ τ ∈ H.support,τ.squares+(L+2)  ≤  m) :
    rawVerticalLeading v γ (L+2) H-
        offdiagActualVerticalWitness v γ L (evaluateFramed v H)=
      projectedDiagonalNonrootComparison H v γ L-
        rawRootPairCombination H γ L v := by
  rw [rawVerticalLeading_sub_offdiagActualVerticalWitness H v hγ hH hcal L hm,
    horizontalRawMPError_eq_nonroot_sub_rootPair H v γ hH hcal L hm]
  unfold projectedDiagonalNonrootComparison
  abel

/-- At the true long cap T the actual witness still uses T-2. This is a
natural-number reindexing, not a change to the inverse polynomial cutoff. -/
theorem rawVerticalLeading_sub_actualWitness_padded_eq_nonroot_sub_rootPair
    (H : FramedCombination) (v : Fin m  →  Fin d  →  ℝ) {γ : ℝ}
    (hγ : γ  ≠  1) (hH : H ∈ horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (T : ℕ) (hT : 2  ≤  T)
    (hm : ∀ τ ∈ H.support,τ.squares+T  ≤  m) :
    rawVerticalLeading v γ T H-
        offdiagActualVerticalWitness v γ (T-2) (evaluateFramed v H)=
      projectedDiagonalNonrootComparison H v γ (T-2)-
        rawRootPairCombination H γ (T-2) v := by
  have hcap : T-2+2=T := by omega
  have hrows : ∀ τ ∈ H.support,τ.squares+(T-2+2)  ≤  m := by
    simpa only [hcap] using hm
  simpa only [hcap] using
    rawVerticalLeading_sub_actualWitness_eq_nonroot_sub_rootPair
      H v hγ hH hcal (T-2) hrows

end EllipsoidFitting.Graph.HorizontalMPEvolution

end
