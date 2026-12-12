import graph.vertical.fresh.coordinate
import graph.horizontal.mp_signed_graph_telescope
import graph.vertical.gaussian.gradient_smoothing
import graph.vertical.other.collision

/-!
# Fresh primitive

This module collects the following parts, each in its own section:

- `constraint_receiver`
- `fresh_response_ward`
- `fresh_primitive`
-/

/-! ## `constraint_receiver` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy CompressedLiftGram HorizontalMPEvolution WrapTelescope
variable {d m : ℕ}

private theorem offdiagConstraintPoly_polynomial_smul (P : SamplePoly d m)
    (K : PolyMat (Fin m×Fin d) d) :
    offdiagConstraintPoly (P • K)=P • offdiagConstraintPoly K := by
  apply Matrix.ext
  intro i j
  change (if i=j then 0 else ∑r : Fin m,plainRootRow r i j (P • K))=
    P • (if i=j then 0 else ∑r : Fin m,plainRootRow r i j K)
  by_cases hij : i=j
  · simp only [ite_eq_left hij,smul_zero]
  · simp only [ite_eq_right hij,plainRootRow,sourceConstraintRow,
      LinearMap.coe_mk,AddHom.coe_mk,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring!

private theorem offdiagConstraintPoly_pow_polynomial_smul (n : ℕ) (P : SamplePoly d m)
    (K : PolyMat (Fin m×Fin d) d) :
    (offdiagConstraintPoly^n) (P • K)=P • (offdiagConstraintPoly^n) K := by
  induction n with
  | zero => simp only [pow_zero,Module.End.one_apply]
  | succ n ih =>
    simp only [pow_succ',Module.End.mul_apply,ih,offdiagConstraintPoly_polynomial_smul]

private theorem offdiagConstraintPoly_aeval_polynomial_smul (p : ℝ[X]) (P : SamplePoly d m)
    (K : PolyMat (Fin m×Fin d) d) :
    aeval offdiagConstraintPoly p (P • K)=P • aeval offdiagConstraintPoly p K := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add,LinearMap.add_apply,ihp,ihq,smul_add]
  | monomial n c =>
    simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      LinearMap.smul_apply,offdiagConstraintPoly_pow_polynomial_smul]
    exact smul_comm c P _

private theorem eval_offdiagConstraintPoly_pow (n : ℕ)
    (K : PolyMat (Fin m×Fin d) d) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) ((offdiagConstraintPoly^n) K)=
      ((offdiagLiftConstraint v)^n) (evalPolyMatrix (fun rc=>v rc.1 rc.2) K) := by
  induction n with
  | zero => simp only [pow_zero,Module.End.one_apply]
  | succ n ih =>
    simp only [pow_succ',Module.End.mul_apply,offdiagConstraintPoly_eval,ih]

theorem eval_offdiagConstraintPoly_aeval (p : ℝ[X])
    (K : PolyMat (Fin m×Fin d) d) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (aeval offdiagConstraintPoly p K)=
      aeval (offdiagLiftConstraint v) p (evalPolyMatrix (fun rc=>v rc.1 rc.2) K) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add,LinearMap.add_apply,ihp,ihq]
  | monomial n c =>
    simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      LinearMap.smul_apply,map_smul,eval_offdiagConstraintPoly_pow]

/-- The canonical actual receiver for the original physical constraint
operator. This includes the polynomial's constant mode. -/
noncomputable def actualConstraintReceiverPolynomial (p : ℝ[X])
    (ij ab : Fin d×Fin d) : SamplePoly d m :=
  aeval offdiagConstraintPoly p (Matrix.single ab.1 ab.2 1) ij.1 ij.2

private theorem matrix_eq_entry_polynomial_sum (K : PolyMat (Fin m×Fin d) d) :
    K=∑ab : Fin d×Fin d,K ab.1 ab.2 • Matrix.single ab.1 ab.2 1 := by
  apply Matrix.ext
  intro i j
  simp only [Fintype.sum_prod_type,Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply,smul_eq_mul]
  simp only [mul_ite,mul_one,mul_zero,ite_and]
  simp

/-- The literal response is decomposed before any Gaussian transfer or
absolute value. Every receiver is the same full q-polynomial operator. -/
theorem offdiagConstraintPoly_aeval_eq_receivers (p : ℝ[X])
    (K : PolyMat (Fin m×Fin d) d) (ij : Fin d×Fin d) :
    aeval offdiagConstraintPoly p K ij.1 ij.2=
      ∑ab : Fin d×Fin d,actualConstraintReceiverPolynomial (d:=d) (m:=m) p ij ab*K ab.1 ab.2 := by
  conv_lhs => rw [matrix_eq_entry_polynomial_sum K,map_sum]
  simp only [offdiagConstraintPoly_aeval_polynomial_smul,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,actualConstraintReceiverPolynomial]
  apply Finset.sum_congr rfl
  intro ab _
  rw [mul_comm]

/-- The receiver is the canonical polynomial for the actual evaluated
constraint response, including its constant mode. -/
theorem actual_constraint_response_eq_receiver_eval (p : ℝ[X])
    (K : PolyMat (Fin m×Fin d) d) (ij : Fin d×Fin d) (v : Fin m → Fin d → ℝ) :
    aeval (offdiagLiftConstraint v) p (evalPolyMatrix (fun rc=>v rc.1 rc.2) K) ij.1 ij.2=
      ∑ab : Fin d×Fin d,MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (actualConstraintReceiverPolynomial p ij ab*K ab.1 ab.2) := by
  rw [←eval_offdiagConstraintPoly_aeval]
  change MvPolynomial.eval (fun rc : Fin m×Fin d=>v rc.1 rc.2)
    (aeval offdiagConstraintPoly p K ij.1 ij.2)=_
  rw [offdiagConstraintPoly_aeval_eq_receivers,map_sum]

/-- The full actual response is moved into a polynomial test before any
Gaussian Ward transfer; every derivative may hit this same receiver. -/
theorem integral_actual_constraint_response_mul_test (p : ℝ[X])
    (K : PolyMat (Fin m×Fin d) d) (ij : Fin d×Fin d) (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ,
      aeval (offdiagLiftConstraint v) p (evalPolyMatrix (fun rc=>v rc.1 rc.2) K) ij.1 ij.2*
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      ∑ab : Fin d×Fin d,expectation d m
        (K ab.1 ab.2*(actualConstraintReceiverPolynomial p ij ab*Q)) := by
  simp_rw [actual_constraint_response_eq_receiver_eval,Finset.sum_mul]
  have hi (ab : Fin d×Fin d) (_hab : ab∈(Finset.univ : Finset (Fin d×Fin d))) :
      Integrable (fun v : Fin m → Fin d → ℝ=>
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) (actualConstraintReceiverPolynomial p ij ab*K ab.1 ab.2)*
          MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q) (gaussianSample d m) := by
    apply IsPolyFn.integrable
    exact ⟨actualConstraintReceiverPolynomial p ij ab*K ab.1 ab.2*Q,fun v=>
      (map_mul (MvPolynomial.eval (fun rc : Fin m×Fin d=>v rc.1 rc.2))
        (actualConstraintReceiverPolynomial p ij ab*K ab.1 ab.2) Q).symm⟩
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro ab _
  change (∫v : Fin m → Fin d → ℝ,_ ∂gaussianSample d m)=
    ∫v : Fin m → Fin d → ℝ,_ ∂gaussianSample d m
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [map_mul]
  ring!

/-- Exact polynomial tests for a finite raw primitive acting on the actual
fresh-coordinate collision. The source and test may be sample-dependent. -/
theorem actual_fresh_raw_receiver_polynomial (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns)
    (γ : ℝ) (N : ℕ) (ij : Fin d×Fin d) (v : Fin m → Fin d → ℝ) :
    aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ N)
        (SeedFirstWrapContractions.freshSampleCoordinateCollision τ v) ij.1 ij.2=
      ∑ab : Fin d×Fin d,MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (actualConstraintReceiverPolynomial (rawMPPrimitivePolynomial γ N) ij ab*
          freshCoordinateCollisionPolynomial (τ.toShape.matrixPolynomial d m) ab.1 ab.2) := by
  rw [←freshCoordinateCollisionPolynomial_eval_source τ hrow hcol v,
    ←eval_offdiagConstraintPoly_aeval]
  change MvPolynomial.eval (fun rc : Fin m×Fin d=>v rc.1 rc.2)
    (aeval offdiagConstraintPoly (rawMPPrimitivePolynomial γ N)
      (freshCoordinateCollisionPolynomial (τ.toShape.matrixPolynomial d m)) ij.1 ij.2)=_
  rw [offdiagConstraintPoly_aeval_eq_receivers,map_sum]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `fresh_response_ward` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy ProperRecursion OriginalEstimatesProof SeedFirstWrapContractions
  WrapTelescope HorizontalMPEvolution
variable {d m : ℕ}

/-- Exact finite-response Ward operator. The receiver and the full test
stay together inside the gate adjoint, including both endpoint factors,
the coordinate intersection and the row/coordinate overlap. -/
noncomputable def actualFreshResponseWard (p : ℝ[X])
    (K : PolyMat (Fin m×Fin d) d) (ij : Fin d×Fin d) (Q : SamplePoly d m) : ℝ :=
  ∑ab : Fin d×Fin d,if ab.1=ab.2 then 0 else
    ∑r : Fin m,∑u : Fin d,∑v : Fin d,
      expectation d m (K u v*freshCoordinateGateAdjoint r ab.1 ab.2
        (MvPolynomial.X (r,ab.1)*MvPolynomial.X (r,ab.2)*
          MvPolynomial.X (r,u)*MvPolynomial.X (r,v)*
          (actualConstraintReceiverPolynomial p ij ab*Q)))

theorem expectation_actualFresh_response_ward (p : ℝ[X])
    (K : PolyMat (Fin m×Fin d) d) (ij : Fin d×Fin d) (Q : SamplePoly d m) :
    expectation d m (aeval offdiagConstraintPoly p
      (freshCoordinateCollisionPolynomial K) ij.1 ij.2*Q)=
      actualFreshResponseWard p K ij Q := by
  rw [offdiagConstraintPoly_aeval_eq_receivers]
  simp only [Finset.sum_mul,map_sum,actualFreshResponseWard]
  apply Finset.sum_congr rfl
  intro ab _
  have he : (actualConstraintReceiverPolynomial p ij ab*
      freshCoordinateCollisionPolynomial K ab.1 ab.2)*Q=
      freshCoordinateCollisionPolynomial K ab.1 ab.2*
        (actualConstraintReceiverPolynomial p ij ab*Q) := by ring!
  rw [he]
  by_cases hab : ab.1=ab.2
  · simp only [hab,freshCoordinateCollisionPolynomial_apply,ite_true,zero_mul,map_zero]
  · rw [ite_eq_right hab]
    exact expectation_freshCoordinateCollisionPolynomial_mul K ab.1 ab.2 hab _

/-- The same signed source polynomial is retained in the Ward side of the
actual finite polynomial response. No independent-source replacement occurs. -/
theorem integral_signedFresh_response_mul_test
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns)
    (p : ℝ[X]) (ij : Fin d×Fin d) (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ,
      aeval (offdiagLiftConstraint v) p
        (∑τ∈H.support,H τ • freshSampleCoordinateCollision τ v) ij.1 ij.2*
          MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      actualFreshResponseWard p (framedPolynomial d m H) ij Q := by
  have he (v : Fin m → Fin d → ℝ) :
      evalPolyMatrix (fun rc=>v rc.1 rc.2)
        (freshCoordinateCollisionPolynomial (framedPolynomial d m H))=
          ∑τ∈H.support,H τ • freshSampleCoordinateCollision τ v :=
    freshCoordinateCollisionPolynomial_eval_framedPolynomial H hrow hcol v
  calc
    _=expectation d m (aeval offdiagConstraintPoly p
        (freshCoordinateCollisionPolynomial (framedPolynomial d m H)) ij.1 ij.2*Q) := by
      simp only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_mul]
      apply integral_congr_ae
      filter_upwards [] with v
      have hh := congrArg (fun M : Mat d=>M ij.1 ij.2)
        (eval_offdiagConstraintPoly_aeval p
          (freshCoordinateCollisionPolynomial (framedPolynomial d m H)) v)
      rw [he v] at hh
      rw [←hh]
      rfl
    _=_ := expectation_actualFresh_response_ward p _ ij Q

/-- A literal raw primitive cutoff has precisely this full-test Ward
identity. Its constant mode and finite endpoint multipliers are kept. -/
theorem integral_signedFresh_rawPrimitive_mul_test
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns)
    (γ : ℝ) (N : ℕ) (ij : Fin d×Fin d) (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ,
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ N)
        (∑τ∈H.support,H τ • freshSampleCoordinateCollision τ v) ij.1 ij.2*
          MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      actualFreshResponseWard (rawMPPrimitivePolynomial γ N) (framedPolynomial d m H) ij Q :=
  integral_signedFresh_response_mul_test H hrow hcol _ ij Q

/-- The open other-fresh branch is kept together with its literal two
boundary records. In particular their finite leading coefficient is not
absorbed into the already controlled pair remainder. -/
theorem integral_signedOtherFresh_with_boundary_terms_mul_test
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns)
    (p : ℝ[X]) (ij : Fin d×Fin d) (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ,
      aeval (offdiagLiftConstraint v) p
        (∑τ∈H.support,H τ •
          (FreshBoundaryPairContractions.otherFreshCoordinateCollision τ v+
            (((m-τ.squares : ℕ) : ℝ)/(d : ℝ)^2) • (τ.toShape.matrix v+(τ.toShape.matrix v)ᵀ)+
            FreshBoundaryPairContractions.boundaryPairRemainder τ v)) ij.1 ij.2*
          MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      actualFreshResponseWard p (framedPolynomial d m H) ij Q := by
  have he (v : Fin m → Fin d → ℝ) :
      (∑τ∈H.support,H τ •
        (FreshBoundaryPairContractions.otherFreshCoordinateCollision τ v+
          (((m-τ.squares : ℕ) : ℝ)/(d : ℝ)^2) • (τ.toShape.matrix v+(τ.toShape.matrix v)ᵀ)+
          FreshBoundaryPairContractions.boundaryPairRemainder τ v))=
        ∑τ∈H.support,H τ • freshSampleCoordinateCollision τ v := by
    apply Finset.sum_congr rfl
    intro τ _
    congr 1
    rw [FreshBoundaryPairContractions.freshCoordinateCollision_eq_pair_add_other,
      FreshBoundaryPairContractions.boundaryPairCollision_eq]
    abel
  simp_rw [he]
  exact integral_signedFresh_response_mul_test H hrow hcol p ij Q

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `fresh_primitive` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy ProperRecursion OriginalEstimatesProof SeedFirstWrapContractions
  WrapTelescope HorizontalMPEvolution FreshBoundaryCovariance VerticalRepeatedRowSplit
  MPForcedRecurrence VerticalLongNormalOccupied VerticalLongFiniteCoefficients
variable {d m : ℕ}

/-- The actual full fresh-coordinate sector, including both boundary pair
records and every other old-coordinate hit. -/
noncomputable def actualFreshCoordinateRawResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  rawPrimitiveConvolution v γ (forcingPrimitive
    (boundaryInitialOf H (fun τ=>freshSampleCoordinateCollision τ v))
    (boundaryForcingOf H (fun τ=>freshSampleCoordinateCollision τ v))) T

/-- Original signed source polynomials drive exactly the same primitive.
The finite root-return coefficient is retained on every actual stem. -/
noncomputable def actualFreshSourceForcingPolynomial (H : FramedCombination)
    (n : ℕ) : PolyMat (Fin m×Fin d) d :=
  -(∑τ∈H.support,H τ •
    (rootPairCoefficient (FramedShape.stem n τ) d •
      (FramedShape.stem n τ).toShape.matrixPolynomial d m+
      (FramedShape.stem n τ).wrap.toShape.matrixPolynomial d m))

noncomputable def actualFreshSourcePrimitivePolynomial (H : FramedCombination)
    (n : ℕ) : PolyMat (Fin m×Fin d) d :=
  forcingPrimitive (-framedPolynomial d m H) (actualFreshSourceForcingPolynomial H) n

private theorem stem_shift_actual_fresh (τ : FramedShape) (n : ℕ) :
    FramedShape.stem (n+1) τ=FramedShape.stem n τ.wrap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (FramedShape.stem (n+1) τ).wrap=(FramedShape.stem n τ.wrap).wrap
    rw [ih]

private theorem eval_actualFreshSourceForcing
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns) (v : Fin m → Fin d → ℝ) (n : ℕ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (freshCoordinateCollisionPolynomial (actualFreshSourceForcingPolynomial (d:=d) (m:=m) H n))=
      boundaryForcingOf H (fun τ=>freshSampleCoordinateCollision τ v) n := by
  have he : evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (freshCoordinateCollisionPolynomial (actualFreshSourceForcingPolynomial (d:=d) (m:=m) H n))=
      -(∑τ∈H.support,H τ •
        (rootPairCoefficient (FramedShape.stem n τ) d • freshSampleCoordinateCollision (FramedShape.stem n τ) v+
          freshSampleCoordinateCollision (FramedShape.stem n τ).wrap v)) := by
    simp only [actualFreshSourceForcingPolynomial,map_neg,map_sum,map_smul,map_add]
    congr 1
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [freshCoordinateCollisionPolynomial_eval_source _
      (FramedShape.stem_degreeFourRows n (hrow τ hτ))
      (FramedShape.stem_regularColumns n (hcol τ hτ)) v,
      freshCoordinateCollisionPolynomial_eval_source _
        (FramedShape.wrap_degreeFourRows (FramedShape.stem_degreeFourRows n (hrow τ hτ)))
        (FramedShape.wrap_regularColumns (FramedShape.stem_regularColumns n (hcol τ hτ))) v]
  rw [he]
  cases n with
  | zero => rfl
  | succ n => simp only [stem_shift_actual_fresh,boundaryForcingOf]

/-- The polynomial primitive evaluates to the literal fresh initial/later
primitive, not merely to a difference with that same name. -/
theorem eval_actualFreshSourcePrimitive
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns) (v : Fin m → Fin d → ℝ) (n : ℕ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (freshCoordinateCollisionPolynomial (actualFreshSourcePrimitivePolynomial (d:=d) (m:=m) H n))=
      forcingPrimitive (boundaryInitialOf H (fun τ=>freshSampleCoordinateCollision τ v))
        (boundaryForcingOf H (fun τ=>freshSampleCoordinateCollision τ v)) n := by
  induction n with
  | zero =>
    simp only [actualFreshSourcePrimitivePolynomial,forcingPrimitive_zero,map_neg,
      freshCoordinateCollisionPolynomial_eval_framedPolynomial H hrow hcol,boundaryInitialOf]
  | succ n ih =>
    change evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (freshCoordinateCollisionPolynomial
        (actualFreshSourceForcingPolynomial H n-actualFreshSourcePrimitivePolynomial H n))=_
    rw [map_sub,map_sub,eval_actualFreshSourceForcing H hrow hcol v n,ih,forcingPrimitive_succ]

/-- The full cutoff convolution has the original alternating signs,
primitive and endpoint q-polynomials, all on the actual source family. -/
theorem actualFreshCoordinateRawResponse_eq_polynomial_primitive
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    actualFreshCoordinateRawResponse H v γ T=
      ∑j∈Finset.range (T+1),(-1 : ℝ)^j •
        evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (aeval offdiagConstraintPoly (rawMPPrimitivePolynomial γ (T-j))
            (freshCoordinateCollisionPolynomial (actualFreshSourcePrimitivePolynomial H j))) := by
  unfold actualFreshCoordinateRawResponse rawPrimitiveConvolution
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_offdiagConstraintPoly_aeval,eval_actualFreshSourcePrimitive H hrow hcol v j]

/-- Exact signed full-test Ward identity for the complete actual fresh
forcing convolution at its stated cutoff. -/
theorem integral_actualFreshCoordinateRawResponse_mul_test
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns)
    (γ : ℝ) (T : ℕ) (ij : Fin d×Fin d) (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ,actualFreshCoordinateRawResponse H v γ T ij.1 ij.2*
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      ∑j∈Finset.range (T+1),(-1 : ℝ)^j*
        actualFreshResponseWard (rawMPPrimitivePolynomial γ (T-j))
          (actualFreshSourcePrimitivePolynomial H j) ij Q := by
  simp_rw [actualFreshCoordinateRawResponse_eq_polynomial_primitive H hrow hcol,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  have hi (j : ℕ) (_hj : j∈Finset.range (T+1)) :
      Integrable (fun v : Fin m → Fin d → ℝ=>(-1 : ℝ)^j*
        evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (aeval offdiagConstraintPoly (rawMPPrimitivePolynomial γ (T-j))
            (freshCoordinateCollisionPolynomial (actualFreshSourcePrimitivePolynomial H j))) ij.1 ij.2*
              MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q) (gaussianSample d m) := by
    apply IsPolyFn.integrable
    refine ⟨(-1 : ℝ)^j •
      (aeval offdiagConstraintPoly (rawMPPrimitivePolynomial γ (T-j))
        (freshCoordinateCollisionPolynomial (actualFreshSourcePrimitivePolynomial H j)) ij.1 ij.2*Q),?_⟩
    intro v
    simp only [MvPolynomial.smul_eval,map_mul,evalPolyMatrix_apply]
    ring!
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (fun v : Fin m → Fin d → ℝ=>(-1 : ℝ)^j*
      evalPolyMatrix (fun rc=>v rc.1 rc.2)
        (aeval offdiagConstraintPoly (rawMPPrimitivePolynomial γ (T-j))
          (freshCoordinateCollisionPolynomial (actualFreshSourcePrimitivePolynomial H j))) ij.1 ij.2*
            MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q)=
    fun v=>(-1 : ℝ)^j*(evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (aeval offdiagConstraintPoly (rawMPPrimitivePolynomial γ (T-j))
        (freshCoordinateCollisionPolynomial (actualFreshSourcePrimitivePolynomial H j))) ij.1 ij.2*
          MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q) by funext v; ring!,integral_const_mul]
  congr 1
  simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_mul,evalPolyMatrix_apply] using
    expectation_actualFresh_response_ward (rawMPPrimitivePolynomial γ (T-j))
      (actualFreshSourcePrimitivePolynomial H j) ij Q

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
