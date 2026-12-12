import graph.vertical.actual.fresh_primitive
import graph.vertical.root.single
import graph.vertical.initial.derivative.source_moment

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  CompressedLiftGram HorizontalMPEvolution VerticalLongFiniteCoefficients WrapTelescope
variable {d m : ℕ}

noncomputable def initialDerivativeBranchPolynomial (H : FramedCombination) (r : Fin m) : SamplePoly d m :=
  (d : ℝ)⁻¹ • sourceSingleDerivativeRow r (framedPolynomial d m H)-
    ((d : ℝ)⁻¹)^2 • sourceDoubleDerivativeRow r (framedPolynomial d m H)

noncomputable def initialDerivativeMatrixPolynomial (H : FramedCombination) : PolyMat (Fin m×Fin d) d :=
  fun a b=>if a=b then 0 else -∑r : Fin m,
    MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*initialDerivativeBranchPolynomial H r

noncomputable def rootSingleCombinedInitialPolynomial (H : FramedCombination) : PolyMat (Fin m×Fin d) d :=
  fun a b=>∑τ∈H.support,H τ • rootSingleInitialPolynomial τ a b

theorem initialDerivativeMatrixPolynomial_eval (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (initialDerivativeMatrixPolynomial H)=sourceDerivativeInitial H v := by
  have hc (r : Fin m) : sourceDerivativeInitialCoordinates H v r=
      -MvPolynomial.eval (fun rc=>v rc.1 rc.2) (initialDerivativeBranchPolynomial H r) := by
    have hz:=horizontalSource_mixed_boundary_hessian_zero H hH (d:=d) (m:=m) r
    have hp:=initialDerivativeCoordinatesPolynomial_eq_sourceSingle
      (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r hz
    rw [sourceDerivativeInitialCoordinates_eq_creation_eval H hH v r,hp]
    simp only [initialDerivativeBranchPolynomial,hz,smul_zero,sub_zero]
  rw [sourceDerivativeInitial_eq_offdiagLift,offdiagLift_eq_sum]
  apply Matrix.ext
  intro a b
  by_cases hab : a=b
  · simp only [evalPolyMatrix_apply,initialDerivativeMatrixPolynomial,map_zero,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,offdiagFeature,offdiagProjection_apply,
      SeedAlgebra.seedOffDiag,ite_eq_left hab,mul_zero,Finset.sum_const_zero]
  · simp only [evalPolyMatrix_apply,initialDerivativeMatrixPolynomial,map_neg,
      map_sum,map_mul,MvPolynomial.eval_X,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,ite_eq_right hab,vecMulVec_apply,hc]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring

theorem rootSingleCombinedInitialPolynomial_eval (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (rootSingleCombinedInitialPolynomial H)=rootSingleCombinedInitial H v := by
  apply Matrix.ext
  intro a b
  simp only [evalPolyMatrix_apply,rootSingleCombinedInitialPolynomial,map_sum,MvPolynomial.smul_eval,
    rootSingleInitialPolynomial_eval,rootSingleCombinedInitial,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

/-- The input offdiagonal gate is retained: the receiver can read diagonal
inputs, while the actual initial matrix has zero diagonal. -/
theorem expectation_initialDerivativeMatrixPolynomial_mul (H : FramedCombination)
    (hH : H∈horizontalSpace) (a b : Fin d) (Q : SamplePoly d m) :
    expectation d m (initialDerivativeMatrixPolynomial H a b*Q)=
      if a=b then 0 else -((d : ℝ)⁻¹)^2*∑r : Fin m,∑u : Fin d,∑w : Fin d,
        expectation d m (
          MvPolynomial.pderiv (r,w) (framedPolynomial d m H u w)*
            MvPolynomial.pderiv (r,u) (MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*Q)+
          MvPolynomial.pderiv (r,u) (framedPolynomial d m H u w)*
            MvPolynomial.pderiv (r,w) (MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*Q)) := by
  by_cases hab : a=b
  · simp only [initialDerivativeMatrixPolynomial,ite_eq_left hab,zero_mul,map_zero]
  · simp only [initialDerivativeMatrixPolynomial,ite_eq_right hab,neg_mul,map_neg,Finset.sum_mul,map_sum]
    have he (r : Fin m) :
        (MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*initialDerivativeBranchPolynomial H r)*Q=
          initialDerivativeBranchPolynomial H r*(MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*Q) := by ring
    simp_rw [he,initialDerivativeBranchPolynomial,expectation_horizontalSource_derivative_branch H hH]
    rw [←Finset.mul_sum]

/-- Explicit full-test derivative Ward for the canonical actual receiver. -/
noncomputable def initialDerivativeReceiverWard (H : FramedCombination) (p : ℝ[X])
    (ij : Fin d×Fin d) (Q : SamplePoly d m) : ℝ :=
  ∑ab : Fin d×Fin d,if ab.1=ab.2 then 0 else -((d : ℝ)⁻¹)^2*
    ∑r : Fin m,∑u : Fin d,∑w : Fin d,expectation d m (
      MvPolynomial.pderiv (r,w) (framedPolynomial d m H u w)*
        MvPolynomial.pderiv (r,u) (MvPolynomial.X (r,ab.1)*MvPolynomial.X (r,ab.2)*
          (actualConstraintReceiverPolynomial p ij ab*Q))+
      MvPolynomial.pderiv (r,u) (framedPolynomial d m H u w)*
        MvPolynomial.pderiv (r,w) (MvPolynomial.X (r,ab.1)*MvPolynomial.X (r,ab.2)*
          (actualConstraintReceiverPolynomial p ij ab*Q)))

/-- Explicit original-label root Ward. The receiver, outer coordinates
and every moment copy remain inside the two fresh-mark derivatives. -/
noncomputable def initialRootReceiverWard (H : FramedCombination) (p : ℝ[X])
    (ij : Fin d×Fin d) (Q : SamplePoly d m) : ℝ :=
  ∑ab : Fin d×Fin d,∑τ∈H.support,H τ*(if ab.1=ab.2 then 0 else (d : ℝ)⁻¹^3*
    ∑S : Fin (τ.squares+1) ↪ Fin m,∑C : Fin (τ.interior+4) ↪ Fin d,
      (expectation d m (rootSingleBasePolynomial τ S C*
        MvPolynomial.pderiv (S 0,C 0) (MvPolynomial.pderiv (S 0,C 0)
          (MvPolynomial.X (S 0,ab.1)*MvPolynomial.X (S 0,ab.2)*
            (actualConstraintReceiverPolynomial p ij ab*Q))))+
       expectation d m (rootSingleBasePolynomial τ S C*
        MvPolynomial.pderiv (S 0,C 1) (MvPolynomial.pderiv (S 0,C 1)
          (MvPolynomial.X (S 0,ab.1)*MvPolynomial.X (S 0,ab.2)*
            (actualConstraintReceiverPolynomial p ij ab*Q))))))

theorem integral_actual_initialDerivative_response_mul_test (H : FramedCombination)
    (hH : H∈horizontalSpace) (p : ℝ[X]) (ij : Fin d×Fin d) (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ,aeval (offdiagLiftConstraint v) p (sourceDerivativeInitial H v) ij.1 ij.2*
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      initialDerivativeReceiverWard H p ij Q := by
  have hh:=integral_actual_constraint_response_mul_test p (initialDerivativeMatrixPolynomial H) ij Q
  simp only [initialDerivativeMatrixPolynomial_eval H hH] at hh
  rw [hh]
  simp only [expectation_initialDerivativeMatrixPolynomial_mul H hH,initialDerivativeReceiverWard]

theorem integral_actual_initialRoot_response_mul_test (H : FramedCombination)
    (p : ℝ[X]) (ij : Fin d×Fin d) (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ,aeval (offdiagLiftConstraint v) p (rootSingleCombinedInitial H v) ij.1 ij.2*
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      initialRootReceiverWard H p ij Q := by
  have hh:=integral_actual_constraint_response_mul_test p (rootSingleCombinedInitialPolynomial H) ij Q
  simp only [rootSingleCombinedInitialPolynomial_eval] at hh
  rw [hh]
  simp only [rootSingleCombinedInitialPolynomial,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,
    smul_eq_mul,expectation_rootSingleInitialPolynomial_mul,initialRootReceiverWard]

private theorem actual_receiver_test_integrable (p : ℝ[X]) (K : PolyMat (Fin m×Fin d) d)
    (ij : Fin d×Fin d) (Q : SamplePoly d m) :
    Integrable (fun v : Fin m → Fin d → ℝ=>
      aeval (offdiagLiftConstraint v) p (evalPolyMatrix (fun rc=>v rc.1 rc.2) K) ij.1 ij.2*
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q) (gaussianSample d m) := by
  apply IsPolyFn.integrable
  refine ⟨aeval offdiagConstraintPoly p K ij.1 ij.2*Q,?_⟩
  intro v
  rw [map_mul]
  exact congrArg (fun x : ℝ=>x*MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q)
    (congrArg (fun M : Mat d=>M ij.1 ij.2) (eval_offdiagConstraintPoly_aeval p K v)).symm

/-- The actual finite-cutoff joint initial Ward retains its common full
prefix and the separate terminal derivative mode at the literal cutoff. -/
theorem integral_actual_initialJoint_prefix_mul_test (H : FramedCombination)
    (hH : H∈horizontalSpace) (γ : ℝ) (L : ℕ) (ij : Fin d×Fin d) (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ,
      (sourceDerivativeInitialRawResponse H v γ (L+2)+rootSingleCombinedInitialPrefix H v γ L) ij.1 ij.2*
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      initialDerivativeReceiverWard H (rawPrimitivePrefixPolynomial γ (L+1)) ij Q+
      initialRootReceiverWard H (rawPrimitivePrefixPolynomial γ (L+1)) ij Q+
      initialDerivativeReceiverWard H (rawMPPrimitivePolynomial γ (L+2)) ij Q := by
  have hi (p : ℝ[X]) : Integrable (fun v : Fin m → Fin d → ℝ=>
      aeval (offdiagLiftConstraint v) p (sourceDerivativeInitial H v) ij.1 ij.2*
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q) (gaussianSample d m) := by
    simpa only [initialDerivativeMatrixPolynomial_eval H hH] using
      actual_receiver_test_integrable p (initialDerivativeMatrixPolynomial H) ij Q
  have hr (p : ℝ[X]) : Integrable (fun v : Fin m → Fin d → ℝ=>
      aeval (offdiagLiftConstraint v) p (rootSingleCombinedInitial H v) ij.1 ij.2*
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q) (gaussianSample d m) := by
    simpa only [rootSingleCombinedInitialPolynomial_eval] using
      actual_receiver_test_integrable p (rootSingleCombinedInitialPolynomial H) ij Q
  let p:=rawPrimitivePrefixPolynomial γ (L+1)
  let t:=rawMPPrimitivePolynomial γ (L+2)
  let f : (Fin m → Fin d → ℝ) → ℝ:=fun v=>
    aeval (offdiagLiftConstraint v) p (sourceDerivativeInitial H v) ij.1 ij.2*
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q
  let g : (Fin m → Fin d → ℝ) → ℝ:=fun v=>
    aeval (offdiagLiftConstraint v) p (rootSingleCombinedInitial H v) ij.1 ij.2*
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q
  let h : (Fin m → Fin d → ℝ) → ℝ:=fun v=>
    aeval (offdiagLiftConstraint v) t (sourceDerivativeInitial H v) ij.1 ij.2*
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q
  have he : (fun v : Fin m → Fin d → ℝ=>
      (sourceDerivativeInitialRawResponse H v γ (L+2)+rootSingleCombinedInitialPrefix H v γ L) ij.1 ij.2*
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q)=(fun v=>(f v+g v)+h v) := by
    funext v
    rw [initialJointPrefixAlignment]
    simp only [map_add,Matrix.add_apply,add_mul]
    rfl
  have hif : Integrable f (gaussianSample d m):=hi p
  have hig : Integrable g (gaussianSample d m):=hr p
  have hih : Integrable h (gaussianSample d m):=hi t
  rw [he,integral_add (f:=fun v=>f v+g v) (g:=h) (hif.add hig) hih,
    integral_add (f:=f) (g:=g) hif hig]
  dsimp only [f,g,h,p,t]
  rw [integral_actual_initialDerivative_response_mul_test H hH,
    integral_actual_initialRoot_response_mul_test,
    integral_actual_initialDerivative_response_mul_test H hH]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP
