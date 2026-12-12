import graph.vertical.angular.matrix_insertion

/-!
# Leverage decomposition

This module collects the following parts, each in its own section:

- `gram_quadratic_variation`
- `insertion_source`
- `leverage_decomposition`
-/

/-! ## `gram_quadratic_variation` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram GramRankOne
variable {d m : ℕ}

 theorem angularDerivative_offdiagGram (a b : Fin d) (r s : Fin m) :
    angularDerivative a b (offdiagGramPolynomial d m r s)=
      2*(coordinateProductPolynomial r a b*squareDifferencePolynomial s a b+
        squareDifferencePolynomial r a b*coordinateProductPolynomial s a b) := by
  rw [offdiagGramPolynomial_eq_inner_sq_sub_diagonal]
  simp only [map_sub,Derivation.leibniz_pow,angularDerivative_innerProduct,smul_zero,
    zero_sub,angularDerivative_diagonalGram]
  ring

noncomputable def angularOffdiagColumn (v : Fin m → Fin d → ℝ) (a b : Fin d) : Fin m → ℝ :=
  fun r=>v r a*v r b

noncomputable def angularDiagonalDifference (v : Fin m → Fin d → ℝ) (a b : Fin d) : Fin m → ℝ :=
  fun r=>(v r a)^2-(v r b)^2

noncomputable def angularGramDirection (v : Fin m → Fin d → ℝ) (a b : Fin d) : Mat m :=
  evalPolyMatrix (fun rc=>v rc.1 rc.2) (angularPolyMatrix a b (offdiagGramPolynomial d m))

 theorem angularGramDirection_rank_two (v : Fin m → Fin d → ℝ) (a b : Fin d) :
    angularGramDirection v a b=
      (2 : ℝ) • (vecMulVec (angularOffdiagColumn v a b) (angularDiagonalDifference v a b)+
        vecMulVec (angularDiagonalDifference v a b) (angularOffdiagColumn v a b)) := by
  apply Matrix.ext
  intro r s
  change MvPolynomial.eval (fun rc=>v rc.1 rc.2)
    (angularDerivative a b (offdiagGramPolynomial d m r s))=_
  rw [angularDerivative_offdiagGram]
  simp only [map_mul,map_add,map_ofNat,squareDifferencePolynomial,map_sub,
    squareCoordinatePolynomial,map_pow,MvPolynomial.eval_X,Matrix.smul_apply,Matrix.add_apply,
    vecMulVec_apply,smul_eq_mul,angularOffdiagColumn,angularDiagonalDifference]
  by_cases hab : a=b
  · subst b
    simp only [sub_self,mul_zero,zero_mul,add_zero]
  · simp only [coordinateProductPolynomial,ite_eq_right hab,map_mul,MvPolynomial.eval_X]

 theorem rankOne_sandwich (u v w x : Fin m → ℝ) (B : Mat m) :
    vecMulVec u v*B*vecMulVec w x=(v ⬝ᵥ (B*ᵥw)) • vecMulVec u x := by
  rw [Matrix.mul_assoc,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul]

/-- Exact four-term Hessian split. The diagonal-diagonal third term is the
only candidate order-d contribution; cross terms remain explicit. -/
 theorem angularGramDirection_sandwich (v : Fin m → Fin d → ℝ) (a b : Fin d) (B : Mat m) :
    angularGramDirection v a b*B*angularGramDirection v a b=
      (4 : ℝ) •
        (((angularDiagonalDifference v a b) ⬝ᵥ (B*ᵥangularOffdiagColumn v a b)) •
            vecMulVec (angularOffdiagColumn v a b) (angularDiagonalDifference v a b)+
         ((angularDiagonalDifference v a b) ⬝ᵥ (B*ᵥangularDiagonalDifference v a b)) •
            vecMulVec (angularOffdiagColumn v a b) (angularOffdiagColumn v a b)+
         ((angularOffdiagColumn v a b) ⬝ᵥ (B*ᵥangularOffdiagColumn v a b)) •
            vecMulVec (angularDiagonalDifference v a b) (angularDiagonalDifference v a b)+
         ((angularOffdiagColumn v a b) ⬝ᵥ (B*ᵥangularDiagonalDifference v a b)) •
            vecMulVec (angularDiagonalDifference v a b) (angularOffdiagColumn v a b)) := by
  rw [angularGramDirection_rank_two]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,add_mul,mul_add,rankOne_sandwich,smul_add]
  module

/-- The complete literal diagonal-difference frame is exactly2d times the
actual centered diagonal feature Gram, with its scalar subtraction retained. -/
 theorem sum_angularDiagonalDifference_gram (hd : d≠0) (v : Fin m → Fin d → ℝ) :
    (∑a : Fin d,∑b : Fin d,
      vecMulVec (angularDiagonalDifference v a b) (angularDiagonalDifference v a b))=
      (2*(d : ℝ)) • (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ) := by
  apply Matrix.ext
  intro r s
  simp only [Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,
    angularDiagonalDifference]
  rw [traceFree_middle_kernel_entry_eq_square_sub_mean hd]
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←Finset.mul_sum,←Finset.sum_mul,dotProduct]
  have hd0 : (d : ℝ)≠0:=Nat.cast_ne_zero.mpr hd
  field_simp
  ring

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `insertion_source` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram GramRankOne ProperRecursion OriginalEstimatesProof
open GaussianPolynomialEnergy

variable {d m n : ℕ}

noncomputable def polyInsertionWord (G : PolyMat (Fin m × Fin d) n) (k : ℕ) :
    PolyMat (Fin m × Fin d) n →ₗ[ℝ] PolyMat (Fin m × Fin d) n where
  toFun M:=∑r∈Finset.range k,G^r*M*G^(k-1-r)
  map_add' M N:=by simp only [mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c M:=by
    simp only [mul_smul_comm,smul_mul_assoc,Finset.smul_sum,RingHom.id_apply]

noncomputable def polyMatrixInsertion (G : PolyMat (Fin m × Fin d) n) :
    ℝ[X] →ₗ[ℝ] (PolyMat (Fin m × Fin d) n →ₗ[ℝ] PolyMat (Fin m × Fin d) n) where
  toFun p:=p.sum (fun k c=>c • polyInsertionWord G k)
  map_add' p q:=Polynomial.sum_add_index p q _ (fun _=>by simp) (fun _ c e=>add_smul c e _)
  map_smul' c p:=by
    change (c • p).sum (fun k a=>a • polyInsertionWord G k)=
      c • p.sum (fun k a=>a • polyInsertionWord G k)
    rw [Polynomial.sum_smul_index p c _ (fun _=>by simp)]
    simp only [Polynomial.smul_sum,smul_smul]

 theorem polyMatrixInsertion_eval (G M : PolyMat (Fin m × Fin d) n)
    (p : ℝ[X]) (z : Fin m × Fin d → ℝ) :
    evalPolyMatrix z (polyMatrixInsertion G p M)=
      matrixInsertion (evalPolyMatrix z G) p (evalPolyMatrix z M) := by
  simp only [polyMatrixInsertion,LinearMap.coe_mk,AddHom.coe_mk,Polynomial.sum_def,
    LinearMap.sum_apply,LinearMap.smul_apply,polyInsertionWord,map_sum,map_smul,
    map_mul,map_pow,matrixInsertion_apply,insertionWord_apply]

noncomputable def traceFreeMiddlePolynomial (d m : ℕ) : PolyMat (Fin m × Fin d) m :=
  fun r s=>diagonalGramPolynomial r s-
    (d : ℝ)⁻¹ • (squaredNormPolynomial r*squaredNormPolynomial s)

 theorem traceFreeMiddlePolynomial_eval (hd : d≠0) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (traceFreeMiddlePolynomial d m)=
      traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ := by
  apply Matrix.ext
  intro r s
  rw [traceFree_middle_kernel_entry_eq_square_sub_mean hd]
  simp only [evalPolyMatrix_apply,traceFreeMiddlePolynomial,map_sub,diagonalGramPolynomial,
    map_sum,map_mul,squareCoordinatePolynomial,MvPolynomial.eval_X,
    MvPolynomial.smul_eval,squaredNormPolynomial,dotProduct,pow_two]
  ring

 theorem angularCasimir_offdiagGram_polyMatrix (hd : d≠0) :
    (∑a : Fin d,∑b : Fin d,
      angularPolyMatrix a b (angularPolyMatrix a b (offdiagGramPolynomial d m)))=
      (8*(d : ℝ)) • traceFreeMiddlePolynomial d m-
        (16 : ℝ) • offdiagGramPolynomial d m := by
  apply Matrix.ext
  intro r s
  simp only [Matrix.sum_apply,angularPolyMatrix_apply,Matrix.sub_apply,Matrix.smul_apply]
  rw [angularCasimir_offdiagGram_polynomial]
  have hd0 : (d : ℝ)≠0:=Nat.cast_ne_zero.mpr hd
  have hscalar : (8*(d : ℝ))*(d : ℝ)⁻¹=8 := by field_simp
  simp only [traceFreeMiddlePolynomial,smul_sub,smul_smul,hscalar]
  simp only [MvPolynomial.smul_eq_C_mul,map_mul,map_ofNat,MvPolynomial.C_eq_coe_nat]
  ring

noncomputable def sourceTestRow (H : FramedCombination) (r : Fin m)
    (Q : SamplePoly d m) : PolyMat (Fin m × Fin d) m →ₗ[ℝ] SamplePoly d m where
  toFun K:=∑s : Fin m,K r s*(originalConstraintPolynomial H s*Q)
  map_add' K L:=by
    simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c K:=by
    simp only [Matrix.smul_apply,smul_mul_assoc,Finset.smul_sum,RingHom.id_apply]

 theorem sourceTestRow_eval (H : FramedCombination) (r : Fin m) (Q : SamplePoly d m)
    (K : PolyMat (Fin m × Fin d) m) (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (sourceTestRow H r Q K)=
      ((evalPolyMatrix (fun rc=>v rc.1 rc.2) K)*ᵥ
        constraintMap v (evaluateFramed v H)) r*
          MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q := by
  simp only [sourceTestRow,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_mul,
    originalConstraintPolynomial_eval,Matrix.mulVec,dotProduct,Finset.sum_mul,evalPolyMatrix_apply]
  apply Finset.sum_congr rfl
  intro s _
  ring

 theorem angularDerivative_mul_twice (a b : Fin d) (P Q : SamplePoly d m) :
    angularDerivative a b (angularDerivative a b (P*Q))=
      angularDerivative a b (angularDerivative a b P)*Q+
        2 • (angularDerivative a b P*angularDerivative a b Q)+
          P*angularDerivative a b (angularDerivative a b Q) := by
  simp only [Derivation.leibniz,map_add,smul_eq_mul,two_smul]
  ring

/-- The kernel Hessian, before multiplication by the actual source or test. -/
noncomputable def angularKernelHessian (a b : Fin d) (p : ℝ[X]) :
    PolyMat (Fin m × Fin d) m :=
  angularPolyMatrix a b (angularPolyMatrix a b (aeval (offdiagGramPolynomial d m) p))-
    polyMatrixInsertion (offdiagGramPolynomial d m) p
      (angularPolyMatrix a b (angularPolyMatrix a b (offdiagGramPolynomial d m)))

 theorem angularKernelHessian_eval (a b : Fin d) (p : ℝ[X])
    (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (angularKernelHessian a b p)=
      matrixSecondInsertion (offdiagGram v) p
        (evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (angularPolyMatrix a b (offdiagGramPolynomial d m))) := by
  simp only [angularKernelHessian,map_sub,eval_angular_aeval_matrix_twice,
    polyMatrixInsertion_eval,offdiagGramPolynomial_eval,add_sub_cancel_left]

/-- Every source/test derivative branch remains in this signed remainder.
The source is the literal signed framed source, and Q can contain all other
copies in a high moment. -/
noncomputable def angularSourceTestRemainder (a b : Fin d) (H : FramedCombination)
    (p : ℝ[X]) (r : Fin m) (Q : SamplePoly d m) : SamplePoly d m :=
  ∑s : Fin m,(
    angularKernelHessian a b p r s*(originalConstraintPolynomial H s*Q)+
      2 • (angularDerivative a b ((aeval (offdiagGramPolynomial d m) p) r s)*
        angularDerivative a b (originalConstraintPolynomial H s*Q))+
      (aeval (offdiagGramPolynomial d m) p) r s*
        angularDerivative a b (angularDerivative a b (originalConstraintPolynomial H s*Q)))

 theorem expectation_angular_insertion_source (a b : Fin d) (H : FramedCombination)
    (p : ℝ[X]) (r : Fin m) (Q : SamplePoly d m) :
    expectation d m (sourceTestRow H r Q
      (polyMatrixInsertion (offdiagGramPolynomial d m) p
        (angularPolyMatrix a b (angularPolyMatrix a b (offdiagGramPolynomial d m)))))+
      expectation d m (angularSourceTestRemainder a b H p r Q)=0 := by
  change expectation d m (∑s : Fin m,_)+expectation d m (∑s : Fin m,_)=0
  rw [map_sum,map_sum,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro s _
  have h:=expectation_angularDerivative a b
    (angularDerivative a b ((aeval (offdiagGramPolynomial d m) p) r s*
      (originalConstraintPolynomial H s*Q)))
  rw [angularDerivative_mul_twice] at h
  simp only [map_add] at h ⊢
  have he : angularKernelHessian (m:=m) a b p r s=
      angularDerivative a b (angularDerivative a b ((aeval (offdiagGramPolynomial d m) p) r s))-
        polyMatrixInsertion (offdiagGramPolynomial d m) p
          (angularPolyMatrix a b (angularPolyMatrix a b (offdiagGramPolynomial d m))) r s := rfl
  rw [he,sub_mul,map_sub]
  linarith only [h]

/-- An exact actual-source cancellation identity for the literal insertion
Ctf*Ctfᵀ. The 1/d gain is explicit; no source/test branch is omitted. -/
 theorem actual_middle_insertion_angular_identity (hd : d≠0) (H : FramedCombination)
    (p : ℝ[X]) (r : Fin m) (Q : SamplePoly d m) :
    (8*(d : ℝ))*(∫v : Fin m → Fin d → ℝ,
      (matrixInsertion (offdiagGram v) p
        (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)*ᵥ
          constraintMap v (evaluateFramed v H)) r*
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      16*(∫v : Fin m → Fin d → ℝ,
        (matrixInsertion (offdiagGram v) p (offdiagGram v)*ᵥ
          constraintMap v (evaluateFramed v H)) r*
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)-
      ∑a : Fin d,∑b : Fin d,
        expectation d m (angularSourceTestRemainder a b H p r Q) := by
  let U : PolyMat (Fin m × Fin d) m →ₗ[ℝ] ℝ:=
    (expectation d m).comp ((sourceTestRow H r Q).comp
      (polyMatrixInsertion (offdiagGramPolynomial d m) p))
  have hsum : (∑a : Fin d,∑b : Fin d,
      U (angularPolyMatrix a b (angularPolyMatrix a b (offdiagGramPolynomial d m))))=
      (8*(d : ℝ))*U (traceFreeMiddlePolynomial d m)-
        16*U (offdiagGramPolynomial d m) := by
    have hh:=congrArg U (angularCasimir_offdiagGram_polyMatrix (m:=m) hd)
    simpa only [map_sum,map_sub,map_smul,smul_eq_mul] using hh
  have hzero : (∑a : Fin d,∑b : Fin d,
      U (angularPolyMatrix a b (angularPolyMatrix a b (offdiagGramPolynomial d m))))+
      (∑a : Fin d,∑b : Fin d,
        expectation d m (angularSourceTestRemainder a b H p r Q))=0 := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro a _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro b _
    exact expectation_angular_insertion_source a b H p r Q
  rw [hsum] at hzero
  have hU (M : PolyMat (Fin m × Fin d) m) :
      U M=∫v : Fin m → Fin d → ℝ,
        (matrixInsertion (offdiagGram v) p
          (evalPolyMatrix (fun rc=>v rc.1 rc.2) M)*ᵥ
            constraintMap v (evaluateFramed v H)) r*
          MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m := by
    change (∫v : Fin m → Fin d → ℝ,
      MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (sourceTestRow H r Q (polyMatrixInsertion (offdiagGramPolynomial d m) p M))
          ∂gaussianSample d m)=_
    apply integral_congr_ae
    filter_upwards [] with v
    rw [sourceTestRow_eval,polyMatrixInsertion_eval,offdiagGramPolynomial_eval]
  rw [hU,hU] at hzero
  simp only [traceFreeMiddlePolynomial_eval hd,offdiagGramPolynomial_eval] at hzero
  linarith only [hzero]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `leverage_decomposition` -/

section

open Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram GramRankOne
variable {d m : ℕ}

/-- Every ordered pair of distinct coordinate axes, each counted once. -/
def angularCoordinatePairs (d : ℕ) : Finset (Fin d×Fin d) := Finset.univ.offDiag

@[simp] theorem angularCoordinatePairs_card (d : ℕ) :
    (angularCoordinatePairs d).card=d*(d-1) := by
  simp only [angularCoordinatePairs,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin]
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]

 theorem angularCoordinatePairs_card_real (hd : 1≤ d) :
    ((angularCoordinatePairs d).card : ℝ)=(d : ℝ)*((d : ℝ)-1) := by
  rw [angularCoordinatePairs_card,Nat.cast_mul,Nat.cast_sub hd]
  norm_num

private theorem sum_angularCoordinatePairs {A : Type*} [AddCommMonoid A]
    (f : Fin d→ Fin d→ A) :
    (∑ab∈angularCoordinatePairs d,f ab.1 ab.2)=
      ∑a : Fin d,∑b : Fin d,if a=b then 0 else f a b := by
  have he : angularCoordinatePairs d=
      ((Finset.univ : Finset (Fin d))×ˢFinset.univ).filter (fun ab=>ab.1≠ab.2) := by
    ext ab
    simp [angularCoordinatePairs]
  rw [he,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a=b <;> simp [h]

/-- The actual offdiagonal Gram is the complete ordered-pair feature frame. -/
 theorem offdiagGram_eq_angularOffdiagColumn_frame (v : Fin m→ Fin d→ℝ) :
    offdiagGram v=∑ab∈angularCoordinatePairs d,
      vecMulVec (angularOffdiagColumn v ab.1 ab.2) (angularOffdiagColumn v ab.1 ab.2) := by
  rw [sum_angularCoordinatePairs (fun a b=>
    vecMulVec (angularOffdiagColumn v a b) (angularOffdiagColumn v a b))]
  apply Matrix.ext
  intro r s
  simp only [Matrix.sum_apply,offdiagGram_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs
  · rfl
  · change v r a*v r b*v s a*v s b=(v r a*v r b)*(v s a*v s b)
    ring

/-- A literal angular feature leverage, with no independence assumption. -/
noncomputable def angularLeverage (v : Fin m→ Fin d→ℝ) (B : Mat m) (a b : Fin d) : ℝ :=
  angularOffdiagColumn v a b ⬝ᵥ (B*ᵥangularOffdiagColumn v a b)

/-- Sum of all actual coordinate-pair leverages is an exact trace. -/
 theorem sum_angularLeverage (v : Fin m→ Fin d→ℝ) (B : Mat m) :
    (∑ab∈angularCoordinatePairs d,angularLeverage v B ab.1 ab.2)=
      (B*offdiagGram v).trace := by
  rw [offdiagGram_eq_angularOffdiagColumn_frame,Matrix.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro ab _
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  rfl

 theorem sum_ordered_angularDiagonalDifference_gram (hd : d≠0) (v : Fin m→ Fin d→ℝ) :
    (∑ab∈angularCoordinatePairs d,
      vecMulVec (angularDiagonalDifference v ab.1 ab.2)
        (angularDiagonalDifference v ab.1 ab.2))=
      (2*(d : ℝ)) • (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ) := by
  rw [sum_angularCoordinatePairs (fun a b=>
    vecMulVec (angularDiagonalDifference v a b) (angularDiagonalDifference v a b))]
  have he : (∑a : Fin d,∑b : Fin d,
      if a=b then (0 : Mat m) else vecMulVec
        (angularDiagonalDifference v a b) (angularDiagonalDifference v a b))=
      ∑a : Fin d,∑b : Fin d,vecMulVec
        (angularDiagonalDifference v a b) (angularDiagonalDifference v a b) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : a=b
    · subst b
      apply Matrix.ext
      intro r s
      simp [vecMulVec_apply,angularDiagonalDifference]
    · simp [h]
  rw [he]
  exact sum_angularDiagonalDifference_gram hd v

noncomputable def angularLeverageMean (v : Fin m→ Fin d→ℝ) (B : Mat m) : ℝ :=
  (B*offdiagGram v).trace/((d : ℝ)*((d : ℝ)-1))

noncomputable def angularDiagonalLeverageKernel (v : Fin m→ Fin d→ℝ) (B : Mat m) : Mat m :=
  ∑ab∈angularCoordinatePairs d,angularLeverage v B ab.1 ab.2 •
    vecMulVec (angularDiagonalDifference v ab.1 ab.2)
      (angularDiagonalDifference v ab.1 ab.2)

/-- Only this literal centered-weight fluctuation remains after removing
an exactly computed multiple of the actual trace-free diagonal Gram. -/
noncomputable def angularLeverageFluctuation (v : Fin m→ Fin d→ℝ) (B : Mat m) : Mat m :=
  ∑ab∈angularCoordinatePairs d,
    (angularLeverage v B ab.1 ab.2-angularLeverageMean v B) •
      vecMulVec (angularDiagonalDifference v ab.1 ab.2)
        (angularDiagonalDifference v ab.1 ab.2)

 theorem sum_centered_angularLeverage (hd : 2≤ d) (v : Fin m→ Fin d→ℝ) (B : Mat m) :
    (∑ab∈angularCoordinatePairs d,
      (angularLeverage v B ab.1 ab.2-angularLeverageMean v B))=0 := by
  rw [Finset.sum_sub_distrib,sum_angularLeverage,Finset.sum_const,nsmul_eq_mul,
    angularCoordinatePairs_card_real (by omega : 1≤ d)]
  unfold angularLeverageMean
  have hd0 : (d : ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (d : ℝ)-1≠0:=by
    have hdR : (2 : ℝ)≤ d:=by exact_mod_cast hd
    linarith
  field_simp [hd0,hd1]
  ring

 theorem angularDiagonalLeverageKernel_eq_mean_add_fluctuation (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) (B : Mat m) :
    angularDiagonalLeverageKernel v B=
      angularLeverageMean v B • ((2*(d : ℝ)) •
        (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ))+
      angularLeverageFluctuation v B := by
  rw [←sum_ordered_angularDiagonalDifference_gram hd v]
  unfold angularDiagonalLeverageKernel angularLeverageFluctuation
  rw [Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ab _
  rw [←add_smul]
  congr 1
  ring

/-- Exact main coefficient for arbitrary B; neither B nor its leverages
are replaced by their means inside the remainder. -/
 theorem angularDiagonalLeverageKernel_eq_trace_add_fluctuation (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) (B : Mat m) :
    angularDiagonalLeverageKernel v B=
      (2*(B*offdiagGram v).trace/((d : ℝ)-1)) •
        (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)+
      angularLeverageFluctuation v B := by
  rw [angularDiagonalLeverageKernel_eq_mean_add_fluctuation hd,smul_smul]
  congr 2
  unfold angularLeverageMean
  have hd0 : (d : ℝ)≠0:=Nat.cast_ne_zero.mpr hd
  by_cases hd1 : (d : ℝ)-1=0
  · simp only [hd1,mul_zero,div_zero,zero_mul]
  · field_simp [hd0,hd1]

/-- At the literal inverse Gram the leading scalar is exactly 2m/(d−1).
The centered leverage fluctuation is retained, not assumed small. -/
 theorem angularDiagonalLeverageKernel_inverse (hd : d≠0) (v : Fin m→ Fin d→ℝ)
    (hG : IsUnit (offdiagGram v).det) :
    angularDiagonalLeverageKernel v (offdiagGram v)⁻¹=
      (2*(m : ℝ)/((d : ℝ)-1)) •
        (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)+
      angularLeverageFluctuation v (offdiagGram v)⁻¹ := by
  rw [angularDiagonalLeverageKernel_eq_trace_add_fluctuation hd,
    Matrix.nonsing_inv_mul _ hG,Matrix.trace_one,Fintype.card_fin]

 theorem calibrated_inverse_leverage_coefficient_error (hd : 2≤ d) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) :
    2*(m : ℝ)/((d : ℝ)-1)-γ*(d : ℝ)=γ*(d : ℝ)/((d : ℝ)-1) := by
  have hd0 : (d : ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (d : ℝ)-1≠0:=by
    have hdR : (2 : ℝ)≤ d:=by exact_mod_cast hd
    linarith
  field_simp at hcal ⊢
  nlinarith

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
