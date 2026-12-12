import graph.vertical.original_source_ibp
import graph.offdiag.schur.retained.insertion_lift_transfer
import graph.vertical.gaussian.gradient_smoothing

/-!
# Matrix insertion

This module collects the following parts, each in its own section:

- `gram_identity`
- `ibp`
- `matrix_insertion`
-/

/-! ## `gram_identity` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram GramRankOne

variable {d m : ℕ}

noncomputable def angularDerivative (a b : Fin d) :
    Derivation ℝ (MvPolynomial (Fin m × Fin d) ℝ)
      (MvPolynomial (Fin m × Fin d) ℝ) :=
  MvPolynomial.mkDerivation ℝ (fun rc =>
    (if rc.2=b then MvPolynomial.X (rc.1,a) else 0)-
    (if rc.2=a then MvPolynomial.X (rc.1,b) else 0))

@[simp] theorem angularDerivative_X (a b c : Fin d) (r : Fin m) :
    angularDerivative a b (MvPolynomial.X (r,c))=
      (if c=b then MvPolynomial.X (r,a) else 0)-
      (if c=a then MvPolynomial.X (r,b) else 0) := by
  simp only [angularDerivative,MvPolynomial.mkDerivation_X]

noncomputable def squareCoordinatePolynomial (r : Fin m) (a : Fin d) :
    MvPolynomial (Fin m × Fin d) ℝ := MvPolynomial.X (r,a)^2

noncomputable def coordinateProductPolynomial (r : Fin m) (a b : Fin d) :
    MvPolynomial (Fin m × Fin d) ℝ :=
  if a=b then 0 else MvPolynomial.X (r,a)*MvPolynomial.X (r,b)

noncomputable def squareDifferencePolynomial (r : Fin m) (a b : Fin d) :
    MvPolynomial (Fin m × Fin d) ℝ :=
  squareCoordinatePolynomial r a-squareCoordinatePolynomial r b

noncomputable def squaredNormPolynomial (r : Fin m) :
    MvPolynomial (Fin m × Fin d) ℝ := ∑c : Fin d,squareCoordinatePolynomial r c

noncomputable def innerProductPolynomial (r s : Fin m) :
    MvPolynomial (Fin m × Fin d) ℝ :=
  ∑c : Fin d,MvPolynomial.X (r,c)*MvPolynomial.X (s,c)

noncomputable def diagonalGramPolynomial (r s : Fin m) :
    MvPolynomial (Fin m × Fin d) ℝ :=
  ∑c : Fin d,squareCoordinatePolynomial r c*squareCoordinatePolynomial s c

 theorem angularDerivative_square (a b c : Fin d) (r : Fin m) :
    angularDerivative a b (squareCoordinatePolynomial r c)=
      (if c=b then 2*MvPolynomial.X (r,b)*MvPolynomial.X (r,a) else 0)-
      (if c=a then 2*MvPolynomial.X (r,a)*MvPolynomial.X (r,b) else 0) := by
  simp only [squareCoordinatePolynomial,pow_two,Derivation.leibniz,angularDerivative_X,
    smul_eq_mul]
  by_cases hcb : c=b <;> by_cases hca : c=a <;> simp_all <;> ring

 theorem angularDerivative_product (a b : Fin d) (r : Fin m) :
    angularDerivative a b (coordinateProductPolynomial r a b)=
      squareDifferencePolynomial r a b := by
  by_cases hab : a=b
  · subst b
    simp [coordinateProductPolynomial,squareDifferencePolynomial]
  · simp [coordinateProductPolynomial,hab,Derivation.leibniz,
      angularDerivative_X,Ne.symm hab,smul_eq_mul,
      squareDifferencePolynomial,squareCoordinatePolynomial]
    ring

 theorem angularDerivative_difference (a b : Fin d) (r : Fin m) :
    angularDerivative a b (squareDifferencePolynomial r a b)=
      -4*coordinateProductPolynomial r a b := by
  by_cases hab : a=b
  · subst b
    simp [squareDifferencePolynomial,coordinateProductPolynomial]
  · simp [squareDifferencePolynomial,angularDerivative_square,
      hab,Ne.symm hab,coordinateProductPolynomial]
    ring

 theorem angularDerivative_squaredNorm (a b : Fin d) (r : Fin m) :
    angularDerivative a b (squaredNormPolynomial r)=0 := by
  simp only [squaredNormPolynomial,map_sum,angularDerivative_square,Finset.sum_sub_distrib]
  simp
  ring

 theorem angularDerivative_innerProduct (a b : Fin d) (r s : Fin m) :
    angularDerivative a b (innerProductPolynomial r s)=0 := by
  simp only [innerProductPolynomial,map_sum,Derivation.leibniz,angularDerivative_X,
    smul_eq_mul,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_ite,mul_zero]
  simp
  ring

 theorem angularDerivative_diagonalGram (a b : Fin d) (r s : Fin m) :
    angularDerivative a b (diagonalGramPolynomial r s)=
      -2*(coordinateProductPolynomial r a b*squareDifferencePolynomial s a b+
        squareDifferencePolynomial r a b*coordinateProductPolynomial s a b) := by
  by_cases hab : a=b
  · subst b
    simp only [diagonalGramPolynomial,map_sum,Derivation.leibniz,
      angularDerivative_square,sub_self,smul_eq_mul,mul_zero,add_zero,Finset.sum_const_zero,
      coordinateProductPolynomial,ite_true,squareDifferencePolynomial,mul_zero]
  · simp only [diagonalGramPolynomial,map_sum,Derivation.leibniz,
      angularDerivative_square,smul_eq_mul,mul_sub,mul_ite,
      mul_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp [coordinateProductPolynomial,hab,squareDifferencePolynomial,squareCoordinatePolynomial]
    ring

 theorem angularDerivative_diagonalGram_twice (a b : Fin d) (r s : Fin m) :
    angularDerivative a b (angularDerivative a b (diagonalGramPolynomial r s))=
      -4*squareDifferencePolynomial r a b*squareDifferencePolynomial s a b+
        16*coordinateProductPolynomial r a b*coordinateProductPolynomial s a b := by
  have htwo : angularDerivative (m:=m) a b (2 : MvPolynomial (Fin m × Fin d) ℝ)=0 := by
    rw [show (2 : MvPolynomial (Fin m × Fin d) ℝ)=1+1 by norm_num]
    simp
  rw [angularDerivative_diagonalGram]
  simp only [Derivation.leibniz,map_add,map_neg,htwo,
    angularDerivative_product,angularDerivative_difference,smul_eq_mul,neg_zero]
  ring
 theorem offdiagGramPolynomial_eq_inner_sq_sub_diagonal (r s : Fin m) :
    offdiagGramPolynomial d m r s=
      innerProductPolynomial r s^2-diagonalGramPolynomial r s := by
  have htotal : innerProductPolynomial r s^2=
      ∑a : Fin d,∑b : Fin d,
        MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*
          MvPolynomial.X (s,a)*MvPolynomial.X (s,b) := by
    simp only [innerProductPolynomial,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [htotal]
  apply eq_sub_iff_add_eq.mpr
  rw [offdiagGramPolynomial,diagonalGramPolynomial,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hdg : squareCoordinatePolynomial r a*squareCoordinatePolynomial s a=
      ∑b : Fin d,if a=b then
        MvPolynomial.X (r,a)*MvPolynomial.X (r,b)*
          MvPolynomial.X (s,a)*MvPolynomial.X (s,b) else 0 := by
    simp [squareCoordinatePolynomial,pow_two]
    ring
  rw [hdg,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> ring

 theorem angularDerivative_offdiagGram_twice (a b : Fin d) (r s : Fin m) :
    angularDerivative a b (angularDerivative a b (offdiagGramPolynomial d m r s))=
      4*squareDifferencePolynomial r a b*squareDifferencePolynomial s a b-
        16*coordinateProductPolynomial r a b*coordinateProductPolynomial s a b := by
  rw [offdiagGramPolynomial_eq_inner_sq_sub_diagonal]
  simp only [map_sub,Derivation.leibniz_pow,angularDerivative_innerProduct,smul_zero,
    zero_sub,map_neg,angularDerivative_diagonalGram_twice]
  ring

 theorem sum_squareDifference_product (r s : Fin m) :
    (∑a : Fin d,∑b : Fin d,
      squareDifferencePolynomial r a b*squareDifferencePolynomial s a b)=
      2*(d : MvPolynomial (Fin m × Fin d) ℝ)*diagonalGramPolynomial r s-
        2*squaredNormPolynomial r*squaredNormPolynomial s := by
  simp only [squareDifferencePolynomial,sub_mul,mul_sub,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←Finset.mul_sum,←Finset.sum_mul,diagonalGramPolynomial,squaredNormPolynomial]
  ring

 theorem sum_coordinateProduct_product (r s : Fin m) :
    (∑a : Fin d,∑b : Fin d,
      coordinateProductPolynomial r a b*coordinateProductPolynomial s a b)=
      offdiagGramPolynomial d m r s := by
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [coordinateProductPolynomial]
  split_ifs <;> ring

 theorem angularCasimir_offdiagGram_polynomial (r s : Fin m) :
    (∑a : Fin d,∑b : Fin d,
      angularDerivative a b (angularDerivative a b (offdiagGramPolynomial d m r s)))=
      8*(d : MvPolynomial (Fin m × Fin d) ℝ)*diagonalGramPolynomial r s-
        8*squaredNormPolynomial r*squaredNormPolynomial s-
          16*offdiagGramPolynomial d m r s := by
  simp only [angularDerivative_offdiagGram_twice,mul_assoc,Finset.sum_sub_distrib,
    ←Finset.mul_sum]
  rw [sum_squareDifference_product,sum_coordinateProduct_product]
  ring

 theorem traceFree_middle_kernel_entry_eq_square_sub_mean (hd : d≠0)
    (v : Fin m → Fin d → ℝ) (r s : Fin m) :
    (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ) r s=
      (∑c : Fin d,(v r c)^2*(v s c)^2)-
        (d : ℝ)⁻¹*(v r ⬝ᵥ v r)*(v s ⬝ᵥ v s) := by
  have hd0 : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd
  simp only [Matrix.mul_apply,Matrix.transpose_apply,traceFreeDiagonalCoordinates,
    traceFreeDiagonalCoordinate,sub_mul,mul_sub,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.sum_mul,←Finset.mul_sum,dotProduct,pow_two]
  field_simp
  ring

/-- The ordered-pair angular Casimir of the actual offdiagonal Gram isolates
its literal traceless diagonal feature Gram, including the scalar subtraction. -/
 theorem angularCasimir_offdiagGram (hd : d≠0) (v : Fin m → Fin d → ℝ) (r s : Fin m) :
    (∑a : Fin d,∑b : Fin d,
      MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (angularDerivative a b (angularDerivative a b (offdiagGramPolynomial d m r s))))=
      (8*(d : ℝ))*
        (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ) r s-
          16*offdiagGram v r s := by
  have h:=congrArg (MvPolynomial.eval (fun rc=>v rc.1 rc.2))
    (angularCasimir_offdiagGram_polynomial (d:=d) r s)
  simp only [map_sum,map_sub,map_mul,map_ofNat,map_natCast,diagonalGramPolynomial,
    squaredNormPolynomial,squareCoordinatePolynomial,map_pow,MvPolynomial.eval_X] at h
  have he:=congrArg (fun G : Mat m=>G r s) (offdiagGramPolynomial_eval v)
  change MvPolynomial.eval (fun rc=>v rc.1 rc.2) (offdiagGramPolynomial d m r s)=
    offdiagGram v r s at he
  rw [he] at h
  rw [h]
  rw [traceFree_middle_kernel_entry_eq_square_sub_mean hd]
  have hd0 : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd
  simp only [dotProduct,pow_two]
  field_simp

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `ibp` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy

variable {d m : ℕ}

private theorem derivation_sum_apply
    (f : Fin m → Derivation ℝ (SamplePoly d m) (SamplePoly d m)) (P : SamplePoly d m) :
    (∑r : Fin m,f r) P=∑r : Fin m,f r P := by
  have h:=congrArg (fun g : SamplePoly d m → SamplePoly d m=>g P)
    (map_sum (Derivation.coeFnAddMonoidHom (R:=ℝ) (A:=SamplePoly d m)
      (M:=SamplePoly d m)) f Finset.univ)
  simpa only [Derivation.coeFnAddMonoidHom_apply,Finset.sum_apply] using h

 theorem angularDerivative_eq_sum_pderiv (a b : Fin d) (P : SamplePoly d m) :
    angularDerivative a b P=
      ∑r : Fin m,(MvPolynomial.X (r,a)*MvPolynomial.pderiv (r,b) P-
        MvPolynomial.X (r,b)*MvPolynomial.pderiv (r,a) P) := by
  let D : Derivation ℝ (SamplePoly d m) (SamplePoly d m):=
    ∑r : Fin m,((MvPolynomial.X (r,a) : SamplePoly d m) • MvPolynomial.pderiv (r,b)-
      (MvPolynomial.X (r,b) : SamplePoly d m) • MvPolynomial.pderiv (r,a))
  have hD : angularDerivative (m:=m) a b=D := by
    apply MvPolynomial.derivation_ext
    rintro ⟨s,c⟩
    change angularDerivative a b (MvPolynomial.X (s,c))=D (MvPolynomial.X (s,c))
    dsimp only [D]
    rw [derivation_sum_apply,angularDerivative_X]
    simp only [Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,
      MvPolynomial.pderiv_X,Pi.single_apply,Prod.mk.injEq,mul_ite,mul_one,mul_zero,
      Finset.sum_sub_distrib]
    by_cases hab : a=b <;> by_cases hca : c=a <;> by_cases hcb : c=b <;>
      simp_all [eq_comm]
  rw [hD,derivation_sum_apply]
  simp only [Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul]

/-- Rotational Gaussian integration by parts: the normalized variance cancels
between the two angular coordinate directions. -/
 theorem expectation_angularDerivative (a b : Fin d) (P : SamplePoly d m) :
    expectation d m (angularDerivative a b P)=0 := by
  rw [angularDerivative_eq_sum_pderiv,map_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [map_sub,expectation_X_mul,expectation_X_mul,pderiv_comm]
  exact sub_self _

 theorem expectation_angular_mul (a b : Fin d) (P Q : SamplePoly d m) :
    expectation d m (angularDerivative a b P*Q)=
      -expectation d m (P*angularDerivative a b Q) := by
  have h:=expectation_angularDerivative a b (P*Q)
  rw [Derivation.leibniz,map_add] at h
  simp only [smul_eq_mul] at h
  have hcomm : Q*angularDerivative a b P=angularDerivative a b P*Q := mul_comm _ _
  rw [hcomm] at h
  linarith

 theorem expectation_angular_twice_mul (a b : Fin d) (P Q : SamplePoly d m) :
    expectation d m (angularDerivative a b (angularDerivative a b P)*Q)=
      -expectation d m (angularDerivative a b P*angularDerivative a b Q) :=
  expectation_angular_mul a b (angularDerivative a b P) Q

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `matrix_insertion` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP

variable {d m n : ℕ}

noncomputable def angularPolyMatrix (a b : Fin d) :
    PolyMat (Fin m × Fin d) n →ₗ[ℝ] PolyMat (Fin m × Fin d) n :=
  (angularDerivative a b).toLinearMap.mapMatrix

@[simp] theorem angularPolyMatrix_apply (a b : Fin d)
    (G : PolyMat (Fin m × Fin d) n) (r s : Fin n) :
    angularPolyMatrix a b G r s=angularDerivative a b (G r s) := rfl

 theorem angularPolyMatrix_mul (a b : Fin d) (G H : PolyMat (Fin m × Fin d) n) :
    angularPolyMatrix a b (G*H)=angularPolyMatrix a b G*H+G*angularPolyMatrix a b H := by
  apply Matrix.ext
  intro r s
  simp only [angularPolyMatrix_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,
    Derivation.leibniz,smul_eq_mul]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

@[simp] theorem angularPolyMatrix_one (a b : Fin d) :
    angularPolyMatrix (m:=m) a b (1 : PolyMat (Fin m × Fin d) n)=0 := by
  apply Matrix.ext
  intro r s
  simp only [angularPolyMatrix_apply,Matrix.one_apply,Matrix.zero_apply]
  split_ifs <;> simp

 theorem eval_angular_matrix_pow (a b : Fin d) (G : PolyMat (Fin m × Fin d) n)
    (z : Fin m × Fin d → ℝ) (r : ℕ) :
    evalPolyMatrix z (angularPolyMatrix a b (G^r))=
      insertionWord (evalPolyMatrix z G) r (evalPolyMatrix z (angularPolyMatrix a b G)) := by
  induction r with
  | zero => simp only [pow_zero,angularPolyMatrix_one,map_zero,insertionWord_zero,
      LinearMap.zero_apply]
  | succ r ih =>
      rw [pow_succ',angularPolyMatrix_mul,map_add,map_mul,map_mul,map_pow,ih,insertionWord_succ]

 theorem eval_angular_aeval_matrix (a b : Fin d) (G : PolyMat (Fin m × Fin d) n)
    (z : Fin m × Fin d → ℝ) (p : ℝ[X]) :
    evalPolyMatrix z (angularPolyMatrix a b (aeval G p))=
      matrixInsertion (evalPolyMatrix z G) p (evalPolyMatrix z (angularPolyMatrix a b G)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add,LinearMap.add_apply,ihp,ihq]
  | monomial r c =>
      rw [aeval_monomial,matrixInsertion_monomial]
      simp only [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,
        LinearMap.smul_apply,eval_angular_matrix_pow]

/-- The two marked directions are retained in their noncommuting order. -/
noncomputable def secondInsertionWord (G : Mat n) : ℕ → Mat n → Mat n
  | 0,_=>0
  | r+1,M=>2 • (M*insertionWord G r M)+G*secondInsertionWord G r M

noncomputable def matrixSecondInsertion (G : Mat n) (p : ℝ[X]) (M : Mat n) : Mat n :=
  p.sum (fun r c=>c • secondInsertionWord G r M)

 theorem matrixSecondInsertion_add (G M : Mat n) (p q : ℝ[X]) :
    matrixSecondInsertion G (p+q) M=
      matrixSecondInsertion G p M+matrixSecondInsertion G q M := by
  exact Polynomial.sum_add_index p q _ (fun _=>by simp) (fun _ c e=>add_smul c e _)

 theorem matrixSecondInsertion_monomial (G M : Mat n) (r : ℕ) (c : ℝ) :
    matrixSecondInsertion G (monomial r c) M=c • secondInsertionWord G r M := by
  exact Polynomial.sum_monomial_index c _ (by simp)

 theorem eval_angular_matrix_pow_twice (a b : Fin d) (G : PolyMat (Fin m × Fin d) n)
    (z : Fin m × Fin d → ℝ) (r : ℕ) :
    evalPolyMatrix z (angularPolyMatrix a b (angularPolyMatrix a b (G^r)))=
      insertionWord (evalPolyMatrix z G) r
          (evalPolyMatrix z (angularPolyMatrix a b (angularPolyMatrix a b G)))+
        secondInsertionWord (evalPolyMatrix z G) r
          (evalPolyMatrix z (angularPolyMatrix a b G)) := by
  induction r with
  | zero => simp only [pow_zero,angularPolyMatrix_one,map_zero,insertionWord_zero,
      LinearMap.zero_apply,secondInsertionWord,add_zero]
  | succ r ih =>
      rw [pow_succ',angularPolyMatrix_mul,map_add,angularPolyMatrix_mul,angularPolyMatrix_mul]
      simp only [map_add,map_mul,map_pow,eval_angular_matrix_pow,ih,
        insertionWord_succ,secondInsertionWord,two_smul,mul_add]
      abel

/-- The actual second derivative separates the true second Gram direction
from the two-first-direction kernel Hessian. -/
 theorem eval_angular_aeval_matrix_twice (a b : Fin d) (G : PolyMat (Fin m × Fin d) n)
    (z : Fin m × Fin d → ℝ) (p : ℝ[X]) :
    evalPolyMatrix z (angularPolyMatrix a b (angularPolyMatrix a b (aeval G p)))=
      matrixInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (angularPolyMatrix a b (angularPolyMatrix a b G)))+
        matrixSecondInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (angularPolyMatrix a b G)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [map_add,LinearMap.add_apply,matrixSecondInsertion_add,ihp,ihq]
      abel
  | monomial r c =>
      rw [aeval_monomial,matrixInsertion_monomial,matrixSecondInsertion_monomial]
      simp only [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,
        LinearMap.smul_apply,eval_angular_matrix_pow_twice,smul_add]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
