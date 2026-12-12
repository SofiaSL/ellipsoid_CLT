import graph.vertical.occupied_receiver_transfer

/-!
# Number

This module collects the following parts, each in its own section:

- `number_creation_energy`
- `number_matrix_chain`
-/

/-! ## `number_creation_energy` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy

variable {d m : ℕ}

 theorem expectation_square_nonneg (P : SamplePoly d m) :
    0≤ expectation d m (P^2) := by
  simp only [expectation, LinearMap.coe_mk, AddHom.coe_mk]
  exact integral_nonneg fun _ => by rw [map_pow]; exact sq_nonneg _

 theorem pderiv_rowNumberOperator (r : Fin m) (a : Fin d) (P : SamplePoly d m) :
    MvPolynomial.pderiv (r,a) (rowNumberOperator r P)=
      MvPolynomial.pderiv (r,a) P+rowNumberOperator r (MvPolynomial.pderiv (r,a) P) := by
  unfold rowNumberOperator
  rw [map_sum]
  calc
    _=∑b : Fin d,
      ((if a=b then MvPolynomial.pderiv (r,b) P else 0)+
        (MvPolynomial.X (r,b)*MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) P)-
          (d : ℝ)⁻¹ • MvPolynomial.pderiv (r,b)
            (MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) P)))) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [map_sub,Derivation.map_smul,MvPolynomial.pderiv_mul,
        pderiv_comm (r,a) (r,b) P,pderiv_comm (r,a) (r,b) (MvPolynomial.pderiv (r,b) P),
        pderiv_comm (r,a) (r,b) P,MvPolynomial.pderiv_X]
      by_cases hab : a=b
      · subst b
        simp only [Pi.single_apply,ite_true,one_mul]
        abel
      · have hba : (r,b)≠(r,a):=fun h=>hab (congrArg Prod.snd h).symm
        simp only [Pi.single_apply,ite_eq_right hba,zero_mul,zero_add,ite_eq_right hab]
    _=_:=by rw [Finset.sum_add_distrib];simp

 theorem rowNumber_pderiv_eigenvector (r : Fin m) (P : SamplePoly d m) (k : ℝ)
    (hP : rowNumberOperator r P=k • P) (a : Fin d) :
    rowNumberOperator r (MvPolynomial.pderiv (r,a) P)=
      (k-1) • MvPolynomial.pderiv (r,a) P := by
  have h:=congrArg (fun Q=>MvPolynomial.pderiv (r,a) Q) hP
  rw [pderiv_rowNumberOperator,Derivation.map_smul] at h
  rw [sub_smul,one_smul]
  linear_combination (norm:=module) h

 theorem row_gradient_energy (r : Fin m) (P : SamplePoly d m) (k : ℝ)
    (hP : rowNumberOperator r P=k • P) :
    (d : ℝ)⁻¹*∑a : Fin d,expectation d m ((MvPolynomial.pderiv (r,a) P)^2)=
      k*expectation d m (P^2) := by
  have h:=expectation_mul_rowNumber r P P
  rw [hP,mul_smul_comm,map_smul] at h
  simpa only [smul_eq_mul,pow_two] using h.symm

 theorem row_hessian_energy (r : Fin m) (P : SamplePoly d m) (k : ℝ)
    (hP : rowNumberOperator r P=k • P) :
    ((d : ℝ)⁻¹)^2*∑a : Fin d,∑b : Fin d,
      expectation d m ((MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) P))^2)=
      k*(k-1)*expectation d m (P^2) := by
  have hg:=row_gradient_energy r P k hP
  have hh (a : Fin d):=row_gradient_energy r (MvPolynomial.pderiv (r,a) P) (k-1)
    (rowNumber_pderiv_eigenvector r P k hP a)
  calc
    _=(d : ℝ)⁻¹*∑a : Fin d,
      ((d : ℝ)⁻¹*∑b : Fin d,
        expectation d m ((MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) P))^2)) := by
      rw [←Finset.mul_sum]
      ring
    _=(d : ℝ)⁻¹*∑a : Fin d,
        ((k-1)*expectation d m ((MvPolynomial.pderiv (r,a) P)^2)):=by simp_rw [hh]
    _=(k-1)*((d : ℝ)⁻¹*∑a : Fin d,expectation d m ((MvPolynomial.pderiv (r,a) P)^2)):=by
      rw [←Finset.mul_sum]
      ring
    _=_:=by rw [hg];ring

 theorem rowNumberOperator_X_mul (r : Fin m) (a : Fin d) (P : SamplePoly d m) :
    rowNumberOperator r (MvPolynomial.X (r,a)*P)=
      MvPolynomial.X (r,a)*rowNumberOperator r P+MvPolynomial.X (r,a)*P-
        (2*(d : ℝ)⁻¹) • MvPolynomial.pderiv (r,a) P := by
  rw [rowNumberOperator_mul,rowNumberOperator_X_self]
  have hcross : (∑b : Fin d,
      MvPolynomial.pderiv (r,b) (MvPolynomial.X (r,a) : SamplePoly d m)*
        MvPolynomial.pderiv (r,b) P)=MvPolynomial.pderiv (r,a) P := by
    simp only [MvPolynomial.pderiv_X,Pi.single_apply,Prod.mk.injEq,true_and,
      ite_mul,one_mul,zero_mul]
    simp
  rw [hcross]
  abel

 theorem rowNumberOperator_creation (r : Fin m) (a : Fin d) (P : SamplePoly d m) :
    rowNumberOperator r (gaussianCreation (r,a) P)=
      gaussianCreation (r,a) (rowNumberOperator r P)+gaussianCreation (r,a) P := by
  have hsub (P Q : SamplePoly d m) :
      rowNumberOperator r (P-Q)=rowNumberOperator r P-rowNumberOperator r Q :=
    (rowNumberLinear r).map_sub P Q
  simp only [gaussianCreation,hsub,rowNumberOperator_smul,rowNumberOperator_X_mul,
    pderiv_rowNumberOperator]
  module

 theorem gaussianCreation_smul (i : Fin m × Fin d) (c : ℝ) (P : SamplePoly d m) :
    gaussianCreation i (c • P)=c • gaussianCreation i P := by
  simp only [gaussianCreation,Derivation.map_smul,mul_smul_comm,smul_sub,smul_smul]
  rw [mul_comm (d : ℝ)⁻¹ c]

 theorem gaussianCreation_add (i : Fin m × Fin d) (P Q : SamplePoly d m) :
    gaussianCreation i (P+Q)=gaussianCreation i P+gaussianCreation i Q := by
  simp only [gaussianCreation,map_add,mul_add,smul_add]
  abel

 theorem gaussianCreation_zero (i : Fin m × Fin d) :
    gaussianCreation i (0 : SamplePoly d m)=0 := by
  simp only [gaussianCreation,mul_zero,map_zero,smul_zero,sub_zero]

 theorem rowNumber_creation_eigenvector (r : Fin m) (a : Fin d) (P : SamplePoly d m) (k : ℝ)
    (hP : rowNumberOperator r P=k • P) :
    rowNumberOperator r (gaussianCreation (r,a) P)=(k+1) • gaussianCreation (r,a) P := by
  rw [rowNumberOperator_creation,hP,gaussianCreation_smul,add_smul,one_smul]

noncomputable def doubleCreationRow (r : Fin m) :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K:=∑a : Fin d,∑b : Fin d,gaussianCreation (r,a) (gaussianCreation (r,b) (K a b))
  map_add' K L:=by
    simp only [Matrix.add_apply,gaussianCreation_add,Finset.sum_add_distrib]
  map_smul' c K:=by
    simp only [Matrix.smul_apply,gaussianCreation_smul,Finset.smul_sum,RingHom.id_apply]

 theorem doubleCreationRow_single (r : Fin m) (i j : Fin d) (P : SamplePoly d m) :
    doubleCreationRow r (Matrix.single i j P)=gaussianCreation (r,i) (gaussianCreation (r,j) P) := by
  simp only [doubleCreationRow,LinearMap.coe_mk,AddHom.coe_mk,Matrix.single_apply,
    apply_ite,gaussianCreation_zero,ite_and]
  simp

 theorem doubleCreationRow_eigenvector (r : Fin m) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀a b,rowNumberOperator r (K a b)=(4 : ℝ) • K a b) :
    rowNumberOperator r (doubleCreationRow r K)=(6 : ℝ) • doubleCreationRow r K := by
  have hdouble (a b : Fin d) :
      rowNumberOperator r (gaussianCreation (r,a) (gaussianCreation (r,b) (K a b)))=
        (6 : ℝ) • gaussianCreation (r,a) (gaussianCreation (r,b) (K a b)) := by
    have hb:=rowNumber_creation_eigenvector r b (K a b) 4 (hK a b)
    norm_num at hb
    have ha:=rowNumber_creation_eigenvector r a (gaussianCreation (r,b) (K a b)) 5 hb
    norm_num at ha
    exact ha
  simp only [doubleCreationRow,LinearMap.coe_mk,AddHom.coe_mk,rowNumberOperator_sum,
    hdouble,Finset.smul_sum]

 theorem expectation_doubleCreationRow_mul (r : Fin m) (K : PolyMat (Fin m × Fin d) d)
    (Q : SamplePoly d m) :
    expectation d m (doubleCreationRow r K*Q)=
      ((d : ℝ)⁻¹)^2*∑a : Fin d,∑b : Fin d,
        expectation d m (K a b*MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) Q)) := by
  simp only [doubleCreationRow,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,map_sum,
    expectation_creation_twice_mul,Finset.mul_sum]

/-- A quantitative double-divergence bound on the actual row-chaos4
space. It follows from row Hessian energy and a positive polynomial square. -/
 theorem doubleCreationRow_second_moment_le (r : Fin m) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀a b,rowNumberOperator r (K a b)=(4 : ℝ) • K a b) :
    expectation d m ((doubleCreationRow r K)^2)≤
      30*((d : ℝ)⁻¹)^2*∑a : Fin d,∑b : Fin d,expectation d m ((K a b)^2) := by
  let T:=doubleCreationRow r K
  let D (a b : Fin d):=MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) T)
  let S:=∑a : Fin d,∑b : Fin d,expectation d m ((K a b)^2)
  let C:=∑a : Fin d,∑b : Fin d,expectation d m (K a b*D a b)
  let J:=∑a : Fin d,∑b : Fin d,expectation d m ((D a b)^2)
  have hess : ((d : ℝ)⁻¹)^2*J=30*expectation d m (T^2) := by
    have h:=row_hessian_energy r T 6 (doubleCreationRow_eigenvector r K hK)
    norm_num at h
    simpa only [inv_pow] using h
  have hadj : expectation d m (T^2)=((d : ℝ)⁻¹)^2*C := by
    simpa only [pow_two] using expectation_doubleCreationRow_mul r K T
  have hpos : 0≤900*S-60*C+J := by
    have he (a b : Fin d) : ((30 : ℝ) • K a b-D a b)^2=
        (900 : ℝ) • (K a b)^2-(60 : ℝ) • (K a b*D a b)+(D a b)^2 := by
      simp only [MvPolynomial.smul_eq_C_mul,map_ofNat]
      ring
    have hn : 0≤∑a : Fin d,∑b : Fin d,
        expectation d m (((30 : ℝ) • K a b-D a b)^2) :=
      Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>expectation_square_nonneg _))
    simp only [he,map_add,map_sub,map_smul,smul_eq_mul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,←Finset.mul_sum] at hn
    exact hn
  have hp:=mul_nonneg (sq_nonneg ((d : ℝ)⁻¹)) hpos
  change expectation d m (T^2)≤30*((d : ℝ)⁻¹)^2*S
  nlinarith only [hp,hess,hadj]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `number_matrix_chain` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP

variable {d m n : ℕ}

theorem eval_rowNumberPolyMatrix (r : Fin m)
    (G : PolyMat (Fin m × Fin d) n) (z : Fin m × Fin d → ℝ) :
    evalPolyMatrix z (rowNumberPolyMatrix r G) =
      ∑a : Fin d, (z (r, a) • evalPolyMatrix z (partialPolyMatrix (r, a) G) -
        (d : ℝ)⁻¹ • evalPolyMatrix z (partialPolyMatrix (r, a) (partialPolyMatrix (r, a) G))) := by
  ext i j
  simp only [evalPolyMatrix_apply, rowNumberPolyMatrix_apply, rowNumberOperator,
    map_sum, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.smul_eval,
    Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    partialPolyMatrix_apply]

/-- The full row number operator on a noncommuting polynomial has its
true Gram direction and its kernel Hessian as two separate exact terms. -/
theorem eval_rowNumber_aeval_matrix (r : Fin m)
    (G : PolyMat (Fin m × Fin d) n) (z : Fin m × Fin d → ℝ) (p : ℝ[X]) :
    evalPolyMatrix z (rowNumberPolyMatrix r (aeval G p)) =
      matrixInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (rowNumberPolyMatrix r G)) -
        (d : ℝ)⁻¹ • ∑a : Fin d, matrixSecondInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (partialPolyMatrix (r, a) G)) := by
  rw [eval_rowNumberPolyMatrix, eval_rowNumberPolyMatrix, map_sum]
  simp only [eval_partial_aeval_matrix, eval_partial_aeval_matrix_twice,
    map_sub, map_smul, smul_add, Finset.sum_sub_distrib, Finset.smul_sum,
    Finset.sum_add_distrib]
  abel

theorem rowNumberPolyMatrix_mul (r : Fin m)
    (G H : PolyMat (Fin m × Fin d) n) :
    rowNumberPolyMatrix r (G * H) =
      rowNumberPolyMatrix r G * H + G * rowNumberPolyMatrix r H -
        (2 * (d : ℝ)⁻¹) • ∑a : Fin d,
          partialPolyMatrix (r, a) G * partialPolyMatrix (r, a) H := by
  apply Matrix.ext
  intro i j
  simp only [rowNumberPolyMatrix_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, partialPolyMatrix_apply]
  have hsum := map_sum (rowNumberLinear (m := m) r)
    (fun k : Fin n => G i k * H k j) Finset.univ
  change rowNumberOperator r (∑k : Fin n, G i k * H k j) =
    ∑k : Fin n, rowNumberOperator r (G i k * H k j) at hsum
  rw [hsum]
  simp only [rowNumberOperator_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.smul_sum, Finset.sum_comm]

/-- Exact Gaussian row-number chain rule on the whole actual response.
The source derivative is retained in the cross term. -/
theorem eval_rowNumber_matrix_polynomial_source (r : Fin m)
    (G H : PolyMat (Fin m × Fin d) n) (z : Fin m × Fin d → ℝ) (p : ℝ[X]) :
    evalPolyMatrix z (rowNumberPolyMatrix r (aeval G p * H)) =
      matrixInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (rowNumberPolyMatrix r G)) * evalPolyMatrix z H +
        aeval (evalPolyMatrix z G) p * evalPolyMatrix z (rowNumberPolyMatrix r H) -
        (d : ℝ)⁻¹ • (∑a : Fin d, matrixSecondInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (partialPolyMatrix (r, a) G)) * evalPolyMatrix z H) -
        (2 * (d : ℝ)⁻¹) • ∑a : Fin d,
          matrixInsertion (evalPolyMatrix z G) p (evalPolyMatrix z (partialPolyMatrix (r, a) G)) *
            evalPolyMatrix z (partialPolyMatrix (r, a) H) := by
  rw [rowNumberPolyMatrix_mul]
  simp only [map_sub, map_add, map_mul, map_smul, map_sum,
    eval_rowNumber_aeval_matrix, eval_aeval_matrix, eval_partial_aeval_matrix,
    sub_mul, smul_mul_assoc, Finset.sum_mul]
  abel

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
