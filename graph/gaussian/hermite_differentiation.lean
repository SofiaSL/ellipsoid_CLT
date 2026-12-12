import graph.gaussian.hermite_tensor
import random_matrix.hermite_contractions
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Raising and lowering of multivariate Gaussian Hermite tensors

Differentiation lowers the Hermite degree by one. Its Gaussian adjoint
raises the degree by one at the original coordinate variance 1/d. -/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GaussianMehler
variable {σ : Type*} [Fintype σ]

omit [Fintype σ] in
theorem pderiv_aeval_X (i j : σ) (P : ℝ[X]) :
    MvPolynomial.pderiv j (aeval (MvPolynomial.X i : MvPolynomial σ ℝ) P)=
      if j=i then aeval (MvPolynomial.X i) P.derivative else 0 := by
  rw [Derivation.map_aeval]
  by_cases h : j=i
  · subst j
    simp only [MvPolynomial.pderiv_X_self,smul_eq_mul,mul_one,ite_true]
  · have hi : i≠j:=Ne.symm h
    simp only [MvPolynomial.pderiv_X_of_ne hi,smul_zero,ite_eq_right h]

omit [Fintype σ] in
private theorem pderiv_prod_eq_zero {A : Type*} (s : Finset A)
    (f : A→ MvPolynomial σ ℝ) (i : σ) (h : ∀a∈s,MvPolynomial.pderiv i (f a)=0) :
    MvPolynomial.pderiv i (∏a∈s,f a)=0 := by
  induction s using Finset.induction_on with
  | empty =>simp only [Finset.prod_empty,MvPolynomial.pderiv_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,MvPolynomial.pderiv_mul,h a (Finset.mem_insert_self a s),
      ih (fun b hb=>h b (Finset.mem_insert_of_mem hb))]
    simp only [zero_mul,mul_zero,add_zero]

theorem hermiteTensorPolynomial_pderiv_eval (d : ℕ) (n : σ→ℕ) (x : σ→ℝ) (i : σ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i (hermiteTensorPolynomial d n))=
      (sampleHermite d (n i)).derivative.eval (x i)*
        ∏j∈Finset.univ.erase i,(sampleHermite d (n j)).eval (x j) := by
  have hz : MvPolynomial.pderiv i
      (∏j∈Finset.univ.erase i,aeval (MvPolynomial.X j : MvPolynomial σ ℝ) (sampleHermite d (n j)))=0 := by
    apply pderiv_prod_eq_zero
    intro j hj
    exact (pderiv_aeval_X j i _).trans (ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1))
  unfold hermiteTensorPolynomial
  rw [←Finset.mul_prod_erase Finset.univ
    (fun j : σ=>aeval (MvPolynomial.X j : MvPolynomial σ ℝ) (sampleHermite d (n j))) (Finset.mem_univ i),
    MvPolynomial.pderiv_mul,pderiv_aeval_X,hz]
  simp only [ite_true,mul_zero,add_zero,map_mul,map_prod]
  simp_rw [eval_aeval_X]

private theorem sum_update_degree (n : σ→ℕ) (i : σ) (k : ℕ) :
    (∑j : σ,Function.update n i k j)=k+∑j∈Finset.univ.erase i,n j := by
  rw [←Finset.add_sum_erase Finset.univ (Function.update n i k) (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _

private theorem hermiteTensor_update_eval (d : ℕ) (n : σ→ℕ) (i : σ) (k : ℕ) (x : σ→ℝ) :
    MvPolynomial.eval x (hermiteTensorPolynomial d (Function.update n i k))=
      (sampleHermite d k).eval (x i)*∏j∈Finset.univ.erase i,(sampleHermite d (n j)).eval (x j) := by
  rw [hermiteTensorPolynomial_eval,←Finset.mul_prod_erase Finset.univ
    (fun j=>(sampleHermite d (Function.update n i k j)).eval (x j)) (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Literal lowering at one original coordinate. -/
theorem pderiv_hermiteTensorPolynomial (d : ℕ) (n : σ→ℕ) (i : σ) :
    MvPolynomial.pderiv i (hermiteTensorPolynomial d n)=
      (n i : ℝ) •hermiteTensorPolynomial d (Function.update n i (n i-1)) := by
  apply MvPolynomial.funext
  intro x
  rw [hermiteTensorPolynomial_pderiv_eval,MvPolynomial.smul_eval,hermiteTensor_update_eval,
    sampleHermite_derivative,eval_mul,eval_C]
  ring

/-- Creation uses the same actual variance as the original source. -/
noncomputable def creationOperator (d : ℕ) (i : σ) :
    MvPolynomial σ ℝ→ₗ[ℝ]MvPolynomial σ ℝ where
  toFun P:=MvPolynomial.X i*P-(d : ℝ)⁻¹ •MvPolynomial.pderiv i P
  map_add' P Q:=by simp only [mul_add,map_add,smul_add];abel
  map_smul' c P:=by
    simp only [mul_smul_comm,Derivation.map_smul,smul_sub,smul_smul,RingHom.id_apply]
    rw [mul_comm (d : ℝ)⁻¹ c]

omit [Fintype σ] in
theorem creationOperator_eval (d : ℕ) (i : σ) (P : MvPolynomial σ ℝ) (x : σ→ℝ) :
    MvPolynomial.eval x (creationOperator d i P)=
      x i*MvPolynomial.eval x P-(d : ℝ)⁻¹*MvPolynomial.eval x (MvPolynomial.pderiv i P) := by
  simp only [creationOperator,LinearMap.coe_mk,AddHom.coe_mk,map_sub,map_mul,
    MvPolynomial.eval_X,MvPolynomial.smul_eval]

/-- Literal raising at one original coordinate. -/
theorem creation_hermiteTensorPolynomial (d : ℕ) (n : σ→ℕ) (i : σ) :
    creationOperator d i (hermiteTensorPolynomial d n)=
      hermiteTensorPolynomial d (Function.update n i (n i+1)) := by
  apply MvPolynomial.funext
  intro x
  rw [creationOperator_eval,hermiteTensor_update_eval,hermiteTensorPolynomial_pderiv_eval,
    sampleHermite_raising]
  rw [hermiteTensorPolynomial_eval,←Finset.mul_prod_erase Finset.univ
    (fun j=>(sampleHermite d (n j)).eval (x j)) (Finset.mem_univ i)]
  simp only [eval_sub,eval_mul,eval_X,eval_C]
  ring

theorem pderiv_mem_chaosSubmodule (d D : ℕ) (P : MvPolynomial σ ℝ)
    (hP : P∈chaosSubmodule d D) (i : σ) :
    MvPolynomial.pderiv i P∈chaosSubmodule d (D-1) := by
  have hmap : chaosSubmodule (σ:=σ) d D≤
      (chaosSubmodule d (D-1)).comap (MvPolynomial.pderiv i).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro Q ⟨n,hn,rfl⟩
    change MvPolynomial.pderiv i (hermiteTensorPolynomial d n)∈chaosSubmodule d (D-1)
    rw [pderiv_hermiteTensorPolynomial]
    by_cases hi : n i=0
    · simp only [hi,Nat.cast_zero,zero_smul]
      exact (chaosSubmodule d (D-1)).zero_mem
    · apply (chaosSubmodule d (D-1)).smul_mem
      apply Submodule.subset_span
      refine ⟨Function.update n i (n i-1),?_,rfl⟩
      have hs:=(Finset.add_sum_erase Finset.univ n (Finset.mem_univ i)).symm
      rw [sum_update_degree]
      omega
  exact hmap hP

theorem creation_mem_chaosSubmodule (d D : ℕ) (P : MvPolynomial σ ℝ)
    (hP : P∈chaosSubmodule d D) (i : σ) :
    creationOperator d i P∈chaosSubmodule d (D+1) := by
  have hmap : chaosSubmodule (σ:=σ) d D≤(chaosSubmodule d (D+1)).comap (creationOperator d i) := by
    apply Submodule.span_le.mpr
    rintro Q ⟨n,hn,rfl⟩
    change creationOperator d i (hermiteTensorPolynomial d n)∈chaosSubmodule d (D+1)
    rw [creation_hermiteTensorPolynomial]
    apply Submodule.subset_span
    refine ⟨Function.update n i (n i+1),?_,rfl⟩
    have hs:=(Finset.add_sum_erase Finset.univ n (Finset.mem_univ i)).symm
    rw [sum_update_degree]
    omega
  exact hmap hP

theorem pderiv_eq_zero_of_chaos_zero (d : ℕ) (P : MvPolynomial σ ℝ)
    (hP : P∈chaosSubmodule d 0) (i : σ) : MvPolynomial.pderiv i P=0 := by
  have hmap : chaosSubmodule (σ:=σ) d 0≤(MvPolynomial.pderiv i).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro Q ⟨n,hn,rfl⟩
    change MvPolynomial.pderiv i (hermiteTensorPolynomial d n)=0
    have hi : n i=0 := by
      have h:=Finset.single_le_sum (fun j hj=>Nat.zero_le (n j)) (Finset.mem_univ i)
      omega
    rw [pderiv_hermiteTensorPolynomial,hi]
    simp only [Nat.cast_zero,zero_smul]
  exact LinearMap.mem_ker.mp (hmap hP)

end EllipsoidFitting.Graph.GaussianMehler
