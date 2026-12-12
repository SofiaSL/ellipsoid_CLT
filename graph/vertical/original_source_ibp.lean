import graph.matrix_polynomial_insertion
import graph.product_gaussian_polynomial_ibp
import graph.centered.semicircle
import graph.offdiag.gram.trace.wick

/-!
# Original source ibp

This module collects the following parts, each in its own section:

- `matrix_polynomial_ibp`
- `sample_matrix_ibp`
- `original_source_ibp`
-/

/-! ## `matrix_polynomial_ibp` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianQuadratic

abbrev PolyMat (σ : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ)

noncomputable def evalPolyMatrix {σ : Type*} {n : ℕ} (z : σ → ℝ) : PolyMat σ n →ₐ[ℝ] Mat n :=
  (MvPolynomial.aeval z).mapMatrix

noncomputable def partialPolyMatrix {σ : Type*} {n : ℕ} (i : σ) :
    PolyMat σ n →ₗ[ℝ] PolyMat σ n :=
  (MvPolynomial.pderiv i).toLinearMap.mapMatrix

@[simp] theorem evalPolyMatrix_apply {σ : Type*} {n : ℕ} (z : σ → ℝ) (G : PolyMat σ n)
    (a b : Fin n) : evalPolyMatrix z G a b=MvPolynomial.eval z (G a b) := rfl

@[simp] theorem partialPolyMatrix_apply {σ : Type*} {n : ℕ} (i : σ) (G : PolyMat σ n)
    (a b : Fin n) : partialPolyMatrix i G a b=MvPolynomial.pderiv i (G a b) := rfl

theorem partialPolyMatrix_mul {σ : Type*} {n : ℕ} (i : σ) (G H : PolyMat σ n) :
    partialPolyMatrix i (G*H)=partialPolyMatrix i G*H+G*partialPolyMatrix i H := by
  apply Matrix.ext
  intro a b
  simp only [partialPolyMatrix_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,Derivation.leibniz,
    smul_eq_mul]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

@[simp] theorem partialPolyMatrix_one {σ : Type*} {n : ℕ} (i : σ) :
    partialPolyMatrix i (1 : PolyMat σ n)=0 := by
  ext a b
  simp only [partialPolyMatrix_apply,Matrix.one_apply,Matrix.zero_apply]
  split_ifs <;> simp only [MvPolynomial.pderiv_one,map_zero]

/-- The noncommuting matrix insertion is the actual derivative of every
matrix power, with its direction between the original left and right powers. -/
theorem eval_partial_matrix_pow {σ : Type*} {n : ℕ} (i : σ) (G : PolyMat σ n)
    (z : σ → ℝ) (r : ℕ) :
    evalPolyMatrix z (partialPolyMatrix i (G^r))=
      insertionWord (evalPolyMatrix z G) r (evalPolyMatrix z (partialPolyMatrix i G)) := by
  induction r with
  | zero => simp only [pow_zero,partialPolyMatrix_one,map_zero,insertionWord_zero,LinearMap.zero_apply]
  | succ r ih =>
    rw [pow_succ',partialPolyMatrix_mul,map_add,map_mul,map_mul,map_pow,ih,insertionWord_succ]

/-- Exact chain rule for the complete polynomial, before absolute values
or a Gaussian moment expansion. No commuting-direction assumption is used. -/
theorem eval_partial_aeval_matrix {σ : Type*} {n : ℕ} (i : σ) (G : PolyMat σ n)
    (z : σ → ℝ) (p : ℝ[X]) :
    evalPolyMatrix z (partialPolyMatrix i (aeval G p))=
      matrixInsertion (evalPolyMatrix z G) p (evalPolyMatrix z (partialPolyMatrix i G)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [map_add,LinearMap.add_apply,ihp,ihq]
  | monomial r a =>
      rw [aeval_monomial,matrixInsertion_monomial]
      simp only [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,
        LinearMap.smul_apply,eval_partial_matrix_pow]

theorem eval_aeval_matrix {σ : Type*} {n : ℕ} (G : PolyMat σ n)
    (z : σ → ℝ) (p : ℝ[X]) :
    evalPolyMatrix z (aeval G p)=aeval (evalPolyMatrix z G) p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add,ihp,ihq]
  | monomial r a =>
      simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,map_smul,map_mul,map_one,map_pow]

/-- Evaluation commutes with the full source response, not only its kernel. -/
theorem eval_aeval_matrix_mul {σ : Type*} {n : ℕ} (G H : PolyMat σ n)
    (z : σ → ℝ) (p : ℝ[X]) :
    evalPolyMatrix z (aeval G p*H)=aeval (evalPolyMatrix z G) p*evalPolyMatrix z H := by
  rw [map_mul,eval_aeval_matrix]

/-- Gaussian integration by parts on the whole noncommuting polynomial
response. Its two actual branches differentiate the kernel and the original
sample-dependent source, respectively. -/
theorem integral_coordinate_matrix_polynomial_source {k n : ℕ} (i : Fin k)
    (G H : PolyMat (Fin k) n) (p : ℝ[X]) (a b : Fin n) :
    (∫z : Fin k → ℝ,z i*(aeval (evalPolyMatrix z G) p*evalPolyMatrix z H) a b
      ∂standardGaussian k)=
      ∫z : Fin k → ℝ,
        (matrixInsertion (evalPolyMatrix z G) p (evalPolyMatrix z (partialPolyMatrix i G))*
            evalPolyMatrix z H+
          aeval (evalPolyMatrix z G) p*evalPolyMatrix z (partialPolyMatrix i H)) a b
        ∂standardGaussian k := by
  have h:=integral_coordinate_mul_eval i ((aeval G p*H) a b)
  convert h using 1
  · apply integral_congr_ae
    filter_upwards [] with z
    rw [←eval_aeval_matrix_mul]
    rfl
  · apply integral_congr_ae
    filter_upwards [] with z
    rw [←eval_partial_aeval_matrix]
    change _=evalPolyMatrix z (partialPolyMatrix i (aeval G p*H)) a b
    rw [partialPolyMatrix_mul,map_add,map_mul,map_mul,eval_aeval_matrix]


end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `sample_matrix_ibp` -/

section

open Matrix Polynomial MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP

variable {d m : ℕ}

private theorem integrable_sample_eval (P : MvPolynomial (Fin m × Fin d) ℝ) :
    Integrable (fun v : Fin m → Fin d → ℝ=>MvPolynomial.eval (fun x=>v x.1 x.2) P)
      (gaussianSample d m) :=
  IsPolyFn.integrable ⟨P,fun _=>rfl⟩

private theorem sample_eval_monomial (s : (Fin m × Fin d) →₀ ℕ) (a : ℝ)
    (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun x=>v x.1 x.2) (MvPolynomial.monomial s a)=
      a*∏x : Fin m × Fin d,v x.1 x.2^s x := by
  rw [MvPolynomial.eval_monomial]
  congr 1
  exact Finsupp.prod_fintype s (fun x n=>v x.1 x.2^n) (fun _=>pow_zero _)

private theorem integral_sample_eval_monomial (s : (Fin m × Fin d) →₀ ℕ) (a : ℝ) :
    (∫v : Fin m → Fin d → ℝ,
      MvPolynomial.eval (fun x=>v x.1 x.2) (MvPolynomial.monomial s a) ∂gaussianSample d m)=
      a*∏x : Fin m × Fin d,centeredGaussianMoment ((d : ℝ)⁻¹) (s x) := by
  simp only [sample_eval_monomial,integral_const_mul]
  congr 1
  simpa only [gaussianMonomialMoment,NNReal.coe_inv,NNReal.coe_natCast] using
    integral_sample_monomial s

private theorem centeredGaussianMoment_step (ν : ℝ) (n : ℕ) :
    centeredGaussianMoment ν (n+1)=ν*(n : ℝ)*centeredGaussianMoment ν (n-1) := by
  cases n with
  | zero => simp only [centeredGaussianMoment,Nat.cast_zero,mul_zero,zero_mul]
  | succ n => simp only [Nat.add_sub_cancel,centeredGaussianMoment]

/-- Coordinate integration by parts for the actual normalized sample law,
including its literal variance1/d and every original source coordinate. -/
theorem integral_sample_coordinate_mul_eval (i : Fin m × Fin d)
    (P : MvPolynomial (Fin m × Fin d) ℝ) :
    (∫v : Fin m → Fin d → ℝ,v i.1 i.2*MvPolynomial.eval (fun x=>v x.1 x.2) P
      ∂gaussianSample d m)=
      (d : ℝ)⁻¹*(∫v : Fin m → Fin d → ℝ,
        MvPolynomial.eval (fun x=>v x.1 x.2) (MvPolynomial.pderiv i P) ∂gaussianSample d m) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    have hm : (fun v : Fin m → Fin d → ℝ=>
        v i.1 i.2*MvPolynomial.eval (fun x=>v x.1 x.2) (MvPolynomial.monomial s a))=
        fun v=>MvPolynomial.eval (fun x=>v x.1 x.2)
          (MvPolynomial.monomial (s+Finsupp.single i 1) a) := by
      funext v
      simp only [sample_eval_monomial,Finsupp.add_apply,pow_add,Finset.prod_mul_distrib]
      have hs : (∏j : Fin m × Fin d,v j.1 j.2^(Finsupp.single i 1) j)=v i.1 i.2 := by
        simp [Finsupp.single_apply]
      rw [hs]
      ring
    rw [hm,integral_sample_eval_monomial,MvPolynomial.pderiv_monomial,
      integral_sample_eval_monomial]
    let sp : (Fin m × Fin d) →₀ ℕ:=s+Finsupp.single i 1
    let sm : (Fin m × Fin d) →₀ ℕ:=s-Finsupp.single i 1
    change a*(∏j : Fin m × Fin d,centeredGaussianMoment ((d : ℝ)⁻¹) (sp j))=
      (d : ℝ)⁻¹*((a*(s i : ℝ))*(∏j : Fin m × Fin d,centeredGaussianMoment ((d : ℝ)⁻¹) (sm j)))
    have ho : (∏j∈Finset.univ.erase i,centeredGaussianMoment ((d : ℝ)⁻¹) (sp j))=
        ∏j∈Finset.univ.erase i,centeredGaussianMoment ((d : ℝ)⁻¹) (sm j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j≠i:=(Finset.mem_erase.mp hj).1
      simp only [sp,sm,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,
        ite_eq_right hji.symm,Nat.add_zero,Nat.sub_zero]
    rw [←Finset.mul_prod_erase Finset.univ
        (fun j : Fin m × Fin d=>centeredGaussianMoment ((d : ℝ)⁻¹) (sp j)) (Finset.mem_univ i),
      ←Finset.mul_prod_erase Finset.univ
        (fun j : Fin m × Fin d=>centeredGaussianMoment ((d : ℝ)⁻¹) (sm j)) (Finset.mem_univ i),ho]
    simp only [sp,sm,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same]
    rw [centeredGaussianMoment_step]
    ring
  | add P Q hP hQ =>
    have hleft (R : MvPolynomial (Fin m × Fin d) ℝ) :
        Integrable (fun v : Fin m → Fin d → ℝ=>
          v i.1 i.2*MvPolynomial.eval (fun x=>v x.1 x.2) R) (gaussianSample d m) :=
      (IsPolyFn.coord i.1 i.2).mul ⟨R,fun _=>rfl⟩ |>.integrable
    simp only [map_add,mul_add]
    rw [integral_add (hleft P) (hleft Q),
      integral_add (integrable_sample_eval (MvPolynomial.pderiv i P))
        (integrable_sample_eval (MvPolynomial.pderiv i Q)),hP,hQ,mul_add]

/-- Whole-response Gaussian chain rule at the actual normalized Gaussian
sample. The derivative branch is precisely the real matrix insertion. -/
theorem integral_sample_matrix_polynomial_source {n : ℕ} (i : Fin m × Fin d)
    (G H : PolyMat (Fin m × Fin d) n) (p : ℝ[X]) (a b : Fin n) :
    (∫v : Fin m → Fin d → ℝ,
      v i.1 i.2*(aeval (evalPolyMatrix (fun x=>v x.1 x.2) G) p*
        evalPolyMatrix (fun x=>v x.1 x.2) H) a b ∂gaussianSample d m)=
      (d : ℝ)⁻¹*(∫v : Fin m → Fin d → ℝ,
        (matrixInsertion (evalPolyMatrix (fun x=>v x.1 x.2) G) p
            (evalPolyMatrix (fun x=>v x.1 x.2) (partialPolyMatrix i G))*
          evalPolyMatrix (fun x=>v x.1 x.2) H+
          aeval (evalPolyMatrix (fun x=>v x.1 x.2) G) p*
            evalPolyMatrix (fun x=>v x.1 x.2) (partialPolyMatrix i H)) a b ∂gaussianSample d m) := by
  have h:=integral_sample_coordinate_mul_eval i ((aeval G p*H) a b)
  convert h using 1
  · apply integral_congr_ae
    filter_upwards [] with v
    rw [←eval_aeval_matrix_mul]
    rfl
  · congr 1
    apply integral_congr_ae
    filter_upwards [] with v
    rw [←eval_partial_aeval_matrix]
    change _=evalPolyMatrix (fun x=>v x.1 x.2) (partialPolyMatrix i (aeval G p*H)) a b
    rw [partialPolyMatrix_mul,map_add,map_mul,map_mul,eval_aeval_matrix]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP

/-- An actual offdiagonal quadratic Gaussian factor opens two derivatives,
with the exact normalized variance square and no receiver hypothesis. -/
theorem integral_sample_distinct_coordinate_mul_eval {d m : ℕ}
    (i j : Fin m × Fin d) (hij : i≠j) (P : MvPolynomial (Fin m × Fin d) ℝ) :
    (∫v : Fin m → Fin d → ℝ,
      (v i.1 i.2*v j.1 j.2)*MvPolynomial.eval (fun x=>v x.1 x.2) P ∂gaussianSample d m)=
      ((d : ℝ)⁻¹)^2*(∫v : Fin m → Fin d → ℝ,
        MvPolynomial.eval (fun x=>v x.1 x.2)
          (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) ∂gaussianSample d m) := by
  have h:=integral_sample_coordinate_mul_eval i (MvPolynomial.X j*P)
  simp only [map_mul,MvPolynomial.eval_X,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,
    Pi.single_apply,ite_eq_right hij.symm,zero_mul,zero_add] at h
  simp_rw [←mul_assoc] at h
  rw [integral_sample_coordinate_mul_eval j (MvPolynomial.pderiv i P)] at h
  exact h.trans (by ring)

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `original_source_ibp` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram ProperRecursion OriginalEstimatesProof

variable {d m : ℕ}

/-- The original offdiagonal feature Gram, as a literal coordinate polynomial. -/
noncomputable def offdiagGramPolynomial (d m : ℕ) : PolyMat (Fin m × Fin d) m :=
  fun s t=>∑a : Fin d,∑b : Fin d,if a=b then 0 else
    MvPolynomial.X (s,a)*MvPolynomial.X (s,b)*MvPolynomial.X (t,a)*MvPolynomial.X (t,b)

theorem offdiagGramPolynomial_eval (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun x=>v x.1 x.2) (offdiagGramPolynomial d m)=offdiagGram v := by
  apply Matrix.ext
  intro s t
  simp only [evalPolyMatrix_apply,offdiagGramPolynomial,map_sum,offdiagGram_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp only [map_zero,map_mul,MvPolynomial.eval_X]

/-- The actual signed framed source is not replaced by an independent matrix. -/
noncomputable def originalConstraintPolynomial (H : FramedCombination) (r : Fin m) :
    MvPolynomial (Fin m × Fin d) ℝ :=
  ∑a : Fin d,∑b : Fin d,
    MvPolynomial.X (r,a)*framedPolynomial d m H a b*MvPolynomial.X (r,b)

theorem originalConstraintPolynomial_eval (H : FramedCombination) (r : Fin m)
    (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun x=>v x.1 x.2) (originalConstraintPolynomial H r)=
      constraintMap v (evaluateFramed v H) r := by
  simp only [originalConstraintPolynomial,map_sum,map_mul,MvPolynomial.eval_X,framedPolynomial_eval,
    constraintMap_apply,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Complete polynomial source response, with the original common kernel. -/
noncomputable def originalResponsePolynomial (H : FramedCombination) (p : ℝ[X]) (r : Fin m) :
    MvPolynomial (Fin m × Fin d) ℝ :=
  ∑s : Fin m,(aeval (offdiagGramPolynomial d m) p) r s*originalConstraintPolynomial H s

theorem originalResponsePolynomial_eval (H : FramedCombination) (p : ℝ[X]) (r : Fin m)
    (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun x=>v x.1 x.2) (originalResponsePolynomial H p r)=
      (aeval (offdiagGram v) p*ᵥconstraintMap v (evaluateFramed v H)) r := by
  simp only [originalResponsePolynomial,map_sum,map_mul,originalConstraintPolynomial_eval,
    Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  have he:=congrArg (fun G : Mat m=>G r s)
    (eval_aeval_matrix (offdiagGramPolynomial d m) (fun x=>v x.1 x.2) p)
  simpa only [evalPolyMatrix_apply,offdiagGramPolynomial_eval] using he

/-- Literal offdiagonal lifted source, opened against any polynomial test.
All derivatives hitting the original source and other response copies are
retained inside the displayed second derivative. -/
theorem integral_offdiagLift_original_response_mul_test (H : FramedCombination) (p : ℝ[X])
    (Q : MvPolynomial (Fin m × Fin d) ℝ) (a b : Fin d) (hab : a≠b) :
    (∫v : Fin m → Fin d → ℝ,
      offdiagLift v (aeval (offdiagGram v) p*ᵥconstraintMap v (evaluateFramed v H)) a b*
        MvPolynomial.eval (fun x=>v x.1 x.2) Q ∂gaussianSample d m)=
      ((d : ℝ)⁻¹)^2*∑r : Fin m,∫v : Fin m → Fin d → ℝ,
        MvPolynomial.eval (fun x=>v x.1 x.2)
          (MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a)
            (originalResponsePolynomial H p r*Q))) ∂gaussianSample d m := by
  let W:=originalResponsePolynomial (d:=d) (m:=m) H p
  have hint (r : Fin m) : Integrable (fun v : Fin m → Fin d → ℝ=>
      (v r a*v r b)*MvPolynomial.eval (fun x=>v x.1 x.2) (W r*Q)) (gaussianSample d m) :=
    (((IsPolyFn.coord r a).mul (IsPolyFn.coord r b)).mul
      ⟨W r*Q,fun _=>rfl⟩).integrable
  calc
    _=∫v : Fin m → Fin d → ℝ,∑r : Fin m,
        (v r a*v r b)*MvPolynomial.eval (fun x=>v x.1 x.2) (W r*Q) ∂gaussianSample d m := by
      apply integral_congr_ae
      filter_upwards [] with v
      simp only [offdiagLift_apply,SeedAlgebra.seedOffDiag,ite_eq_right hab,liftMap_apply,
        Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,Finset.sum_mul,map_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [show W r=originalResponsePolynomial H p r from rfl,originalResponsePolynomial_eval]
      ring
    _=∑r : Fin m,∫v : Fin m → Fin d → ℝ,
        (v r a*v r b)*MvPolynomial.eval (fun x=>v x.1 x.2) (W r*Q) ∂gaussianSample d m :=
      integral_finsetSum _ (fun r _=>hint r)
    _=∑r : Fin m,((d : ℝ)⁻¹)^2*(∫v : Fin m → Fin d → ℝ,
        MvPolynomial.eval (fun x=>v x.1 x.2)
          (MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) (W r*Q))) ∂gaussianSample d m) := by
      apply Finset.sum_congr rfl
      intro r _
      exact integral_sample_distinct_coordinate_mul_eval (r,a) (r,b)
        (fun h=>hab (congrArg Prod.snd h)) (W r*Q)
    _=_ := (Finset.mul_sum _ _ _).symm

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
