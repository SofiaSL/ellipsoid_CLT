import graph.mp.forced_recurrence
import graph.mp.orthogonal_window_criterion
import graph.finite.gap_interleaving

/-!
# Divided difference square

This module collects the following parts, each in its own section:

- `finite_jacobi_monic_action`: The actual monic MP polynomials applied to the finite Jacobi root. The available matrix size is an explicit bound on the polynomial index.
- `finite_jacobi_moments`: A finite matrix realizes each polynomial MP moment exactly once its size contains the polynomial's actual monic-basis support. This will transfer honest spectral polynomial bounds to limiting square m
- `iterated_divided_difference`: Actual finite all-order U divided-difference expansion
- `divided_difference_square`: Exact all-order Leibniz and U-square finite expansion
-/

/-! ## `finite_jacobi_monic_action` -/

section

/-! The actual monic MP polynomials applied to the finite Jacobi root.
The available matrix size is an explicit bound on the polynomial index. -/
open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

private theorem scalar_monic_recurrence (r γ x y z : ℝ) (n : ℕ) (hr : r^2=γ) :
    r^(n+1)*(r*x+(1+γ)*y+r*z)-(1+γ)*(r^(n+1)*y)-γ*(r^n*x)=
      r^(n+2)*z:=by
  rw [←hr]
  ring

 theorem mpFiniteJacobi_monic_action (N n : ℕ) {γ : ℝ}
    (hγ : 0≤γ) (hn : n≤ N) :
    (aeval (mpFiniteJacobi N γ) (mpMonicOrthogonal γ n)).mulVec (mpFiniteUnit N 0)=
      (Real.sqrt γ)^n • mpFiniteUnit N n:=by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [mpMonicOrthogonal_one,map_sub,aeval_X,aeval_C,
      Algebra.algebraMap_eq_smul_one,one_smul,sub_mulVec,one_mulVec,
      mpFiniteJacobi_mulVec_unit_zero,pow_one]
    module
  | more n ih0 ih1 =>
    have hn0 : n≤ N:=by omega
    have hn1 : n+1≤ N:=by omega
    have hnN : n< N:=by omega
    rw [mpMonicOrthogonal_add_two]
    simp only [map_sub,map_mul,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
    rw [sub_mulVec,←mulVec_mulVec,←mulVec_mulVec,ih1 hn1,ih0 hn0,
      mulVec_smul,sub_mulVec,smul_mulVec,one_mulVec,
      mpFiniteJacobi_mulVec_unit_succ N n hγ hnN,
      smul_mulVec,one_mulVec]
    ext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    convert scalar_monic_recurrence (Real.sqrt γ) γ
      (mpFiniteUnit N n i) (mpFiniteUnit N (n+1) i)
      (mpFiniteUnit N (n+2) i) n (Real.sq_sqrt hγ) using 1; ring

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `finite_jacobi_moments` -/

section

/-! A finite matrix realizes each polynomial MP moment exactly once its
size contains the polynomial's actual monic-basis support. This will
transfer honest spectral polynomial bounds to limiting square moments. -/
open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

 theorem mpFiniteJacobi_root_moment (N : ℕ) {γ : ℝ} (hγ : 0≤γ) (p : ℝ[X])
    (hN : ∀n∈((mpMonicBasis γ).repr p).support,n≤ N) :
    mpFiniteUnit N 0 ⬝ᵥ (aeval (mpFiniteJacobi N γ) p).mulVec (mpFiniteUnit N 0)=
      mpMomentFunctional γ p:=by
  let c:=(mpMonicBasis γ).repr p
  have hp:=mpMonicBasis_expansion γ p
  calc
    _=mpFiniteUnit N 0 ⬝ᵥ
        (aeval (mpFiniteJacobi N γ) (∑i∈c.support,C (c i)*mpMonicOrthogonal γ i)).mulVec
          (mpFiniteUnit N 0):=congrArg
            (fun q : ℝ[X]=>mpFiniteUnit N 0 ⬝ᵥ
              (aeval (mpFiniteJacobi N γ) q).mulVec (mpFiniteUnit N 0)) hp.symm
    _=∑i∈c.support,c i*(if i=0 then 1 else 0):=by
      rw [map_sum,sum_mulVec,dotProduct_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,←mulVec_mulVec,
        mpFiniteJacobi_monic_action N i hγ (hN i hi),smul_mulVec,one_mulVec,
        dotProduct_smul,dotProduct_smul,mpFiniteUnit_dotProduct N 0 i (by omega)]
      by_cases hiz : i=0
      · simp [hiz]
      · simp [hiz,Ne.symm hiz]
    _=c 0:=by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi;simp [hi]
      · intro hi;simp [Finsupp.notMem_support_iff.mp hi]
    _=_:=rfl

 theorem mpMomentFunctional_square_le_of_finite_jacobi_bound {γ B : ℝ}
    (hγ : 0≤γ) (p : ℝ[X])
    (hB : ∀N : ℕ,QFBound (aeval (mpFiniteJacobi N γ) (p^2)) B) :
    mpMomentFunctional γ (p^2)≤ B:=by
  let c:=(mpMonicBasis γ).repr (p^2)
  let N:=c.support.sup id
  have hN : ∀n∈((mpMonicBasis γ).repr (p^2)).support,n≤ N:=by
    intro n hn
    exact Finset.le_sup (f:=id) hn
  have hh:=(hB N).2 (mpFiniteUnit N 0)
  rw [mpFiniteJacobi_root_moment N hγ (p^2) hN,
    mpFiniteUnit_dotProduct N 0 0 (by omega),ite_eq_left rfl,mul_one] at hh
  exact (le_abs_self _).trans hh

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `iterated_divided_difference` -/

section

/-! # Actual finite all-order U divided-difference expansion

A literal list of nodes iterates the genuine polynomial quotient operator.
The constructed finite branch family gives its exact U-product expansion,
with one degree consumed per node and no distinct-node assumption.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPDividedDifference
open MPInverse

noncomputable def iteratedDifference : List ℝ → (ℝ[X] →ₗ[ℝ] ℝ[X])
  | [] => LinearMap.id
  | a::xs => (iteratedDifference xs).comp (differenceAt a)

theorem iteratedDifference_C_mul (xs : List ℝ) (c : ℝ) (p : ℝ[X]) :
    iteratedDifference xs (C c*p)=C c*iteratedDifference xs p := by
  rw [←Polynomial.smul_eq_C_mul,map_smul,Polynomial.smul_eq_C_mul]

noncomputable def mpBranchTerm (γ : ℝ) :
    (xs : List ℝ) → (n : ℕ) → DifferenceBranch xs.length n → ℝ[X]
  | [],n,_ => mpOrthogonal γ n
  | _::_,0,b => nomatch b
  | a::xs,n+1,b => C ((mpOrthogonal γ b.1.val).eval a)*mpBranchTerm γ xs (n-b.1.val) b.2

/-- Exact finite convolution over the actual recursive degree choices. -/
theorem mpIteratedDifference_expansion (γ : ℝ) (xs : List ℝ) (n : ℕ) :
    iteratedDifference xs (mpOrthogonal γ n)=
      ∑ b : DifferenceBranch xs.length n,mpBranchTerm γ xs n b := by
  induction xs generalizing n with
  | nil =>
    change mpOrthogonal γ n=∑ _b : DifferenceBranch 0 n,mpOrthogonal γ n
    let : Unique (DifferenceBranch 0 n) := inferInstanceAs (Unique Unit)
    rw [Fintype.sum_unique]
  | cons a xs ih =>
    cases n with
    | zero =>
      change iteratedDifference xs (differenceAt a (mpOrthogonal γ 0))=_
      have hz : differenceAt a (mpOrthogonal γ 0)=0 := by
        rw [mpOrthogonal_zero,←Polynomial.C_1,differenceAt_C]
      rw [hz,map_zero]
      exact (Finset.sum_eq_zero (fun b _ => nomatch b)).symm
    | succ n =>
      change iteratedDifference xs (differenceAt a (mpOrthogonal γ (n+1)))=
        ∑ b : (Σ i : Fin (n+1),DifferenceBranch xs.length (n-i.val)),
          C ((mpOrthogonal γ b.1.val).eval a)*mpBranchTerm γ xs (n-b.1.val) b.2
      rw [mpOrthogonal_difference_convolution,mpDifferenceConvolution,
        ←Fin.sum_univ_eq_sum_range
          (fun i : ℕ => C ((mpOrthogonal γ i).eval a)*mpOrthogonal γ (n-i)) (n+1),map_sum]
      simp only [iteratedDifference_C_mul]
      simp_rw [ih]
      rw [Fintype.sum_sigma]
      simp only [Finset.mul_sum]

/-- Every branch is literally a product of the listed U modes at the
original node list followed by the final evaluation node. -/
theorem mpBranchTerm_eval_product (γ : ℝ) (xs : List ℝ) (n : ℕ)
    (b : DifferenceBranch xs.length n) (y : ℝ) :
    (mpBranchTerm γ xs n b).eval y=
      (((differenceBranchDegrees xs.length n b).zip (xs++[y])).map
        (fun z : ℕ×ℝ => (mpOrthogonal γ z.1).eval z.2)).prod := by
  induction xs generalizing n with
  | nil => simp only [List.length_nil,mpBranchTerm,differenceBranchDegrees,List.nil_append,List.zip_cons_cons,
      List.zip_nil_left,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  | cons a xs ih =>
    cases n with
    | zero => exact nomatch b
    | succ n =>
      rcases b with ⟨i,b⟩
      simp only [mpBranchTerm,Polynomial.eval_mul,Polynomial.eval_C,List.length_cons,differenceBranchDegrees,
        List.cons_append,List.zip_cons_cons,List.map_cons,List.prod_cons]
      rw [ih]

end EllipsoidFitting.Graph.MPDividedDifference

end

/-! ## `divided_difference_square` -/

section

/-! # Exact all-order Leibniz and U-square finite expansion

An iterated quotient has one genuine overlap cut between the two factors.
The constructed square branch family has only polynomial size per node,
retains every original node, and has an exact total-degree budget.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPDividedDifference
open MPInverse

noncomputable def productDifferenceTerm : List ℝ → ℕ → ℝ[X] → ℝ[X] → ℝ[X]
  | [],_,p,q => p*q
  | a::xs,0,p,q => C (p.eval a)*iteratedDifference xs (differenceAt a q)
  | a::xs,j+1,p,q => productDifferenceTerm xs j (differenceAt a p) q

def differenceNode : List ℝ → ℝ → ℕ → ℝ
  | [],y,_ => y
  | a::_,_,0 => a
  | _::xs,y,j+1 => differenceNode xs y j

/-- The exact overlapping-node Leibniz sum has r+1 cuts for r quotients. -/
theorem iteratedDifference_mul (xs : List ℝ) (p q : ℝ[X]) :
    iteratedDifference xs (p*q)=
      ∑ j : Fin (xs.length+1),productDifferenceTerm xs j.val p q := by
  induction xs generalizing p q with
  | nil =>
    change p*q=∑ _j : Fin 1,p*q
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul]
  | cons a xs ih =>
    change iteratedDifference xs (differenceAt a (p*q))=_
    rw [differenceAt_mul,map_add,iteratedDifference_C_mul,ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,productDifferenceTerm]
    exact add_comm _ _

theorem productDifferenceTerm_eval (xs : List ℝ) (j : ℕ) (p q : ℝ[X]) (y : ℝ)
    (hj : j≤ xs.length) :
    (productDifferenceTerm xs j p q).eval y=
      (iteratedDifference (xs.take j) p).eval (differenceNode xs y j)*
        (iteratedDifference (xs.drop j) q).eval y := by
  induction xs generalizing j p q with
  | nil =>
    have hj0 : j=0 := by simpa only [List.length_nil,Nat.le_zero] using hj
    subst j
    simp only [productDifferenceTerm,differenceNode,List.take_zero,List.drop_zero,
      iteratedDifference,LinearMap.id_apply,Polynomial.eval_mul]
  | cons a xs ih =>
    cases j with
    | zero =>
      simp only [productDifferenceTerm,differenceNode,List.take_zero,List.drop_zero,
        iteratedDifference,LinearMap.id_apply,LinearMap.comp_apply,
        Polynomial.eval_mul,Polynomial.eval_C]
    | succ j =>
      have hj' : j≤ xs.length := by simp only [List.length_cons] at hj;omega
      simpa only [productDifferenceTerm,differenceNode,List.take_succ_cons,List.drop_succ_cons,
        iteratedDifference,LinearMap.comp_apply] using ih j (differenceAt a p) q hj'

abbrev SquareDifferenceBranch (xs : List ℝ) (n : ℕ) :=
  Σ j : Fin (xs.length+1),
    DifferenceBranch (xs.take j.val).length n × DifferenceBranch (xs.drop j.val).length n

noncomputable instance squareDifferenceBranchFintype (xs : List ℝ) (n : ℕ) :
    Fintype (SquareDifferenceBranch xs n) := by
  dsimp only [SquareDifferenceBranch]
  infer_instance

noncomputable def mpSquareBranchValue (γ : ℝ) (xs : List ℝ) (n : ℕ)
    (b : SquareDifferenceBranch xs n) (y : ℝ) : ℝ :=
  (mpBranchTerm γ (xs.take b.1.val) n b.2.1).eval (differenceNode xs y b.1.val)*
    (mpBranchTerm γ (xs.drop b.1.val) n b.2.2).eval y

/-- Exact finite U-square convolution. Different quotient nodes may
coincide, and the overlap node is retained in both factor expressions. -/
theorem mpIteratedDifference_square_expansion (γ : ℝ) (xs : List ℝ) (n : ℕ) (y : ℝ) :
    (iteratedDifference xs ((mpOrthogonal γ n)^2)).eval y=
      ∑ b : SquareDifferenceBranch xs n,mpSquareBranchValue γ xs n b y := by
  rw [pow_two,iteratedDifference_mul]
  simp only [Polynomial.eval_finsetSum]
  calc
    _=∑ j : Fin (xs.length+1),
        (iteratedDifference (xs.take j.val) (mpOrthogonal γ n)).eval (differenceNode xs y j.val)*
          (iteratedDifference (xs.drop j.val) (mpOrthogonal γ n)).eval y := by
      apply Finset.sum_congr rfl
      intro j _
      exact productDifferenceTerm_eval xs j.val _ _ y (by have h := j.isLt;omega)
    _=∑ j : Fin (xs.length+1),
        (∑ b : DifferenceBranch (xs.take j.val).length n,
          (mpBranchTerm γ (xs.take j.val) n b).eval (differenceNode xs y j.val))*
        (∑ b : DifferenceBranch (xs.drop j.val).length n,
          (mpBranchTerm γ (xs.drop j.val) n b).eval y) := by
      simp_rw [mpIteratedDifference_expansion,Polynomial.eval_finsetSum]
    _=_ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Fintype.sum_prod_type,mpSquareBranchValue,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]

/-- No arbitrary deletion-index or factorial multiplicity is present. -/
theorem squareDifferenceBranch_card_le (xs : List ℝ) (n : ℕ) :
    Nat.card (SquareDifferenceBranch xs n)≤(xs.length+1)*(n+1)^xs.length := by
  rw [Nat.card_sigma]
  have hlocal (j : Fin (xs.length+1)) :
      Nat.card (DifferenceBranch (xs.take j.val).length n ×
        DifferenceBranch (xs.drop j.val).length n)≤(n+1)^xs.length := by
    rw [Nat.card_prod]
    have ht := differenceBranch_card_le (xs.take j.val).length n
    have hd := differenceBranch_card_le (xs.drop j.val).length n
    have hlen := congrArg List.length (List.take_append_drop j.val xs)
    simp only [List.length_append] at hlen
    apply (Nat.mul_le_mul ht hd).trans_eq
    rw [←pow_add,hlen]
  calc
    _≤∑ _j : Fin (xs.length+1),(n+1)^xs.length :=
      Finset.sum_le_sum (fun j _ => hlocal j)
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

theorem squareDifferenceBranch_degree_budget (xs : List ℝ) (n : ℕ)
    (b : SquareDifferenceBranch xs n) :
    let L := differenceBranchDegrees (xs.take b.1.val).length n b.2.1
    let R := differenceBranchDegrees (xs.drop b.1.val).length n b.2.2
    (L++R).length=xs.length+2 ∧ (L++R).sum+xs.length=2*n := by
  dsimp only
  have ht := differenceBranchDegrees_length (xs.take b.1.val).length n b.2.1
  have hd := differenceBranchDegrees_length (xs.drop b.1.val).length n b.2.2
  have hs := differenceBranchDegrees_sum (xs.take b.1.val).length n b.2.1
  have hr := differenceBranchDegrees_sum (xs.drop b.1.val).length n b.2.2
  have hlen := congrArg List.length (List.take_append_drop b.1.val xs)
  simp only [List.length_append] at hlen
  simp only [List.length_append,List.sum_append]
  omega

end EllipsoidFitting.Graph.MPDividedDifference

end
