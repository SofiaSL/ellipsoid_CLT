import graph.mp.orthogonal_window_criterion
import graph.mp.divided_difference_square

/-!
# Divided difference mixed nodes

This module collects the following parts, each in its own section:

- `propagator_product_linearization`: Exact clean-segment product cancellation
- `propagator_clean_product_bound`: Polynomial attachment loss for arbitrary clean propagator products
- `divided_difference_grouped_moments`: Independent node moments of the actual square-mode branches
- `divided_difference_mixed_nodes`: Mixed MP-functional and fixed-aspect node algebra
-/

/-! ## `propagator_product_linearization` -/

section

/-! # Exact clean-segment product cancellation

The original shifted propagators have a positive finite product formula.
Applying the canonical MP functional retains the signs of its exact first
moments, allowing later attachment operators to pay polynomial degree losses.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

/-- The addition law keeps the original variance coefficient. -/
theorem mpOrthogonal_addition (γ : ℝ) (n m : ℕ) :
    mpOrthogonal γ (n+m+2)=mpOrthogonal γ (n+1)*mpOrthogonal γ (m+1)-
      C γ*mpOrthogonal γ n*mpOrthogonal γ m := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [Nat.add_zero,mpOrthogonal_add_two]
    simp only [Nat.zero_add,mpOrthogonal_zero,mpOrthogonal_one,mul_one]
    ring
  | one =>
    rw [show n+1+2=(n+1)+2 by omega,mpOrthogonal_add_two γ (n+1),
      mpOrthogonal_add_two γ n,mpOrthogonal_add_two γ 0]
    simp only [Nat.zero_add,mpOrthogonal_zero,mpOrthogonal_one,mul_one]
    ring
  | more m ih0 ih1 =>
    rw [show n+(m+2)+2=(n+m+2)+2 by omega,mpOrthogonal_add_two γ (n+m+2),
      show n+m+2+1=n+(m+1)+2 by omega,ih1,ih0,
      mpOrthogonal_add_two γ (m+1),mpOrthogonal_add_two γ m]
    ring

/-- Each clean product is a finite sum of propagators with compensated
variance powers, without a baseline exponential coefficient bound. -/
theorem mpOrthogonal_mul_expand (γ : ℝ) (n m : ℕ) (hnm : n ≤ m) :
    mpOrthogonal γ n*mpOrthogonal γ m=
      ∑ j∈Finset.range (n+1),C (γ^j)*mpOrthogonal γ (n+m-2*j) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hm : n ≤ m := by omega
      have hadd := mpOrthogonal_addition γ n m
      have hprod : mpOrthogonal γ (n+1)*mpOrthogonal γ (m+1)=
          mpOrthogonal γ (n+m+2)+C γ*(mpOrthogonal γ n*mpOrthogonal γ m) := by
        rw [hadd];ring
      rw [hprod,ih m hm]
      conv_rhs => rw [Finset.sum_range_succ']
      have hterm : ∀ j∈Finset.range (n+1),
          C (γ^(j+1))*mpOrthogonal γ (n+1+(m+1)-2*(j+1))=
            C γ*(C (γ^j)*mpOrthogonal γ (n+m-2*j)) := by
        intro j hj
        have hjn := Finset.mem_range.mp hj
        rw [show n+1+(m+1)-2*(j+1)=n+m-2*j by omega,pow_succ,map_mul]
        ring
      rw [Finset.sum_congr rfl hterm,←Finset.mul_sum]
      simp only [mul_zero,Nat.sub_zero,pow_zero,map_one,one_mul]
      rw [show n+1+(m+1)=n+m+2 by omega]
      ring

/-- First moments of the shifted propagator alternate exactly. -/
@[simp] theorem mpMomentFunctional_propagator (γ : ℝ) (n : ℕ) :
    mpMomentFunctional γ (mpOrthogonal γ n)=(-γ)^n := by
  induction n with
  | zero =>
    simp only [mpOrthogonal_zero,pow_zero]
    simpa only [mpMonicOrthogonal_zero,ite_true] using mpMomentFunctional_basis γ 0
  | succ n ih =>
    have hh := mpMomentFunctional_basis γ (n+1)
    rw [mpMonicOrthogonal_eq_propagator,map_add,mpMomentFunctional_C_mul,ih] at hh
    simp only [show n+1≠0 by omega,ite_false] at hh
    rw [pow_succ]
    nlinarith only [hh]

/-- A closed signed finite expression for two actual clean propagators. -/
theorem mpMomentFunctional_propagator_product (γ : ℝ) (n m : ℕ) (hnm : n ≤ m) :
    mpMomentFunctional γ (mpOrthogonal γ n*mpOrthogonal γ m)=
      ∑ j∈Finset.range (n+1),γ^j*(-γ)^(n+m-2*j) := by
  rw [mpOrthogonal_mul_expand γ n m hnm,map_sum]
  simp only [mpMomentFunctional_C_mul,mpMomentFunctional_propagator]

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `propagator_clean_product_bound` -/

section

/-! # Polynomial attachment loss for arbitrary clean propagator products

The proof follows the actual Clebsch--Gordan recursion. At every branch,
the variance power compensates exactly for the two lost degrees. Therefore
each attachment costs at most total degree plus one, while the full square
root variance decay is retained. No exponential coefficient bound is used.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

/-- The original positive product rule in symmetric degree form. -/
theorem mpOrthogonal_mul_expand_min (γ : ℝ) (n m : ℕ) :
    mpOrthogonal γ n*mpOrthogonal γ m=
      ∑ j∈Finset.range (min n m+1),C (γ^j)*mpOrthogonal γ (n+m-2*j) := by
  by_cases h : n ≤ m
  · simpa only [min_eq_left h] using mpOrthogonal_mul_expand γ n m h
  · have hm : m ≤ n := by omega
    rw [mul_comm]
    simpa only [min_eq_right hm,Nat.add_comm] using mpOrthogonal_mul_expand γ m n hm

private theorem clean_product_bound_aux (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ns : List ℕ) (m : ℕ) :
    |mpMomentFunctional γ
      (mpOrthogonal γ m*(ns.map (mpOrthogonal γ)).prod)| ≤ (((1+(m+ns.sum) : ℕ) : ℝ)^ns.length)*
        (Real.sqrt γ)^(m+ns.sum) := by
  let s := Real.sqrt γ
  have hs0 : 0 ≤ s := Real.sqrt_nonneg γ
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hγ1
  have hsq : s^2=γ := Real.sq_sqrt hγ
  have hγs : γ ≤ s := by nlinarith
  induction ns generalizing m with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one,List.sum_nil,Nat.add_zero,
      List.length_nil,pow_zero,one_mul,mpMomentFunctional_propagator,abs_pow,abs_neg,
      abs_of_nonneg hγ]
    exact pow_le_pow_left₀ hγ hγs m
  | cons n ns ih =>
    let T := m+(n+ns.sum)
    have hT : m+n+ns.sum=T := by dsimp [T];omega
    simp only [List.map_cons,List.prod_cons,List.sum_cons,List.length_cons]
    change |mpMomentFunctional γ
      (mpOrthogonal γ m*(mpOrthogonal γ n*(ns.map (mpOrthogonal γ)).prod))| ≤ (((1+T : ℕ) : ℝ)^(ns.length+1))*s^T
    have hexpand :
        mpOrthogonal γ m*(mpOrthogonal γ n*(ns.map (mpOrthogonal γ)).prod)=
          ∑ j∈Finset.range (min m n+1),C (γ^j)*
            (mpOrthogonal γ (m+n-2*j)*(ns.map (mpOrthogonal γ)).prod) := by
      rw [←mul_assoc,mpOrthogonal_mul_expand_min,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc]
    have hterm (j : ℕ) (hj : j∈Finset.range (min m n+1)) :
        |γ^j*mpMomentFunctional γ
          (mpOrthogonal γ (m+n-2*j)*(ns.map (mpOrthogonal γ)).prod)| ≤ (((1+T : ℕ) : ℝ)^ns.length)*s^T := by
      have hjmin : j ≤ min m n := by have hh:=Finset.mem_range.mp hj;omega
      have hjm : j ≤ m := hjmin.trans (Nat.min_le_left _ _)
      have hjn : j ≤ n := hjmin.trans (Nat.min_le_right _ _)
      have hdegrees : 2*j+((m+n-2*j)+ns.sum)=T := by dsimp [T];omega
      have hrest : (m+n-2*j)+ns.sum ≤ T := by omega
      have hcompensate : γ^j*s^((m+n-2*j)+ns.sum)=s^T := by
        rw [←hsq,←pow_mul,←pow_add,hdegrees]
      have hbase : (((1+((m+n-2*j)+ns.sum) : ℕ) : ℝ)) ≤ ((1+T : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_left hrest 1
      have hp : (((1+((m+n-2*j)+ns.sum) : ℕ) : ℝ)^ns.length) ≤ (((1+T : ℕ) : ℝ)^ns.length) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
      rw [abs_mul,abs_of_nonneg (pow_nonneg hγ j)]
      calc
        _ ≤ γ^j*((((1+((m+n-2*j)+ns.sum) : ℕ) : ℝ)^ns.length)*
            s^((m+n-2*j)+ns.sum)) :=
          mul_le_mul_of_nonneg_left (ih (m+n-2*j)) (pow_nonneg hγ j)
        _=((((1+((m+n-2*j)+ns.sum) : ℕ) : ℝ)^ns.length))*
            (γ^j*s^((m+n-2*j)+ns.sum)) := by ring
        _=((((1+((m+n-2*j)+ns.sum) : ℕ) : ℝ)^ns.length))*s^T := by
          rw [hcompensate]
        _ ≤ _ := mul_le_mul_of_nonneg_right hp (pow_nonneg hs0 T)
    calc
      _=|∑ j∈Finset.range (min m n+1),γ^j*mpMomentFunctional γ
          (mpOrthogonal γ (m+n-2*j)*(ns.map (mpOrthogonal γ)).prod)| := by
        rw [hexpand,map_sum]
        simp only [mpMomentFunctional_C_mul]
      _ ≤ ∑ j∈Finset.range (min m n+1),|γ^j*mpMomentFunctional γ
          (mpOrthogonal γ (m+n-2*j)*(ns.map (mpOrthogonal γ)).prod)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j∈Finset.range (min m n+1),(((1+T : ℕ) : ℝ)^ns.length)*s^T :=
        Finset.sum_le_sum hterm
      _=((min m n+1 : ℕ) : ℝ)*((((1+T : ℕ) : ℝ)^ns.length)*s^T) := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      _ ≤ ((1+T : ℕ) : ℝ)*((((1+T : ℕ) : ℝ)^ns.length)*s^T) := by
        have hc : ((min m n+1 : ℕ) : ℝ) ≤ ((1+T : ℕ) : ℝ) := by
          have hh : min m n+1 ≤ 1+T := by
            have hm := Nat.min_le_left m n
            dsimp [T]
            omega
          exact_mod_cast hh
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      _=_ := by rw [pow_succ];ring

/-- Every finite clean product pays polynomial total degree per factor and
retains square-root variance decay in its entire degree. The assertion also
covers the empty list, zero degree factors, and zero variance. -/
theorem mpMomentFunctional_propagator_list_abs_le (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (ns : List ℕ) :
    |mpMomentFunctional γ ((ns.map (mpOrthogonal γ)).prod)| ≤ (((1+ns.sum : ℕ) : ℝ)^ns.length)*(Real.sqrt γ)^ns.sum := by
  simpa only [mpOrthogonal_zero,one_mul,Nat.zero_add] using
    clean_product_bound_aux γ hγ hγ1 ns 0

/-- A finite indexed version uses the same actual product, with no ordering
or degree-count hypothesis supplied by the caller. -/
theorem mpMomentFunctional_propagator_fin_abs_le (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) {r : ℕ} (ns : Fin r → ℕ) :
    |mpMomentFunctional γ (∏ i,mpOrthogonal γ (ns i))| ≤ (((1+(∑ i,ns i) : ℕ) : ℝ)^r)*(Real.sqrt γ)^(∑ i,ns i) := by
  simpa only [List.map_ofFn,List.prod_ofFn,List.sum_ofFn,List.length_ofFn,Function.comp_apply] using
    mpMomentFunctional_propagator_list_abs_le γ hγ hγ1 (List.ofFn ns)

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `divided_difference_grouped_moments` -/

section

/-! # Independent node moments of the actual square-mode branches

The overlap combines only the final left mode and the first right mode.
Other nodes retain their separate moment functionals. This is a bound on
literal grouped mode products; identifying an actual graph attachment sum
with these groups remains a separate combinatorial statement.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPDividedDifference
open MPInverse

def overlapDegreeGroups : List ℕ → List ℕ → List (List ℕ)
  | [],R => R.map (fun n => [n])
  | [l],[] => [[l]]
  | [l],r::R => [l,r]::R.map (fun n => [n])
  | l::m::L,R => [l]::overlapDegreeGroups (m::L) R

private theorem singletonGroups_flatten (ns : List ℕ) :
    (ns.map (fun n => [n])).flatten=ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.map_cons,List.flatten_cons,List.singleton_append,ih]

theorem overlapDegreeGroups_flatten (L R : List ℕ) :
    (overlapDegreeGroups L R).flatten=L++R := by
  induction L generalizing R with
  | nil => simp only [overlapDegreeGroups,singletonGroups_flatten,List.nil_append]
  | cons l L ih =>
    cases L with
    | nil =>
      cases R with
      | nil => rfl
      | cons r R => simp only [overlapDegreeGroups,List.flatten_cons,singletonGroups_flatten,
          List.cons_append,List.nil_append]
    | cons m L =>
      simp only [overlapDegreeGroups,List.flatten_cons,ih,List.cons_append,List.nil_append]

theorem overlapDegreeGroups_length (L R : List ℕ) (hL : L ≠ []) (hR : R ≠ []) :
    (overlapDegreeGroups L R).length+1=L.length+R.length := by
  induction L generalizing R with
  | nil => exact False.elim (hL rfl)
  | cons l L ih =>
    cases L with
    | nil =>
      cases R with
      | nil => exact False.elim (hR rfl)
      | cons r R => simp only [overlapDegreeGroups,List.length_cons,List.length_map,List.length_nil];omega
    | cons m L =>
      have hh := ih R (by simp) hR
      simp only [overlapDegreeGroups,List.length_cons] at *
      omega

noncomputable def groupedCleanMoment (γ : ℝ) : List (List ℕ) → ℝ
  | [] => 1
  | ns::gs => mpMomentFunctional γ ((ns.map (mpOrthogonal γ)).prod)*groupedCleanMoment γ gs

/-- Independent moments retain decay in every mode's degree. The bound
uses only the genuine total degree of the supplied mode lists. -/
theorem groupedCleanMoment_abs_le (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (gs : List (List ℕ)) (L : ℕ) (hL : gs.flatten.sum ≤ L) :
    |groupedCleanMoment γ gs| ≤ ((1+L : ℕ) : ℝ)^gs.flatten.length*
      (Real.sqrt γ)^gs.flatten.sum := by
  induction gs with
  | nil => simp only [groupedCleanMoment,List.flatten_nil,List.length_nil,List.sum_nil,
      pow_zero,mul_one,abs_one,le_refl]
  | cons ns gs ih =>
    have hsum : (ns::gs).flatten.sum=ns.sum+gs.flatten.sum := by
      simp only [List.flatten_cons,List.sum_append]
    have hhead : ns.sum ≤ L := by omega
    have htail : gs.flatten.sum ≤ L := by omega
    have hp := mpMomentFunctional_propagator_list_abs_le γ hγ hγ1 ns
    have hb : (((1+ns.sum : ℕ) : ℝ)^ns.length) ≤ (((1+L : ℕ) : ℝ)^ns.length) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.add_le_add_left hhead 1) _
    have hp' : |mpMomentFunctional γ ((ns.map (mpOrthogonal γ)).prod)| ≤
        (((1+L : ℕ) : ℝ)^ns.length)*(Real.sqrt γ)^ns.sum :=
      hp.trans (mul_le_mul_of_nonneg_right hb (pow_nonneg (Real.sqrt_nonneg _) _))
    simp only [groupedCleanMoment,abs_mul,List.flatten_cons,List.length_append,List.sum_append]
    calc
      _ ≤ ((((1+L : ℕ) : ℝ)^ns.length)*(Real.sqrt γ)^ns.sum)*
          ((((1+L : ℕ) : ℝ)^gs.flatten.length)*(Real.sqrt γ)^gs.flatten.sum) :=
        mul_le_mul hp' (ih htail) (abs_nonneg _) (by positivity)
      _=_ := by rw [pow_add,pow_add];ring

def squareBranchDegreeGroups (xs : List ℝ) (n : ℕ) (b : SquareDifferenceBranch xs n) :
    List (List ℕ) :=
  overlapDegreeGroups
    (differenceBranchDegrees (xs.take b.1.val).length n b.2.1)
    (differenceBranchDegrees (xs.drop b.1.val).length n b.2.2)

theorem squareBranchDegreeGroups_budget (xs : List ℝ) (n : ℕ)
    (b : SquareDifferenceBranch xs n) :
    (squareBranchDegreeGroups xs n b).flatten.length=xs.length+2 ∧
      (squareBranchDegreeGroups xs n b).flatten.sum+xs.length=2*n := by
  simp only [squareBranchDegreeGroups,overlapDegreeGroups_flatten]
  exact squareDifferenceBranch_degree_budget xs n b

theorem squareBranch_groupedCleanMoment_abs_le (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (xs : List ℝ) (n : ℕ) (b : SquareDifferenceBranch xs n) :
    |groupedCleanMoment γ (squareBranchDegreeGroups xs n b)| ≤
      ((2*n+1 : ℕ) : ℝ)^(xs.length+2)*(Real.sqrt γ)^(2*n-xs.length) := by
  obtain ⟨hlen,hsum⟩ := squareBranchDegreeGroups_budget xs n b
  have hle : (squareBranchDegreeGroups xs n b).flatten.sum ≤ 2*n := by omega
  have heq : (squareBranchDegreeGroups xs n b).flatten.sum=2*n-xs.length := by omega
  have hh := groupedCleanMoment_abs_le γ hγ hγ1 (squareBranchDegreeGroups xs n b) (2*n) hle
  simpa only [hlen,heq,Nat.add_comm 1 (2*n)] using hh

end EllipsoidFitting.Graph.MPDividedDifference

end

/-! ## `divided_difference_mixed_nodes` -/

section

/-! # Mixed MP-functional and fixed-aspect node algebra

For aspect at least one quarter, the fixed node equal to the aspect lies
in the actual MP spectral interval. A node may therefore use either the
MP moment functional or this literal evaluation, with the same total
variance decay. No path-state enumeration or attachment identity is
assumed by this analytic statement.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPDividedDifference
open MPInverse

theorem mpOrthogonal_eval_at_aspect_abs_le {γ : ℝ} (hγ : 1/4 ≤ γ) (n : ℕ) :
    |(mpOrthogonal γ n).eval γ| ≤ ((n+1 : ℕ) : ℝ)*(Real.sqrt γ)^n := by
  have h0 : 0 < γ := by linarith
  have hs : (1/2 : ℝ) ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le (by nlinarith [hγ])
  have hx : |γ-(1+γ)| ≤ 2*Real.sqrt γ*(1 : ℝ) := by
    rw [show γ-(1+γ)=(-1 : ℝ) by ring,abs_neg,abs_one]
    linarith
  have hc : chebRatio (1 : ℝ)=1 := by norm_num [chebRatio]
  simpa only [hc,mul_one] using mpOrthogonal_eval_bound h0 (le_refl (1 : ℝ)) hx n

theorem mpOrthogonal_list_eval_at_aspect_abs_le {γ : ℝ} (hγ : 1/4 ≤ γ)
    (ns : List ℕ) (L : ℕ) (hL : ns.sum ≤ L) :
    |((ns.map (mpOrthogonal γ)).prod).eval γ| ≤
      ((1+L : ℕ) : ℝ)^ns.length*(Real.sqrt γ)^ns.sum := by
  induction ns with
  | nil => simp only [List.map_nil,List.prod_nil,eval_one,List.length_nil,List.sum_nil,
      pow_zero,mul_one,abs_one,le_refl]
  | cons n ns ih =>
    have hn : n ≤ L := by simp only [List.sum_cons] at hL;omega
    have htail : ns.sum ≤ L := by simp only [List.sum_cons] at hL;omega
    have hp : |(mpOrthogonal γ n).eval γ| ≤
        ((1+L : ℕ) : ℝ)*(Real.sqrt γ)^n :=
      (mpOrthogonal_eval_at_aspect_abs_le hγ n).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show n+1 ≤ 1+L by omega))
          (pow_nonneg (Real.sqrt_nonneg _) _))
    simp only [List.map_cons,List.prod_cons,eval_mul,abs_mul,List.length_cons,List.sum_cons]
    calc
      _ ≤ (((1+L : ℕ) : ℝ)*(Real.sqrt γ)^n)*
          (((1+L : ℕ) : ℝ)^ns.length*(Real.sqrt γ)^ns.sum) :=
        mul_le_mul hp (ih htail) (abs_nonneg _) (by positivity)
      _=_ := by rw [pow_succ,pow_add];ring

noncomputable def mixedNodeMoment (γ : ℝ) (fixed : Bool) (ns : List ℕ) : ℝ :=
  if fixed then ((ns.map (mpOrthogonal γ)).prod).eval γ
  else mpMomentFunctional γ ((ns.map (mpOrthogonal γ)).prod)

theorem mixedNodeMoment_abs_le {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 1)
    (fixed : Bool) (ns : List ℕ) (L : ℕ) (hL : ns.sum ≤ L) :
    |mixedNodeMoment γ fixed ns| ≤ ((1+L : ℕ) : ℝ)^ns.length*(Real.sqrt γ)^ns.sum := by
  cases fixed with
  | true => exact mpOrthogonal_list_eval_at_aspect_abs_le hγ ns L hL
  | false =>
    have hh := mpMomentFunctional_propagator_list_abs_le γ (by linarith) hγ1 ns
    exact hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.add_le_add_left hL 1) _)
      (pow_nonneg (Real.sqrt_nonneg _) _))

noncomputable def mixedGroupedMoment (γ : ℝ) : (ℕ → Bool) → List (List ℕ) → ℝ
  | _,[] => 1
  | fixed,ns::gs => mixedNodeMoment γ (fixed 0) ns*
      mixedGroupedMoment γ (fun i => fixed (i+1)) gs

theorem mixedGroupedMoment_abs_le {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 1)
    (fixed : ℕ → Bool) (gs : List (List ℕ)) (L : ℕ) (hL : gs.flatten.sum ≤ L) :
    |mixedGroupedMoment γ fixed gs| ≤ ((1+L : ℕ) : ℝ)^gs.flatten.length*
      (Real.sqrt γ)^gs.flatten.sum := by
  induction gs generalizing fixed with
  | nil => simp only [mixedGroupedMoment,List.flatten_nil,List.length_nil,List.sum_nil,
      pow_zero,mul_one,abs_one,le_refl]
  | cons ns gs ih =>
    have hsum : (ns::gs).flatten.sum=ns.sum+gs.flatten.sum := by
      simp only [List.flatten_cons,List.sum_append]
    have hhead : ns.sum ≤ L := by omega
    have htail : gs.flatten.sum ≤ L := by omega
    have hp := mixedNodeMoment_abs_le hγ hγ1 (fixed 0) ns L hhead
    simp only [mixedGroupedMoment,abs_mul,List.flatten_cons,List.length_append,List.sum_append]
    calc
      _ ≤ ((((1+L : ℕ) : ℝ)^ns.length)*(Real.sqrt γ)^ns.sum)*
          ((((1+L : ℕ) : ℝ)^gs.flatten.length)*(Real.sqrt γ)^gs.flatten.sum) :=
        mul_le_mul hp (ih _ htail) (abs_nonneg _) (by positivity)
      _=_ := by rw [pow_add,pow_add];ring

theorem squareBranch_mixedGroupedMoment_abs_le {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 1)
    (fixed : ℕ → Bool) (xs : List ℝ) (n : ℕ) (b : SquareDifferenceBranch xs n) :
    |mixedGroupedMoment γ fixed (squareBranchDegreeGroups xs n b)| ≤
      ((2*n+1 : ℕ) : ℝ)^(xs.length+2)*(Real.sqrt γ)^(2*n-xs.length) := by
  obtain ⟨hlen,hsum⟩ := squareBranchDegreeGroups_budget xs n b
  have hle : (squareBranchDegreeGroups xs n b).flatten.sum ≤ 2*n := by omega
  have heq : (squareBranchDegreeGroups xs n b).flatten.sum=2*n-xs.length := by omega
  have hh := mixedGroupedMoment_abs_le hγ hγ1 fixed (squareBranchDegreeGroups xs n b) (2*n) hle
  simpa only [hlen,heq,Nat.add_comm 1 (2*n)] using hh

/-- Polynomial loss per genuine quotient node, including a separate MP
functional or a fixed-aspect evaluation at every original node. -/
theorem squareBranch_mixedGroupedMoment_sum_abs_le {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 1)
    (fixed : ℕ → Bool) (xs : List ℝ) (n : ℕ) :
    (∑ b : SquareDifferenceBranch xs n,
      |mixedGroupedMoment γ fixed (squareBranchDegreeGroups xs n b)|) ≤
      (((xs.length+1)*(n+1)^xs.length : ℕ) : ℝ)*
        (((2*n+1 : ℕ) : ℝ)^(xs.length+2)*(Real.sqrt γ)^(2*n-xs.length)) := by
  calc
    _ ≤ ∑ _b : SquareDifferenceBranch xs n,
        (((2*n+1 : ℕ) : ℝ)^(xs.length+2)*(Real.sqrt γ)^(2*n-xs.length)) :=
      Finset.sum_le_sum (fun b _ => squareBranch_mixedGroupedMoment_abs_le hγ hγ1 fixed xs n b)
    _=(Nat.card (SquareDifferenceBranch xs n) : ℝ)*
        (((2*n+1 : ℕ) : ℝ)^(xs.length+2)*(Real.sqrt γ)^(2*n-xs.length)) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast squareDifferenceBranch_card_le xs n)
      (by positivity)

end EllipsoidFitting.Graph.MPDividedDifference

end
