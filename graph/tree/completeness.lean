import quantitative.decorations
import quantitative.size_recursion
import quantitative.scalars
import graph.cactus
import Mathlib.Algebra.BigOperators.Ring.Finset
import graph.first.exit

/-!
# Completeness

This module collects the following parts, each in its own section:

- `mass`: Finite ordered decorated trees and their exact coefficient mass
- `completeness`: Completeness of the finite ordered tree family
-/

/-! ## `mass` -/

section

/-!
# Finite ordered decorated trees and their exact coefficient mass

The branching polynomial is the generating polynomial of a concrete finite
family of ordered derivation trees. Depth, offspring arity, and MP path length
are bounded in the type. At the critical scalar normalization its tree weight
is exactly the squared expansion amplitude times the aspect ratio to the
number of decorated vertices. Thus the scalar size cutoff counts actual
derivations before their graph-isomorphism fibers are collected.
-/

open Polynomial
open scoped BigOperators

namespace EllipsoidFitting.Graph

open Quantitative

/-- Ordered decorated trees of height at most `n`, arity at most `d`, and
individual path length at most `L`. The zero-height family is empty.

Paper: Quantitative-sharpening note §6: branching mass. -/
@[reducible] def BoundedTree (d L : ℕ) : ℕ → Type
  | 0 => PEmpty
  | n + 1 => Σ _l : Fin (L + 1), Σ j : Fin (d + 1), (Fin j.val → BoundedTree d L n)

noncomputable instance boundedTreeFintype (d L : ℕ) (n : ℕ) : Fintype (BoundedTree d L n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PEmpty)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Σ l : Fin (L + 1), Σ j : Fin (d + 1),
      (Fin j.val → BoundedTree d L n)))

namespace BoundedTree

attribute [local instance] Classical.propDecidable

variable {d L : ℕ}

/-- Forget the bounds, preserving the ordered children and exact MP path length. -/
def derivation : {n : ℕ} → BoundedTree d L n → DerivationTree
  | 0, t => PEmpty.elim t
  | _n + 1, ⟨l, _j, children⟩ =>
      .node l.val (List.ofFn (fun i => derivation (children i)))

def cost : {n : ℕ} → BoundedTree d L n → ℕ
  | 0, t => PEmpty.elim t
  | _n + 1, ⟨l, _j, children⟩ => 1 + l.val + ∑ i, cost (children i)

/-- The finite type uses the same decorated cost as the graph grammar. -/
theorem derivation_cost : {n : ℕ} → (t : BoundedTree d L n) → t.derivation.cost = t.cost
  | 0, t => PEmpty.elim t
  | _n + 1, ⟨l, _j, children⟩ => by
      simp only [derivation, DerivationTree.cost_node, cost, List.map_ofFn, List.sum_ofFn]
      congr 2
      funext i
      exact derivation_cost (children i)

/-- A fixed-height family contains each ordered derivation at most once. -/
theorem derivation_injective (n : ℕ) :
    Function.Injective (derivation (d := d) (L := L) (n := n)) := by
  induction n with
  | zero => intro t; exact PEmpty.elim t
  | succ n ih =>
    intro ⟨l, j, children⟩ ⟨l', j', children'⟩ he
    simp only [derivation, DerivationTree.node.injEq] at he
    have hl : l = l' := Fin.ext he.1
    subst l'
    have hj : j = j' := Fin.ext (by simpa using congrArg List.length he.2)
    subst j'
    have hc : children = children' := by
      funext i
      exact ih (congrFun (List.ofFn_injective he.2) i)
    subst children'
    rfl

/-- Product probability of offspring and finite geometric MP decorations. -/
noncomputable def weight (p : OffspringLaw d) (γ : ℝ) : {n : ℕ} → BoundedTree d L n → ℝ
  | 0, t => PEmpty.elim t
  | _n + 1, ⟨l, _j, children⟩ =>
      ((1 - γ) * γ ^ l.val) * p.mass _j * ∏ i, weight p γ (children i)

/-- The signed graph-expansion amplitude before graph-isomorphism collection. -/
noncomputable def amplitude (b : Fin (d + 1) → ℝ) : {n : ℕ} → BoundedTree d L n → ℝ
  | 0, t => PEmpty.elim t
  | _n + 1, ⟨l, _j, children⟩ => b _j * (-1) ^ l.val * ∏ i, amplitude b (children i)

/-- The generating monomial attached to a concrete tree. -/
noncomputable def massMonomial (p : OffspringLaw d) (γ : ℝ) {n : ℕ}
    (t : BoundedTree d L n) : ℝ[X] := C (weight p γ t) * X ^ t.cost

/-- A node's mass monomial factors into its root marker and its child monomials. -/
theorem massMonomial_node (p : OffspringLaw d) (γ : ℝ) {n : ℕ}
    (l : Fin (L + 1)) (j : Fin (d + 1)) (children : Fin j.val → BoundedTree d L n) :
    massMonomial (L := L) (n := n + 1) p γ (⟨l, j, children⟩ : BoundedTree d L (n + 1)) =
      (C ((1 - γ) * γ ^ l.val) * X ^ (l.val + 1)) *
        C (p.mass j) * ∏ i, massMonomial p γ (children i) := by
  simp only [massMonomial, weight, cost, map_mul, map_prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, pow_add]
  ring

/-- Exact finite-family interpretation of the scalar decorated branching PGF. -/
theorem sum_massMonomial (p : OffspringLaw d) (γ : ℝ) (n : ℕ) :
    (∑ t : BoundedTree d L n, massMonomial p γ t) =
      p.decoratedProgenyPolynomial (geometricCost γ L) n := by
  induction n with
  | zero =>
    change (∑ t : PEmpty, massMonomial (L := L) (n := 0) p γ t) = _
    simp [OffspringLaw.decoratedProgenyPolynomial, OffspringLaw.totalProgenyPolynomial]
  | succ n ih =>
    change (∑ t : (Σ l : Fin (L + 1), Σ j : Fin (d + 1),
      (Fin j.val → BoundedTree d L n)), massMonomial (L := L) (n := n + 1) p γ t) = _
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_sigma, massMonomial_node, ← Finset.mul_sum]
    simp_rw [← Fintype.sum_pow]
    rw [ih, p.decoratedProgeny_succ]
    unfold OffspringLaw.sizeStep
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun l => C ((1 - γ) * γ ^ l) * X ^ (l + 1)) (L + 1)

@[simp] theorem massMonomial_coeff (p : OffspringLaw d) (γ : ℝ) {n : ℕ}
    (t : BoundedTree d L n) (k : ℕ) :
    (massMonomial p γ t).coeff k = if t.cost = k then weight p γ t else 0 := by
  simp [massMonomial, coeff_C_mul, coeff_X_pow, eq_comm]

@[simp] theorem massMonomial_eval_one (p : OffspringLaw d) (γ : ℝ) {n : ℕ}
    (t : BoundedTree d L n) : (massMonomial p γ t).eval 1 = weight p γ t := by
  simp [massMonomial]

/-- Coefficient truncation is exactly restriction to trees within the size budget. -/
theorem sizeTruncate_sum (p : OffspringLaw d) (γ : ℝ) (n S : ℕ) :
    OffspringLaw.sizeTruncate S (∑ t : BoundedTree d L n, massMonomial p γ t) =
      ∑ t ∈ Finset.univ.filter (fun t : BoundedTree d L n => t.cost ≤ S), massMonomial p γ t := by
  classical
  ext k
  rw [OffspringLaw.coeff_sizeTruncate]
  simp only [finsetSum_coeff]
  rw [Finset.sum_filter]
  simp only [massMonomial_coeff]
  by_cases hk : k ≤ S
  · simp only [hk, ite_true]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases htk : t.cost = k <;> simp [htk, hk]
  · simp only [hk, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    by_cases htk : t.cost = k <;> simp [htk, hk]

/-- The retained scalar polynomial is the exact size-cutoff sum of concrete
ordered trees, at the finite depth where retained coefficients have stabilized. -/
theorem retained_sum_massMonomial (p : OffspringLaw d) (γ : ℝ) (S : ℕ) :
    (∑ t ∈ Finset.univ.filter (fun t : BoundedTree d L (S + 1) => t.cost ≤ S),
      massMonomial p γ t) = p.retainedSizePolynomial (geometricCost γ L) S := by
  rw [← sizeTruncate_sum, sum_massMonomial]
  rfl

/-- Exact retained probability mass over the concrete finite tree family.

Paper: Quantitative-sharpening note §6: branching mass. -/
theorem retained_sum_weight (p : OffspringLaw d) (γ : ℝ) (S : ℕ) :
    (∑ t ∈ Finset.univ.filter (fun t : BoundedTree d L (S + 1) => t.cost ≤ S),
      weight p γ t) = (p.retainedSizePolynomial (geometricCost γ L) S).eval 1 := by
  have h := congrArg (fun f : ℝ[X] => f.eval 1) (retained_sum_massMonomial (L := L) p γ S)
  simpa only [eval_finsetSum, massMonomial_eval_one] using h

/-- The scalar coefficient tail is precisely the omitted tree mass, at every
finite height. No assumed mass identity is needed to use the branching bound.

Paper: Quantitative-sharpening note §6: branching mass. -/
theorem omitted_sum_weight (p : OffspringLaw d) (γ : ℝ) (n S : ℕ) :
    (∑ t ∈ Finset.univ.filter (fun t : BoundedTree d L n => S < t.cost), weight p γ t) =
      ∑ k ∈ (p.decoratedProgenyPolynomial (geometricCost γ L) n).support.filter
        (fun k => S + 1 ≤ k),
        (p.decoratedProgenyPolynomial (geometricCost γ L) n).coeff k := by
  classical
  have h := OffspringLaw.sizeTruncate_mass_complement S
    (p.decoratedProgenyPolynomial (geometricCost γ L) n)
  rw [← sum_massMonomial p γ n, sizeTruncate_sum] at h
  simp only [eval_finsetSum, massMonomial_eval_one] at h
  simp_rw [sum_massMonomial] at h
  have hs := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (BoundedTree d L n)) (fun t => t.cost ≤ S) (weight p γ)
  simp only [not_le] at hs
  linarith

/-- At criticality the offspring and path probabilities are the actual squared
local expansion amplitudes with their aspect-ratio weight. -/
theorem critical_node_weight (b : Fin (d + 1) → ℝ)
    (hA : 0 < ∑ j, b j ^ 2) {γ : ℝ}
    (hcrit : γ * (∑ j, b j ^ 2) = 1 - γ) (l : ℕ) (j : Fin (d + 1)) :
    ((1 - γ) * γ ^ l) * (OffspringLaw.ofSquaredCoefficients b hA).mass j =
      γ ^ (1 + l) * (b j * (-1) ^ l) ^ 2 := by
  have hs : ((-1 : ℝ) ^ l) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm l 2, pow_mul]
    norm_num
  rw [mul_pow, hs, mul_one, pow_add, pow_one, ← hcrit]
  change (γ * (∑ k, b k ^ 2) * γ ^ l) * (b j ^ 2 / ∑ k, b k ^ 2) = _
  field_simp [ne_of_gt hA]

/-- Exact squared-amplitude mass of every finite ordered decorated tree.

Paper: Quantitative-sharpening note §6: branching mass. -/
theorem weight_eq_squared_amplitude (b : Fin (d + 1) → ℝ)
    (hA : 0 < ∑ j, b j ^ 2) {γ : ℝ}
    (hcrit : γ * (∑ j, b j ^ 2) = 1 - γ) :
    {n : ℕ} → (t : BoundedTree d L n) →
      weight (OffspringLaw.ofSquaredCoefficients b hA) γ t = γ ^ t.cost * amplitude b t ^ 2
  | 0, t => PEmpty.elim t
  | _n + 1, ⟨l, _j, children⟩ => by
      rw [weight, critical_node_weight b hA hcrit]
      simp_rw [weight_eq_squared_amplitude b hA hcrit]
      simp only [cost, amplitude, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow,
        Finset.prod_pow_eq_pow_sum, pow_add]
      ring

end BoundedTree
end EllipsoidFitting.Graph

end

/-! ## `completeness` -/

section

/-!
# Completeness of the finite ordered tree family

The recursive path and arity bounds implied by a nonzero signed coefficient
allow every retained derivation to be represented in the finite family used by
the exact branching-mass identity. The representation preserves the actual
derivation and signed coefficient, so the retained ordered squared mass is the
scalar retained mass at criticality. (Below criticality it is at most one:
`retained_squared_mass_le_one` in `graph/universal_mass.lean`.)

First-exit residual coefficients are the original signed coefficients of
their derivations, since all their immediate children are retained.
-/

open scoped BigOperators

namespace EllipsoidFitting.Graph

open Quantitative

attribute [local instance] Classical.propDecidable

/-- The local truncation bounds hold at every node of the derivation. -/
inductive Admissible (d L : ℕ) : DerivationTree → Prop where
  | node (l : ℕ) (ts : List DerivationTree)
      (path : l ≤ L) (arity : ts.length ≤ d)
      (children : ∀ t ∈ ts, Admissible d L t) : Admissible d L (.node l ts)

namespace BoundedTree

variable {d L : ℕ}

/-- Assemble the unique ordered family from representatives of the children. -/
theorem exists_node {n : ℕ} (l : ℕ) (ts : List DerivationTree)
    (hl : l ≤ L) (hj : ts.length ≤ d)
    (hc : ∀ t ∈ ts, ∃ u : BoundedTree d L n, u.derivation = t) :
    ∃ u : BoundedTree d L (n + 1), u.derivation = .node l ts := by
  classical
  choose children hchildren using
    (fun i : Fin ts.length => hc (ts.get i) (List.get_mem ts i))
  refine ⟨⟨⟨l, by omega⟩, ⟨ts.length, by omega⟩, children⟩, ?_⟩
  change DerivationTree.node l (List.ofFn (fun i => derivation (children i))) = .node l ts
  congr 1
  calc
    List.ofFn (fun i => derivation (children i)) = List.ofFn ts.get :=
      congrArg List.ofFn (funext hchildren)
    _ = ts := List.ofFn_get ts

/-- Decorated size bounds the required height, including all path decorations. -/
theorem exists_of_admissible_cost_lt (n : ℕ) (t : DerivationTree)
    (ha : Admissible d L t) (hn : t.cost < n) :
    ∃ u : BoundedTree d L n, u.derivation = t := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    cases ha with
    | node l ts hl hj hc =>
      apply exists_node l ts hl hj
      intro t ht
      apply ih t (hc t ht)
      have := DerivationTree.cost_lt_parent l ht
      omega

/-- Bounded-tree amplitudes are exactly the universal signed recursion's
coefficients, with no extra multiplicity from the height bound. -/
theorem fullCoefficient_derivation (b : ℕ → ℝ) : {n : ℕ} →
    (u : BoundedTree d L n) →
    ProperRecursion.fullCoefficient b L d u.derivation =
      amplitude (fun j => b j.val) u
  | 0, u => PEmpty.elim u
  | n + 1, ⟨l, j, children⟩ => by
      simp only [derivation, ProperRecursion.fullCoefficient, List.length_ofFn,
        show l.val ≤ L from Nat.le_of_lt_succ l.isLt,
        show j.val ≤ d from Nat.le_of_lt_succ j.isLt, and_self, ite_true,
        List.map_ofFn, List.prod_ofFn, amplitude]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      exact fullCoefficient_derivation b (children i)

/-- Below the critical aspect ratio, each squared local coefficient is
bounded by the corresponding offspring and path probability. -/
theorem subcritical_node_weight (b : Fin (d + 1) → ℝ)
    (hA : 0 < ∑ j, b j ^ 2) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcrit : γ * (∑ j, b j ^ 2) ≤ 1 - γ) (l : ℕ) (j : Fin (d + 1)) :
    γ ^ (1 + l) * (b j * (-1) ^ l) ^ 2 ≤
      ((1 - γ) * γ ^ l) * (OffspringLaw.ofSquaredCoefficients b hA).mass j := by
  have hs : ((-1 : ℝ) ^ l) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm l 2, pow_mul]
    norm_num
  calc
    γ ^ (1 + l) * (b j * (-1) ^ l) ^ 2 =
        (γ * (∑ k, b k ^ 2)) *
          (γ ^ l * (OffspringLaw.ofSquaredCoefficients b hA).mass j) := by
      rw [mul_pow, hs, mul_one, pow_add, pow_one]
      change _ = (γ * (∑ k, b k ^ 2)) * (γ ^ l * (b j ^ 2 / ∑ k, b k ^ 2))
      field_simp [ne_of_gt hA]
    _ ≤ (1 - γ) * (γ ^ l * (OffspringLaw.ofSquaredCoefficients b hA).mass j) :=
      mul_le_mul_of_nonneg_right hcrit
        (mul_nonneg (pow_nonneg hγ _) ((OffspringLaw.ofSquaredCoefficients b hA).nonneg j))
    _ = _ := by ring

/-- Subcritical squared amplitudes are dominated tree by tree by the same
probability law. In particular this allows integer sample sizes below criticality. -/
theorem squared_amplitude_le_weight (b : Fin (d + 1) → ℝ)
    (hA : 0 < ∑ j, b j ^ 2) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcrit : γ * (∑ j, b j ^ 2) ≤ 1 - γ) :
    {n : ℕ} → (t : BoundedTree d L n) →
      γ ^ t.cost * amplitude b t ^ 2 ≤ weight (OffspringLaw.ofSquaredCoefficients b hA) γ t
  | 0, t => PEmpty.elim t
  | n + 1, ⟨l, j, children⟩ => by
      have hnode := subcritical_node_weight b hA hγ hcrit l.val j
      have hprod : (∏ i, γ ^ (children i).cost * amplitude b (children i) ^ 2) ≤
          ∏ i, weight (OffspringLaw.ofSquaredCoefficients b hA) γ (children i) :=
        Finset.prod_le_prod₀
          (fun i _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _))
          (fun i _ => squared_amplitude_le_weight b hA hγ hcrit (children i))
      calc
        _ = (γ ^ (1 + l.val) * (b j * (-1) ^ l.val) ^ 2) *
            ∏ i, γ ^ (children i).cost * amplitude b (children i) ^ 2 := by
          simp only [cost, amplitude, mul_pow, Finset.prod_mul_distrib,
            Finset.prod_pow, Finset.prod_pow_eq_pow_sum, pow_add]
          ring
        _ ≤ (((1 - γ) * γ ^ l.val) * (OffspringLaw.ofSquaredCoefficients b hA).mass j) *
            ∏ i, weight (OffspringLaw.ofSquaredCoefficients b hA) γ (children i) :=
          mul_le_mul hnode hprod
            (Finset.prod_nonneg (fun i _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)))
            ((mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)).trans hnode)
        _ = _ := rfl

end BoundedTree

namespace ProperRecursion

/-- Every descendant of a nonzero expansion coefficient obeys the local bounds. -/
theorem fullCoefficient_nonzero_admissible (b : ℕ → ℝ) (L D : ℕ)
    (t : DerivationTree) (ht : fullCoefficient b L D t ≠ 0) : Admissible D L t := by
  match t with
  | .node l ts =>
    have hroot : l ≤ L ∧ ts.length ≤ D := by
      by_contra hn
      exact ht (by simp [fullCoefficient, hn])
    have hp : (ts.map (fullCoefficient b L D)).prod ≠ 0 := by
      intro hz
      exact ht (by simp [fullCoefficient, hroot, hz])
    apply Admissible.node l ts hroot.1 hroot.2
    intro u hu
    apply fullCoefficient_nonzero_admissible b L D u
    intro hz
    exact hp (List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨u, hu, hz⟩))
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

/-- The actual residual coefficient on the first-exit boundary is the original
signed coefficient of that derivation.

Paper: Quantitative-sharpening note §6: branching mass. -/
theorem residual_apply_of_firstExit (b : ℕ → ℝ) (L D S : ℕ)
    (t : DerivationTree) (hs : t.FirstExit S) :
    residual b L D S t = fullCoefficient b L D t := by
  cases t with
  | node l ts =>
    change stepCoefficient b L D (retainedCoefficient b L D S) (.node l ts) -
      retainedCoefficient b L D S (.node l ts) = _
    rw [step_eq_full_of_children b L D S l ts hs.2,
      retainedCoefficient_eq_zero (Nat.not_le.mpr hs.1), sub_zero]

/-- The full support of the retained signed expansion is covered by the finite
family entering the retained scalar mass identity. -/
theorem retained_support_exists_bounded (b : ℕ → ℝ) (L D S : ℕ)
    (t : DerivationTree) (ht : t ∈ (retained b L D S).support) :
    ∃ u : BoundedTree D L (S + 1), u.derivation = t := by
  have hne : retainedCoefficient b L D S t ≠ 0 := Finsupp.mem_support_iff.mp ht
  have hs := retained_support_cost b L D S t ht
  have hf : fullCoefficient b L D t ≠ 0 := by
    simpa only [retainedCoefficient, ite_eq_left hs] using hne
  exact BoundedTree.exists_of_admissible_cost_lt (S + 1) t
    (fullCoefficient_nonzero_admissible b L D t hf) (Nat.lt_succ_of_le hs)

/-- The universal retained coefficient vector and its bounded-tree
representatives have exactly the same ordered squared mass.

Paper: Quantitative-sharpening note §6: branching mass. -/
theorem retained_squared_mass_eq (b : ℕ → ℝ) (L D S : ℕ) (γ : ℝ) :
    (∑ t ∈ (retained b L D S).support, γ ^ t.cost * (retained b L D S t) ^ 2) =
      ∑ u ∈ Finset.univ.filter (fun u : BoundedTree D L (S + 1) => u.cost ≤ S),
        γ ^ u.cost * BoundedTree.amplitude (fun j => b j.val) u ^ 2 := by
  classical
  let U := Finset.univ.filter (fun u : BoundedTree D L (S + 1) => u.cost ≤ S)
  have hsub : (retained b L D S).support ⊆ U.image BoundedTree.derivation := by
    intro t ht
    obtain ⟨u, hu⟩ := retained_support_exists_bounded b L D S t ht
    apply Finset.mem_image.mpr
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hu⟩
    rw [← BoundedTree.derivation_cost, hu]
    exact retained_support_cost b L D S t ht
  calc
    _ = ∑ t ∈ U.image BoundedTree.derivation,
        γ ^ t.cost * (retained b L D S t) ^ 2 := by
      apply Finset.sum_subset hsub
      intro t ht hnt
      simp [Finsupp.notMem_support_iff.mp hnt]
    _ = ∑ u ∈ U, γ ^ u.derivation.cost * (retained b L D S u.derivation) ^ 2 :=
      Finset.sum_image (fun u hu v hv huv => BoundedTree.derivation_injective _ huv)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      have hs : u.derivation.cost ≤ S := by
        simpa only [BoundedTree.derivation_cost] using (Finset.mem_filter.mp hu).2
      have he : retained b L D S u.derivation = fullCoefficient b L D u.derivation :=
        ite_eq_left hs
      rw [he, BoundedTree.fullCoefficient_derivation, BoundedTree.derivation_cost]

/-- Exact scalar normalization of the actual retained signed expansion. -/
theorem retained_squared_mass (b : ℕ → ℝ) (L D S : ℕ)
    (hA : 0 < ∑ j : Fin (D + 1), b j.val ^ 2) {γ : ℝ}
    (hcrit : γ * (∑ j : Fin (D + 1), b j.val ^ 2) = 1 - γ) :
    (∑ t ∈ (retained b L D S).support, γ ^ t.cost * (retained b L D S t) ^ 2) =
      ((OffspringLaw.ofSquaredCoefficients (fun j : Fin (D + 1) => b j.val) hA).retainedSizePolynomial
         (geometricCost γ L) S).eval 1 := by
  rw [retained_squared_mass_eq]
  simpa only [BoundedTree.weight_eq_squared_amplitude (fun j => b j.val) hA hcrit] using
    BoundedTree.retained_sum_weight (L := L)
      (OffspringLaw.ofSquaredCoefficients (fun j : Fin (D + 1) => b j.val) hA) γ S

end ProperRecursion
end EllipsoidFitting.Graph

end
