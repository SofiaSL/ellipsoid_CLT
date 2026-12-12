import quantitative.scalars
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Counting decorated derivations by total size

A binary-tree encoding gives a degree-independent exponential bound for the
number of ordered derivations below a decorated-size cutoff, and hence for sums
of exponentially bounded coefficients over them.
-/

open scoped BigOperators

namespace EllipsoidFitting.Graph

open Quantitative

namespace DerivationCode

def unary : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .node () .nil (unary n)

@[simp] theorem unary_numNodes (n : ℕ) : (unary n).numNodes = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unary, BinaryTree.numNodes, ih]

def forest : List (BinaryTree Unit) → BinaryTree Unit
  | [] => .nil
  | t :: ts => .node () t (forest ts)

def encode : DerivationTree → BinaryTree Unit
  | .node l ts => .node () (unary l) (forest (ts.map encode))

mutual
  def decode : BinaryTree Unit → DerivationTree
    | .nil => .node 0 []
    | .node _ l r => .node l.numNodes (decodeForest r)
  def decodeForest : BinaryTree Unit → List DerivationTree
    | .nil => []
    | .node _ l r => decode l :: decodeForest r
end

theorem decodeForest_forest (ts : List (BinaryTree Unit)) :
    decodeForest (forest ts) = ts.map decode := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [forest, decodeForest, ih]

theorem decode_encode (t : DerivationTree) : decode (encode t) = t := by
  match t with
  | .node l ts =>
    simp only [encode, decode, unary_numNodes, decodeForest_forest, List.map_map,
      Function.comp_def]
    congr 1
    calc
      ts.map (fun u => decode (encode u)) = ts.map id := by
        apply List.map_congr_left
        intro u hu
        exact decode_encode u
      _ = ts := List.map_id ts
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

theorem encode_injective : Function.Injective encode :=
  Function.LeftInverse.injective decode_encode

theorem forest_numNodes (ts : List (BinaryTree Unit)) :
    (forest ts).numNodes = (ts.map (fun t => t.numNodes + 1)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [forest, BinaryTree.numNodes, ih]; omega

/-- The code has at most twice as many nodes as the decorated derivation. -/
theorem encode_numNodes_le (t : DerivationTree) : (encode t).numNodes + 1 ≤ 2 * t.cost := by
  match t with
  | .node l ts =>
    have hs : (ts.map (fun t => (encode t).numNodes + 1)).sum ≤
        (ts.map (fun t => 2 * t.cost)).sum := by
      apply List.sum_le_sum
      intro i hi
      exact encode_numNodes_le i
    have he : (ts.map (fun t => 2 * t.cost)).sum = 2 * (ts.map DerivationTree.cost).sum := by
      exact List.sum_map_mul_left ts DerivationTree.cost 2
    simp only [encode, BinaryTree.numNodes, unary_numNodes, forest_numNodes,
      List.map_map, Function.comp_def, DerivationTree.cost_node]
    rw [he] at hs
    omega
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hi

private theorem catalan_le_pow_four (n : ℕ) : catalan n ≤ 4 ^ n := by
  calc
    catalan n ≤ n.centralBinom := by
      rw [catalan_eq_centralBinom_div]
      exact Nat.div_le_self _ _
    _ ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow _ _
    _ = 4 ^ n := by rw [pow_mul]; norm_num

noncomputable def codesUpTo (N : ℕ) : Finset (BinaryTree Unit) :=
  (Finset.range (N + 1)).biUnion BinaryTree.treesOfNumNodesEq

theorem mem_codesUpTo {N : ℕ} {t : BinaryTree Unit} : t ∈ codesUpTo N ↔ t.numNodes ≤ N := by
  classical
  simp only [codesUpTo, Finset.mem_biUnion, Finset.mem_range, BinaryTree.mem_treesOfNumNodesEq]
  constructor
  · rintro ⟨n, hn, he⟩
    omega
  · intro h
    exact ⟨t.numNodes, by omega, rfl⟩

theorem card_codesUpTo_le (N : ℕ) : (codesUpTo N).card ≤ (N + 1) * 4 ^ N := by
  classical
  calc
    (codesUpTo N).card ≤ ∑ n ∈ Finset.range (N + 1), (BinaryTree.treesOfNumNodesEq n).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ Finset.range (N + 1), 4 ^ N := by
      apply Finset.sum_le_sum
      intro n hn
      rw [BinaryTree.treesOfNumNodesEq_card_eq_catalan]
      exact (catalan_le_pow_four n).trans (Nat.pow_le_pow_right (by norm_num)
        (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hn))
    _ = (N + 1) * 4 ^ N := by simp

/-- Uniform count for any finite family of distinct decorated derivations.
The bound does not involve the offspring degree or the height cutoff.

Paper: Quantitative-sharpening note §6 and §8: geometry and coefficient budgets. -/
theorem card_le_of_cost_le (s : Finset DerivationTree) (S : ℕ)
    (hcost : ∀ t ∈ s, t.cost ≤ S) : s.card ≤ (2 * S + 1) * 4 ^ (2 * S) := by
  classical
  have hsub : s.image encode ⊆ codesUpTo (2 * S) := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    apply mem_codesUpTo.mpr
    have h := encode_numNodes_le t
    have htS := hcost t ht
    omega
  calc
    s.card = (s.image encode).card := (Finset.card_image_of_injective s encode_injective).symm
    _ ≤ (codesUpTo (2 * S)).card := Finset.card_le_card hsub
    _ ≤ _ := card_codesUpTo_le _

/-- The full finite set of derivations below the size cutoff, independently of
any depth or degree bound. -/
noncomputable def treesUpTo (S : ℕ) : Finset DerivationTree := by
  classical
  exact ((codesUpTo (2 * S)).image decode).filter (fun t => t.cost ≤ S)

@[simp] theorem mem_treesUpTo (S : ℕ) (t : DerivationTree) :
    t ∈ treesUpTo S ↔ t.cost ≤ S := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨encode t, ?_, decode_encode t⟩, ht⟩
    apply mem_codesUpTo.mpr
    have h := encode_numNodes_le t
    omega

/-- Exponential individual coefficient bounds give an exponential total
coefficient bound, with all constants independent of degree and depth.

Paper: Quantitative-sharpening note §6 and §8: geometry and coefficient budgets. -/
theorem sum_abs_le (s : Finset DerivationTree) (S : ℕ) (c : DerivationTree → ℝ)
    {B : ℝ} (hB : 1 ≤ B) (hcost : ∀ t ∈ s, t.cost ≤ S)
    (hc : ∀ t ∈ s, |c t| ≤ B ^ t.cost) :
    (∑ t ∈ s, |c t|) ≤ ((2 * S + 1 : ℕ) : ℝ) * 4 ^ (2 * S) * B ^ S := by
  have hn : (s.card : ℝ) ≤ ((2 * S + 1 : ℕ) : ℝ) * 4 ^ (2 * S) := by
    exact_mod_cast card_le_of_cost_le s S hcost
  calc
    (∑ t ∈ s, |c t|) ≤ ∑ _t ∈ s, B ^ S := by
      apply Finset.sum_le_sum
      intro t ht
      exact (hc t ht).trans (pow_le_pow_right₀ hB (hcost t ht))
    _ = (s.card : ℝ) * B ^ S := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (pow_nonneg (zero_le_one.trans hB) _)

end DerivationCode
end EllipsoidFitting.Graph
