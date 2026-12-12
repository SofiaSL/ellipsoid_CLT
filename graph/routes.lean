import graph.cactus
import graph.parent_pairs

/-!
# Routes

This module collects the following parts, each in its own section:

- `incidence`: Fourier incidence of proper cactus graphs
- `routes`: Deterministic reconstruction of a rooted polygon
-/

/-! ## `incidence` -/

section

/-!
# Fourier incidence of proper cactus graphs

Internal circle vertices of an encoded cactus have total Fourier index two;
the two outer boundaries have index one (`Cactus.encode_regularColumns`).
Each terminal leaf creates exactly one second-Hermite edge, wrapping creates
only first-Hermite edges, and horizontal concatenation preserves the edge
multiset. Consequently the number of index-two incidences is the number of
terminal leaves (`Cactus.encode_indexTwoCount`).
-/

open scoped BigOperators

namespace EllipsoidFitting.Quantitative.DerivationTree

/-- Number of terminal branching leaves; vertical path lengths do not affect it. -/
def leafCount : DerivationTree → ℕ
  | .node _ ts => if ts.isEmpty then 1 else (ts.map leafCount).sum

end EllipsoidFitting.Quantitative.DerivationTree

namespace EllipsoidFitting.Graph
namespace FramedShape

def column (τ : FramedShape) (c : ℕ) : ℕ := ∑ s : Fin τ.squares, τ.value s c

def RegularColumns (τ : FramedShape) : Prop := ∀ c,
  τ.column c = if c < 2 then 1 else if c < τ.interior + 2 then 2 else 0

theorem column_eq_zero {τ : FramedShape} {c : ℕ} (hc : τ.interior + 2 ≤ c) :
    τ.column c = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  simp [value, Nat.not_lt.mpr hc]

theorem leaf_regularColumns : leaf.RegularColumns := by
  intro c
  change (∑ s : Fin 1, leaf.value s c) = if c < 2 then 1 else if c < 3 then 2 else 0
  rw [Fin.sum_univ_one]
  simp only [value, leaf, Fin.val_zero]
  split_ifs <;> omega

private theorem wrap_column {τ : FramedShape} {c : ℕ} (hc : c < τ.interior + 4) :
    τ.wrap.column c = (if c < 4 then 1 else 0) +
      (if 2 ≤ c then τ.column (c - 2) else 0) := by
  change (∑ s : Fin (τ.squares + 1), τ.wrap.value s c) = _
  rw [Fin.sum_univ_succ]
  simp [value, wrap, hc, column, show τ.interior + 2 + 2 = τ.interior + 4 by omega]

theorem wrap_regularColumns {τ : FramedShape} (hτ : τ.RegularColumns) : τ.wrap.RegularColumns := by
  intro c
  change _ = if c < 2 then 1 else if c < τ.interior + 4 then 2 else 0
  by_cases hc : c < τ.interior + 4
  · rw [wrap_column hc, hτ]
    split_ifs <;> omega
  · have hz : τ.wrap.column c = 0 := column_eq_zero (by simp only [wrap]; omega)
    rw [hz]
    split_ifs <;> omega

private theorem join_column {τ σ : FramedShape} {c : ℕ}
    (hc : c < τ.interior + σ.interior + 3) :
    (join τ σ).column c =
      (if c = 0 then τ.column 0 else if c = 2 then τ.column 1
        else if 3 ≤ c ∧ c < τ.interior + 3 then τ.column (c - 1) else 0) +
      (if c = 2 then σ.column 0 else if c = 1 then σ.column 1
        else if τ.interior + 3 ≤ c then σ.column (c - (τ.interior + 1)) else 0) := by
  change (∑ s : Fin (τ.squares + σ.squares), (join τ σ).value s c) = _
  rw [Fin.sum_univ_add]
  have hsq (i : Fin τ.squares) : (i : ℕ) < τ.squares + σ.squares :=
    lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  simp [hsq, value, join, hc, column,
    show τ.interior + σ.interior + 1 + 2 = τ.interior + σ.interior + 3 by omega]

theorem join_regularColumns {τ σ : FramedShape} (hτ : τ.RegularColumns) (hσ : σ.RegularColumns) :
    (join τ σ).RegularColumns := by
  change ∀ c, _ = if c < 2 then 1 else if c < τ.interior + σ.interior + 3 then 2 else 0
  intro c
  change ∀ c, τ.column c = _ at hτ
  change ∀ c, σ.column c = _ at hσ
  by_cases hc : c < τ.interior + σ.interior + 3
  · rw [join_column hc]
    simp only [hτ, hσ]
    split_ifs <;> omega
  · have hz : (join τ σ).column c = 0 := column_eq_zero (by simp only [join]; omega)
    rw [hz]
    split_ifs <;> omega

theorem chain_regularColumns {ts : List FramedShape} (hne : ts ≠ [])
    (h : ∀ τ ∈ ts, τ.RegularColumns) : (chain ts).RegularColumns := by
  match ts with
  | [] => contradiction
  | [τ] => exact h τ (by simp)
  | τ :: σ :: ts =>
    exact join_regularColumns (h τ (by simp))
      (chain_regularColumns (by simp) (by intro q hq; exact h q (by simp [hq])))
termination_by ts.length

theorem terminal_regularColumns (ts : List FramedShape) (h : ∀ τ ∈ ts, τ.RegularColumns) :
    (terminal ts).RegularColumns := by
  cases ts with
  | nil => exact leaf_regularColumns
  | cons τ ts => exact wrap_regularColumns (chain_regularColumns (by simp) h)

theorem stem_regularColumns (l : ℕ) {τ : FramedShape} (hτ : τ.RegularColumns) :
    (stem l τ).RegularColumns := by
  induction l with
  | zero => exact hτ
  | succ l ih => exact wrap_regularColumns ih

/-- The number of square-circle pairs carrying Fourier index two. -/
def secondCount (τ : FramedShape) : ℕ :=
  ∑ s : Fin τ.squares, ∑ c : Fin (τ.interior + 2), if τ.edge s c = 2 then 1 else 0

theorem sum_fin_add_two (n : ℕ) (f : ℕ → ℕ) :
    (∑ c : Fin (n + 2), f c) = f 0 + f 1 + ∑ c : Fin n, f (c + 2) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.add_assoc]

theorem sum_fin_add_three_split (a b : ℕ) (f : ℕ → ℕ) :
    (∑ c : Fin (a + b + 3), f c) = f 0 + f 1 + f 2 +
      (∑ c : Fin a, f (c + 3)) + ∑ c : Fin b, f (a + c + 3) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_add]
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_castAdd, Fin.val_natAdd, Nat.add_assoc]

@[simp] theorem leaf_secondCount : leaf.secondCount = 1 := by decide

@[simp] theorem wrap_secondCount (τ : FramedShape) : τ.wrap.secondCount = τ.secondCount := by
  unfold secondCount
  change (∑ s : Fin (τ.squares + 1),
    ∑ c : Fin ((τ.interior + 2) + 1 + 1), if τ.wrap.edge s c = 2 then 1 else 0) = _
  rw [Fin.sum_univ_succ]
  have hz : (∑ c : Fin ((τ.interior + 2) + 1 + 1),
      if τ.wrap.edge 0 c = 2 then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    simp only [wrap, ite_true]
    split_ifs <;> omega
  rw [Fin.val_zero, hz, zero_add]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [wrap, value, s.isLt]

private theorem join_row_left (τ σ : FramedShape) (s : ℕ) (hs : s < τ.squares) :
    (∑ c : Fin (τ.interior + σ.interior + 3),
      if (join τ σ).edge s c = 2 then 1 else 0) =
        ∑ c : Fin (τ.interior + 2), if τ.edge s c = 2 then 1 else 0 := by
  rw [sum_fin_add_three_split τ.interior σ.interior
    (fun n => if (join τ σ).edge s n = 2 then 1 else 0),
    sum_fin_add_two τ.interior (fun n => if τ.edge s n = 2 then 1 else 0)]
  have h0 : (join τ σ).edge s 0 = τ.edge s 0 := by simp [join, value, hs]
  have h1 : (join τ σ).edge s 1 = 0 := by simp [join, hs]
  have h2 : (join τ σ).edge s 2 = τ.edge s 1 := by simp [join, value, hs]
  have hleft (c : Fin τ.interior) : (join τ σ).edge s (c + 3) = τ.edge s (c + 2) := by
    have hc := c.isLt
    simp [join, hs, value, show (c : ℕ) + 3 ≠ 2 by omega, show 3 ≤ (c : ℕ) + 3 by omega,
      show (c : ℕ) + 3 < τ.interior + 3 by omega,
      show (c : ℕ) + 3 - 1 = (c : ℕ) + 2 by omega,
      show (c : ℕ) + 2 < τ.interior + 2 by omega]
  have hright (c : Fin σ.interior) : (join τ σ).edge s (τ.interior + c + 3) = 0 := by
    simp [join, hs, show τ.interior + (c : ℕ) + 3 ≠ 2 by omega]
  simp only [h0, h1, h2, hleft, hright]
  simp

private theorem join_row_right (τ σ : FramedShape) (s : ℕ) (hs : s < σ.squares) :
    (∑ c : Fin (τ.interior + σ.interior + 3),
      if (join τ σ).edge (τ.squares + s) c = 2 then 1 else 0) =
        ∑ c : Fin (σ.interior + 2), if σ.edge s c = 2 then 1 else 0 := by
  rw [sum_fin_add_three_split τ.interior σ.interior
    (fun n => if (join τ σ).edge (τ.squares + s) n = 2 then 1 else 0),
    sum_fin_add_two σ.interior (fun n => if σ.edge s n = 2 then 1 else 0)]
  have hs' : ¬ τ.squares + s < τ.squares := by omega
  have h0 : (join τ σ).edge (τ.squares + s) 0 = 0 := by simp [join, hs']
  have h1 : (join τ σ).edge (τ.squares + s) 1 = σ.edge s 1 := by simp [join, value, hs', hs]
  have h2 : (join τ σ).edge (τ.squares + s) 2 = σ.edge s 0 := by simp [join, value, hs', hs]
  have hleft (c : Fin τ.interior) : (join τ σ).edge (τ.squares + s) (c + 3) = 0 := by
    have hc := c.isLt
    simp [join, hs', show (c : ℕ) + 3 ≠ 1 by omega,
      show (c : ℕ) + 3 ≠ 2 by omega, show ¬ τ.interior + 3 ≤ (c : ℕ) + 3 by omega]
  have hright (c : Fin σ.interior) :
      (join τ σ).edge (τ.squares + s) (τ.interior + c + 3) = σ.edge s (c + 2) := by
    have hc := c.isLt
    simp [join, value, hs', hs, show τ.interior + (c : ℕ) + 3 ≠ 1 by omega,
      show τ.interior + (c : ℕ) + 3 ≠ 2 by omega,
      show τ.interior + 3 ≤ τ.interior + (c : ℕ) + 3 by omega,
      show τ.interior + (c : ℕ) + 3 - (τ.interior + 1) = (c : ℕ) + 2 by omega,
      show (c : ℕ) + 2 < σ.interior + 2 by omega]
  simp only [h0, h1, h2, hleft, hright]
  simp [Nat.add_comm]

@[simp] theorem join_secondCount (τ σ : FramedShape) :
    (join τ σ).secondCount = τ.secondCount + σ.secondCount := by
  unfold secondCount
  change (∑ s : Fin (τ.squares + σ.squares),
    ∑ c : Fin (τ.interior + σ.interior + 3), if (join τ σ).edge s c = 2 then 1 else 0) = _
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    exact join_row_left τ σ s s.isLt
  · apply Finset.sum_congr rfl
    intro s _
    exact join_row_right τ σ s s.isLt

@[simp] theorem chain_secondCount (ts : List FramedShape) :
    (chain ts).secondCount = (ts.map secondCount).sum := by
  match ts with
  | [] => simp [chain, secondCount]
  | [τ] => simp [chain]
  | τ :: σ :: ts =>
    simp only [chain, join_secondCount, List.map_cons, List.sum_cons]
    rw [chain_secondCount (σ :: ts)]
    rfl
termination_by ts.length

@[simp] theorem terminal_secondCount (ts : List FramedShape) :
    (terminal ts).secondCount = if ts.isEmpty then 1 else (ts.map secondCount).sum := by
  cases ts with
  | nil => exact leaf_secondCount
  | cons τ ts => simp [terminal]

@[simp] theorem stem_secondCount (l : ℕ) (τ : FramedShape) :
    (stem l τ).secondCount = τ.secondCount := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [stem, wrap_secondCount, ih]

end FramedShape

namespace Cactus
open Quantitative

theorem encode_regularColumns (t : DerivationTree) : (encode t).RegularColumns := by
  match t with
  | .node l ts =>
    rw [encode]
    apply FramedShape.stem_regularColumns
    apply FramedShape.terminal_regularColumns
    intro q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    exact encode_regularColumns u
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

/-- Precisely one second-Hermite edge is present for each terminal leaf. -/
private theorem encode_secondCount (t : DerivationTree) : (encode t).secondCount = t.leafCount := by
  match t with
  | .node l ts =>
    rw [encode, FramedShape.stem_secondCount, FramedShape.terminal_secondCount,
      DerivationTree.leafCount]
    simp only [List.isEmpty_map, List.map_map, Function.comp_def]
    split_ifs
    · rfl
    · apply congrArg List.sum
      apply List.map_congr_left
      intro u hu
      exact encode_secondCount u
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

/-- The number of index-two incidences of an encoded derivation is its number
of terminal leaves.

Paper: Quantitative-sharpening note §6: actual graph grammar. -/
theorem encode_indexTwoCount (t : DerivationTree) :
    (∑ s, ∑ c, if (encode t).toShape.index s c = 2 then 1 else 0) = t.leafCount :=
  encode_secondCount t

end Cactus
end EllipsoidFitting.Graph

end

/-! ## `routes` -/

section

/-!
# Deterministic reconstruction of a rooted polygon

Once the first outgoing circle at a square is oriented, successive child
roots are forced: the circle has only one other h1 neighbor, and the intrinsic
parent pair determines the exit circle of that child. The walk stops exactly
when it returns to the original square.
-/

namespace EllipsoidFitting.Graph
namespace BipartiteShape

/-- No circle admits three distinct h1 square neighbors. -/
def H1NeighborsUnique (τ : BipartiteShape) : Prop :=
  ∀ c a b d, τ.index a c = 1 → τ.index b c = 1 → τ.index d c = 1 →
    b ≠ a → d ≠ a → b = d

theorem h1NeighborsUnique_of_column_le_two (τ : BipartiteShape)
    (hcol : ∀ c, ∑ a, τ.index a c ≤ 2) : τ.H1NeighborsUnique := by
  intro c a b d ha hb hd hba hda
  by_contra hbd
  have he := Finset.sum_erase_add Finset.univ (fun x => τ.index x c) (Finset.mem_univ a)
  rw [ha] at he
  have hs : ∑ x ∈ Finset.univ.erase a, τ.index x c ≤ 1 := by have := hcol c; omega
  have hsub : ({b, d} : Finset (Fin τ.squares)) ⊆ Finset.univ.erase a := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨hda, Finset.mem_univ _⟩
  have hh := Finset.sum_le_sum_of_subset hsub (f := fun x => τ.index x c)
  rw [Finset.sum_pair hbd, hb, hd] at hh
  omega

/-- An ordered presentation of the intrinsically defined parent pair. -/
def ParentPartners (τ : BipartiteShape) (a : Fin τ.squares) (l r : Fin τ.circles) : Prop :=
  l ≠ r ∧ τ.index a l = 1 ∧ τ.index a r = 1 ∧
    τ.ExteriorVertex a (.inr l) ∧ τ.ExteriorVertex a (.inr r)

theorem HasParentPair.partner_unique {τ : BipartiteShape} {a : Fin τ.squares}
    (ha : τ.HasParentPair a) {l r s : Fin τ.circles}
    (hr : τ.ParentPartners a l r) (hs : τ.ParentPartners a l s) : r = s := by
  obtain ⟨p, q, hpq, _, _, hc⟩ := ha
  have hl := (hc l).mp ⟨by rw [hr.2.1]; decide, hr.2.2.2.1⟩
  have hrr := (hc r).mp ⟨by rw [hr.2.2.1]; decide, hr.2.2.2.2⟩
  have hss := (hc s).mp ⟨by rw [hs.2.2.1]; decide, hs.2.2.2.2⟩
  rcases hl with hl | hl <;> rcases hrr with hrr | hrr <;> rcases hss with hss | hss <;>
    simp_all [ParentPartners]

/-- A child-list traversal around one rooted polygon. The list records each
child root together with its exit parent circle. Returning to the initial
square terminates the list; visiting it as a child is forbidden. -/
def PolygonWalk (τ : BipartiteShape) (root previous : Fin τ.squares)
    (incoming : Fin τ.circles) : List (Fin τ.squares × Fin τ.circles) → Prop
  | [] => τ.index root incoming = 1 ∧ root ≠ previous
  | (next, outgoing) :: rest => next ≠ root ∧ next ≠ previous ∧
      τ.ParentPartners next incoming outgoing ∧ τ.PolygonWalk root next outgoing rest

/-- An oriented starting circle determines the whole ordered child list.
This uses actual incidence and square-deletion components, not a chosen
isomorphism-class representative or an assumed uniqueness of derivations. -/
theorem PolygonWalk.unique {τ : BipartiteShape} (hcol : τ.H1NeighborsUnique)
    (hp : τ.ParentPairs) (root previous : Fin τ.squares) (incoming : Fin τ.circles)
    {ts us : List (Fin τ.squares × Fin τ.circles)}
    (hprevious : τ.index previous incoming = 1)
    (ht : τ.PolygonWalk root previous incoming ts)
    (hu : τ.PolygonWalk root previous incoming us) : ts = us := by
  induction ts generalizing previous incoming us with
  | nil =>
    cases us with
    | nil => rfl
    | cons u us =>
      rcases u with ⟨next, outgoing⟩
      change τ.index root incoming = 1 ∧ root ≠ previous at ht
      rcases hu with ⟨hnr, hnp, hpartners, _⟩
      have he := hcol incoming previous root next hprevious ht.1 hpartners.2.1 ht.2 hnp
      exact False.elim (hnr he.symm)
  | cons t ts ih =>
    rcases t with ⟨next, outgoing⟩
    rcases ht with ⟨hnr, hnp, hpartners, htail⟩
    cases us with
    | nil =>
      change τ.index root incoming = 1 ∧ root ≠ previous at hu
      have he := hcol incoming previous next root hprevious hpartners.2.1 hu.1 hnp hu.2
      exact False.elim (hnr he)
    | cons u us =>
      rcases u with ⟨next', outgoing'⟩
      rcases hu with ⟨hnr', hnp', hpartners', htail'⟩
      have hn := hcol incoming previous next next' hprevious hpartners.2.1 hpartners'.2.1 hnp hnp'
      subst next'
      have ho := (hp next).partner_unique hpartners hpartners'
      subst outgoing'
      have hrest := ih next outgoing hpartners.2.2.1 htail htail'
      rw [hrest]

/-- A list of rooted pieces has matching consecutive boundary circles. -/
def BoundaryLinks {α β : Type*} (incoming : β) : List (α × β × β) → Prop
  | [] => True
  | (_, left, right) :: rest => left = incoming ∧ BoundaryLinks right rest

/-- Entry circles are recovered from the initial circle and previous exits,
so the root/exit route determines the full boundary-marked piece signature. -/
theorem BoundaryLinks.unique {α β : Type*} (incoming : β)
    {ts us : List (α × β × β)} (ht : BoundaryLinks incoming ts) (hu : BoundaryLinks incoming us)
    (he : ts.map (fun p => (p.1, p.2.2)) = us.map (fun p => (p.1, p.2.2))) : ts = us := by
  induction ts generalizing incoming us with
  | nil =>
    cases us with
    | nil => rfl
    | cons u us => simp at he
  | cons t ts ih =>
    rcases t with ⟨a, left, right⟩
    cases us with
    | nil => simp at he
    | cons u us =>
      rcases u with ⟨a', left', right'⟩
      have hh := List.cons.inj he
      have ha : a = a' := congrArg Prod.fst hh.1
      have hr : right = right' := congrArg Prod.snd hh.1
      have hl : left = left' := ht.1.trans hu.1.symm
      subst a'
      subst left'
      subst right'
      have hrest := ih right ht.2 hu.2 hh.2
      rw [hrest]

end BipartiteShape

namespace Cactus
open Quantitative

theorem encode_h1NeighborsUnique (t : DerivationTree) : (encode t).toShape.H1NeighborsUnique := by
  apply BipartiteShape.h1NeighborsUnique_of_column_le_two
  intro c
  have h := encode_regularColumns t c
  have hc : (c : ℕ) < (encode t).interior + 2 := c.isLt
  change (∑ a : Fin (encode t).squares, (encode t).edge a c) ≤ 2
  have hcol : (encode t).column c ≤ 2 := by rw [h]; split_ifs <;> omega
  simpa [FramedShape.column, FramedShape.value, hc] using hcol

end Cactus
end EllipsoidFitting.Graph

end
