import graph.parent_pairs
import graph.square.tree
import graph.routes

/-!
# Outgoing

This module collects the following parts, each in its own section:

- `outgoing`: Canonical ordered outgoing-circle pairs
- `outgoing_cardinality`: Exact number of outgoing orientation profiles
-/

/-! ## `outgoing` -/

section

/-!
# Canonical ordered outgoing-circle pairs

Each square has either one outgoing circle of Hermite index two or two
outgoing circles of index one. The pair is ordered by the actual recursive
tree construction. Its underlying unordered pair is intrinsic: these are
exactly the incident circles outside the exterior component after deleting
the square. Transport through a proper attachment preserves this property.
-/

namespace EllipsoidFitting.Graph
namespace BipartiteShape

/-- The structurally ordered pair of incident circles on the descendant side
of a square. A repeated circle is precisely the terminal Hermite-two case. -/
structure OutgoingPair (τ : BipartiteShape) (a : Fin τ.squares) where
  first : Fin τ.circles
  second : Fin τ.circles
  outside_iff : ∀ c, (τ.index a c ≠ 0 ∧ ¬τ.ExteriorVertex a (.inr c)) ↔
    c = first ∨ c = second
  first_index : τ.index a first = if first = second then 2 else 1
  second_index : τ.index a second = if first = second then 2 else 1

namespace OutgoingPair

def castSquare {τ : BipartiteShape} {a b : Fin τ.squares} (h : a = b)
    (p : OutgoingPair τ a) : OutgoingPair τ b := h ▸ p

@[simp] theorem castSquare_first {τ : BipartiteShape} {a b : Fin τ.squares} (h : a = b)
    (p : OutgoingPair τ a) : (p.castSquare h).first = p.first := by cases h; rfl

@[simp] theorem castSquare_second {τ : BipartiteShape} {a b : Fin τ.squares} (h : a = b)
    (p : OutgoingPair τ a) : (p.castSquare h).second = p.second := by cases h; rfl

/-- The intrinsic outside pair fixes an ordering up to one swap. -/
theorem eq_or_swap {τ : BipartiteShape} {a : Fin τ.squares}
    (p q : OutgoingPair τ a) :
    (q.first = p.first ∧ q.second = p.second) ∨
      (q.first = p.second ∧ q.second = p.first) := by
  have h₁ := (p.outside_iff q.first).mp ((q.outside_iff q.first).mpr (Or.inl rfl))
  have h₂ := (p.outside_iff q.second).mp ((q.outside_iff q.second).mpr (Or.inr rfl))
  have h₃ := (q.outside_iff p.first).mp ((p.outside_iff p.first).mpr (Or.inl rfl))
  have h₄ := (q.outside_iff p.second).mp ((p.outside_iff p.second).mpr (Or.inr rfl))
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · rcases h₄ with h₄ | h₄
    · exact Or.inl ⟨h₁, h₂.trans (h₁.symm.trans h₄.symm)⟩
    · exact Or.inl ⟨h₁, h₄.symm⟩
  · exact Or.inl ⟨h₁, h₂⟩
  · exact Or.inr ⟨h₁, h₂⟩
  · rcases h₃ with h₃ | h₃
    · exact Or.inr ⟨h₁, h₂.trans (h₁.symm.trans h₃.symm)⟩
    · exact Or.inr ⟨h₁, h₃.symm⟩

end OutgoingPair

/-- Induced row-surjective embeddings preserving the exterior side carry the
ordered outgoing data without choosing a new orientation. -/
def Embedding.mapOutgoingPair {τ σ : BipartiteShape} (e : Embedding τ σ)
    (hrow : e.RowSurjective) (a : Fin τ.squares)
    (hext : ∀ x, σ.ExteriorVertex (e.square a) (e.vertexEmbedding x) ↔ τ.ExteriorVertex a x)
    (p : OutgoingPair τ a) : OutgoingPair σ (e.square a) where
  first := e.circle p.first
  second := e.circle p.second
  outside_iff c := by
    constructor
    · rintro ⟨hc, he⟩
      obtain ⟨b, rfl⟩ := hrow a c hc
      have hb : τ.index a b ≠ 0 ∧ ¬τ.ExteriorVertex a (.inr b) :=
        ⟨by simpa only [e.edge] using hc, fun h => he ((hext (.inr b)).mpr h)⟩
      rcases (p.outside_iff b).mp hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · have hp := (p.outside_iff p.first).mpr (Or.inl rfl)
        exact ⟨by simpa only [e.edge] using hp.1, fun h => hp.2 ((hext (.inr p.first)).mp h)⟩
      · have hp := (p.outside_iff p.second).mpr (Or.inr rfl)
        exact ⟨by simpa only [e.edge] using hp.1, fun h => hp.2 ((hext (.inr p.second)).mp h)⟩
  first_index := by rw [e.edge, p.first_index]; simp only [e.circle.injective.eq_iff]
  second_index := by rw [e.edge, p.second_index]; simp only [e.circle.injective.eq_iff]

end BipartiteShape
namespace FramedShape

open BipartiteShape

/-- A leaf's outgoing circle carries index two and occupies both pair slots. -/
def leafOutgoingPair : OutgoingPair leaf.toShape (rootSquare leaf (by decide)) where
  first := ⟨2, by decide⟩
  second := ⟨2, by decide⟩
  outside_iff c := by
    rw [root_exteriorCircle_iff leaf leaf_rootedBoundary (by decide) c]
    fin_cases c <;> decide
  first_index := rfl
  second_index := rfl

/-- A fresh wrapper exposes the old left and right boundaries, in that order. -/
def wrapRootOutgoingPair (τ : FramedShape) :
    OutgoingPair τ.wrap.toShape (rootSquare τ.wrap (by simp [wrap])) where
  first := ⟨2, by change 2 < τ.interior + 2 + 2; omega⟩
  second := ⟨3, by change 3 < τ.interior + 2 + 2; omega⟩
  outside_iff c := by
    rw [root_exteriorCircle_iff τ.wrap (wrap_rootedBoundary τ) (by simp [wrap]) c]
    change ((if (c : ℕ) < 4 then 1 else 0) ≠ 0 ∧
      ¬(c = ⟨0, _⟩ ∨ c = ⟨1, _⟩)) ↔ c = ⟨2, _⟩ ∨ c = ⟨3, _⟩
    simp only [Fin.ext_iff]
    by_cases hc : (c : ℕ) < 4 <;> simp [hc] <;> omega
  first_index := rfl
  second_index := rfl

abbrev OutgoingAssignment (τ : FramedShape) := ∀ a : Fin τ.toShape.squares, OutgoingPair τ.toShape a

def leafOutgoingAssignment : OutgoingAssignment leaf := fun a =>
  leafOutgoingPair.castSquare (Fin.ext (by
    change 0 = (a : ℕ)
    have h : (a : ℕ) < 1 := a.isLt
    omega))

/-- Root first, followed by all old squares shifted by one. -/
def wrapOutgoingAssignment (τ : FramedShape) (p : OutgoingAssignment τ) :
    OutgoingAssignment τ.wrap :=
  Fin.cases (wrapRootOutgoingPair τ)
    (fun a => τ.wrapEmbedding.mapOutgoingPair (wrapEmbedding_rowSurjective τ) a
      (wrap_exteriorVertex_iff τ a) (p a))

@[simp] theorem wrapOutgoingAssignment_image_first (τ : FramedShape) (p : OutgoingAssignment τ)
    (a : Fin τ.toShape.squares) :
    (wrapOutgoingAssignment τ p (τ.wrapEmbedding.square a)).first = τ.wrapEmbedding.circle (p a).first := by
  rfl

@[simp] theorem wrapOutgoingAssignment_image_second (τ : FramedShape) (p : OutgoingAssignment τ)
    (a : Fin τ.toShape.squares) :
    (wrapOutgoingAssignment τ p (τ.wrapEmbedding.square a)).second = τ.wrapEmbedding.circle (p a).second := by
  rfl

/-- Concatenation transports each piece's ordered data through its actual
vertex embedding; the joining circle creates no additional old-square incidence. -/
def joinOutgoingAssignment (τ σ : FramedShape) (p : OutgoingAssignment τ) (q : OutgoingAssignment σ)
    (hcτ : τ.toShape.BoundaryConnected) (hcσ : σ.toShape.BoundaryConnected) :
    OutgoingAssignment (join τ σ) :=
  Fin.addCases
    (fun a => (joinLeftEmbedding τ σ).mapOutgoingPair (joinLeftEmbedding_rowSurjective τ σ) a
      (joinLeft_exteriorVertex_iff τ σ hcσ a) (p a))
    (fun a => ((joinRightEmbedding τ σ).mapOutgoingPair (joinRightEmbedding_rowSurjective τ σ) a
      (joinRight_exteriorVertex_iff τ σ hcτ a) (q a)).castSquare
        (Fin.ext (Nat.add_comm (a : ℕ) τ.squares)))

@[simp] theorem joinOutgoingAssignment_left_first (τ σ : FramedShape)
    (p : OutgoingAssignment τ) (q : OutgoingAssignment σ) (hcτ) (hcσ) (a : Fin τ.toShape.squares) :
    (joinOutgoingAssignment τ σ p q hcτ hcσ ((joinLeftEmbedding τ σ).square a)).first =
      (joinLeftEmbedding τ σ).circle (p a).first := by
  unfold joinOutgoingAssignment
  erw [Fin.addCases_left]
  rfl

@[simp] theorem joinOutgoingAssignment_left_second (τ σ : FramedShape)
    (p : OutgoingAssignment τ) (q : OutgoingAssignment σ) (hcτ) (hcσ) (a : Fin τ.toShape.squares) :
    (joinOutgoingAssignment τ σ p q hcτ hcσ ((joinLeftEmbedding τ σ).square a)).second =
      (joinLeftEmbedding τ σ).circle (p a).second := by
  unfold joinOutgoingAssignment
  erw [Fin.addCases_left]
  rfl

@[simp] theorem joinOutgoingAssignment_right_first (τ σ : FramedShape)
    (p : OutgoingAssignment τ) (q : OutgoingAssignment σ) (hcτ) (hcσ) (a : Fin σ.toShape.squares) :
    (joinOutgoingAssignment τ σ p q hcτ hcσ ((joinRightEmbedding τ σ).square a)).first =
      (joinRightEmbedding τ σ).circle (q a).first := by
  have he : (joinRightEmbedding τ σ).square a = Fin.natAdd τ.squares a :=
    Fin.ext (Nat.add_comm (a : ℕ) τ.squares)
  rw [he]
  unfold joinOutgoingAssignment
  erw [Fin.addCases_right]
  exact OutgoingPair.castSquare_first _ _

@[simp] theorem joinOutgoingAssignment_right_second (τ σ : FramedShape)
    (p : OutgoingAssignment τ) (q : OutgoingAssignment σ) (hcτ) (hcσ) (a : Fin σ.toShape.squares) :
    (joinOutgoingAssignment τ σ p q hcτ hcσ ((joinRightEmbedding τ σ).square a)).second =
      (joinRightEmbedding τ σ).circle (q a).second := by
  have he : (joinRightEmbedding τ σ).square a = Fin.natAdd τ.squares a :=
    Fin.ext (Nat.add_comm (a : ℕ) τ.squares)
  rw [he]
  unfold joinOutgoingAssignment
  erw [Fin.addCases_right]
  exact OutgoingPair.castSquare_second _ _

end FramedShape
namespace SquareTree

open FramedShape

/-- Every encoded square tree connects its exterior boundaries. -/
theorem encode_boundaryConnected (t : SquareTree) : t.encode.toShape.BoundaryConnected := by
  rw [← encode_compress]
  exact Cactus.encode_boundaryConnected t.compress

/-- The horizontal chain of the encoded children. -/
def chainFrame (ts : List SquareTree) : FramedShape := FramedShape.chain (encodeList ts)

theorem chainFrame_boundaryConnected (ts : List SquareTree) (hne : ts ≠ []) :
    (chainFrame ts).toShape.BoundaryConnected := by
  apply FramedShape.chain_boundaryConnected
  · simpa [encodeList_eq_map] using hne
  · intro τ hτ
    rw [encodeList_eq_map] at hτ
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hτ
    exact encode_boundaryConnected t

/-- Ordered assignment for a chain, recursing on the actual tree list. No
preimage of an encoded shape is chosen, even when several child graphs coincide. -/
def chainOutgoingAssignment (ts : List SquareTree)
    (p : ∀ t ∈ ts, OutgoingAssignment t.encode) :
    OutgoingAssignment (FramedShape.chain (encodeList ts)) := by
  match ts with
  | [] => exact fun a => Fin.elim0 a
  | [t] => exact p t (by simp)
  | t :: u :: ts =>
    exact joinOutgoingAssignment t.encode (FramedShape.chain (encodeList (u :: ts)))
      (p t (by simp))
      (chainOutgoingAssignment (u :: ts) (fun v hv => p v (by simp [hv])))
      (encode_boundaryConnected t) (chainFrame_boundaryConnected (u :: ts) (by simp))
termination_by structural ts

/-- Terminal construction in the structural order of the child list. -/
def terminalOutgoingAssignment (ts : List SquareTree)
    (p : ∀ t ∈ ts, OutgoingAssignment t.encode) :
    OutgoingAssignment (FramedShape.terminal (encodeList ts)) := by
  cases ts with
  | nil => exact leafOutgoingAssignment
  | cons t ts => exact wrapOutgoingAssignment _ (chainOutgoingAssignment (t :: ts) p)

/-- Canonical outgoing-circle data for every square of the actual encoded tree.

Paper: Quantitative-sharpening note §6: automorphisms and derivation fibers. -/
def outgoingAssignment (t : SquareTree) : OutgoingAssignment t.encode := by
  match t with
  | .node ts =>
    exact terminalOutgoingAssignment ts (fun u hu => outgoingAssignment u)
termination_by t.size
decreasing_by exact size_lt_parent hu

/-- The recursive assignment uses the actual ordered assignments of the children. -/
theorem outgoingAssignment_node (ts : List SquareTree) :
    outgoingAssignment (.node ts) =
      terminalOutgoingAssignment ts (fun u _ => outgoingAssignment u) := by
  rw [outgoingAssignment]

@[simp] theorem outgoingAssignment_childChain_first (t : SquareTree) (ts : List SquareTree)
    (a : Fin (FramedShape.chain (encodeList (t :: ts))).toShape.squares) :
    (outgoingAssignment (.node (t :: ts))
      ((FramedShape.chain (encodeList (t :: ts))).wrapEmbedding.square a)).first =
      (FramedShape.chain (encodeList (t :: ts))).wrapEmbedding.circle
        (chainOutgoingAssignment (t :: ts) (fun u _ => outgoingAssignment u) a).first := by
  rw [outgoingAssignment_node]
  exact wrapOutgoingAssignment_image_first _ _ a

end SquareTree
end EllipsoidFitting.Graph

end

/-! ## `outgoing_cardinality` -/

section

/-!
# Exact number of outgoing orientation profiles

A square with two distinct outgoing circles has two orientation choices. A
terminal Hermite-two circle occupies both outgoing slots and has one choice.
The parent-pair theorem identifies every Hermite-two incidence with precisely
one repeated outgoing pair, so the total number of profiles is
`2^(squares-indexTwoCount)`. For an encoded derivation, multiplying by the
leaf Hermite factor `2^leafCount` gives exactly `2^cost`
(`Cactus.card_outgoingProfile_mul_leaf_factor`).
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph
namespace BipartiteShape
namespace OutgoingPair

/-- An orientation is identified by its first outgoing circle; no artificial
binary choice is retained when both slots contain the same circle. -/
abbrev Choice {τ : BipartiteShape} {a : Fin τ.squares} (p : OutgoingPair τ a) :=
  {c : Fin τ.circles // c = p.first ∨ c = p.second}

theorem card_choice {τ : BipartiteShape} {a : Fin τ.squares} (p : OutgoingPair τ a) :
    Fintype.card p.Choice = if p.first = p.second then 1 else 2 := by
  change Fintype.card {c : Fin τ.circles // c = p.first ∨ c = p.second} = _
  rw [Fintype.card_subtype]
  have hf : (Finset.univ.filter (fun c => c = p.first ∨ c = p.second)) =
      {p.first, p.second} := by ext c; simp
  rw [hf]
  by_cases h : p.first = p.second <;> simp [h]

/-- Parent incidences have index one, so every index-two incidence is the
unique repeated outgoing circle. -/
theorem index_two_iff {τ : BipartiteShape} {a : Fin τ.squares}
    (p : OutgoingPair τ a) (ha : τ.HasParentPair a) (c : Fin τ.circles) :
    τ.index a c = 2 ↔ p.first = p.second ∧ c = p.first := by
  constructor
  · intro hc
    have hext : ¬τ.ExteriorVertex a (.inr c) := by
      intro he
      obtain ⟨l, r, _, hl, hr, hp⟩ := ha
      have hm := (hp c).mp ⟨by omega, he⟩
      rcases hm with rfl | rfl <;> omega
    have hout := (p.outside_iff c).mp ⟨by omega, hext⟩
    have heq : p.first = p.second := by
      by_contra hn
      have hf := p.first_index
      have hs := p.second_index
      simp only [ite_eq_right hn] at hf hs
      rcases hout with h | h
      · rw [h, hf] at hc
        omega
      · rw [h, hs] at hc
        omega
    refine ⟨heq, ?_⟩
    rcases hout with h | h
    · exact h
    · exact h.trans heq.symm
  · rintro ⟨heq, rfl⟩
    rw [p.first_index, ite_eq_left heq]

/-- Each row has exactly one index-two entry when its outgoing pair repeats,
and none otherwise. -/
theorem row_indexTwoCount {τ : BipartiteShape} {a : Fin τ.squares}
    (p : OutgoingPair τ a) (ha : τ.HasParentPair a) :
    (∑ c : Fin τ.circles, if τ.index a c = 2 then (1 : ℕ) else 0) =
      if p.first = p.second then 1 else 0 := by
  simp_rw [p.index_two_iff ha]
  by_cases h : p.first = p.second <;> simp [h]

end OutgoingPair

/-- One intrinsic outgoing orientation at every actual square vertex. -/
abbrev OutgoingProfile {τ : BipartiteShape} (p : ∀ a, OutgoingPair τ a) :=
  ∀ a, (p a).Choice

theorem repeated_outgoing_count {τ : BipartiteShape} (p : ∀ a, OutgoingPair τ a)
    (hp : τ.ParentPairs) :
    (∑ a, if (p a).first = (p a).second then (1 : ℕ) else 0) =
      ∑ a, ∑ c, if τ.index a c = 2 then (1 : ℕ) else 0 := by
  apply Finset.sum_congr rfl
  intro a _
  exact ((p a).row_indexTwoCount (hp a)).symm

theorem indexTwoCount_le_squares {τ : BipartiteShape} (p : ∀ a, OutgoingPair τ a)
    (hp : τ.ParentPairs) :
    (∑ a, ∑ c, if τ.index a c = 2 then (1 : ℕ) else 0) ≤ τ.squares := by
  rw [← repeated_outgoing_count p hp]
  calc
    _ ≤ ∑ _a : Fin τ.squares, (1 : ℕ) :=
      Finset.sum_le_sum (fun a _ => by split_ifs <;> omega)
    _ = _ := by simp

/-- Exact profile cardinality, derived from the actual incidence indices. -/
theorem card_outgoingProfile {τ : BipartiteShape} (p : ∀ a, OutgoingPair τ a)
    (hp : τ.ParentPairs) :
    Fintype.card (OutgoingProfile p) =
      2 ^ (τ.squares - ∑ a, ∑ c, if τ.index a c = 2 then (1 : ℕ) else 0) := by
  have hpartition :
      (∑ a, if (p a).first = (p a).second then (0 : ℕ) else 1) +
        (∑ a, if (p a).first = (p a).second then (1 : ℕ) else 0) = τ.squares := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _a : Fin τ.squares, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro a _
        split_ifs <;> rfl
      _ = _ := by simp
  have hexp : (∑ a, if (p a).first = (p a).second then (0 : ℕ) else 1) =
      τ.squares - ∑ a, ∑ c, if τ.index a c = 2 then (1 : ℕ) else 0 := by
    rw [← repeated_outgoing_count p hp]
    omega
  calc
    _ = ∏ a, Fintype.card (p a).Choice := Fintype.card_pi
    _ = ∏ a, 2 ^ (if (p a).first = (p a).second then (0 : ℕ) else 1) := by
      apply Finset.prod_congr rfl
      intro a _
      rw [OutgoingPair.card_choice]
      split_ifs <;> rfl
    _ = 2 ^ (∑ a, if (p a).first = (p a).second then (0 : ℕ) else 1) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    _ = _ := by rw [hexp]

/-- The Hermite-two factorial contribution and the number of outgoing
orientations together consume exactly one factor two per square. -/
theorem card_outgoingProfile_mul_two_pow {τ : BipartiteShape}
    (p : ∀ a, OutgoingPair τ a) (hp : τ.ParentPairs) :
    Fintype.card (OutgoingProfile p) *
      2 ^ (∑ a, ∑ c, if τ.index a c = 2 then (1 : ℕ) else 0) = 2 ^ τ.squares := by
  rw [card_outgoingProfile p hp, ← pow_add,
    Nat.sub_add_cancel (indexTwoCount_le_squares p hp)]

end BipartiteShape
namespace Cactus
open Quantitative BipartiteShape

/-- Canonical outgoing data on the original decorated derivation's graph. -/
def outgoingAssignment (t : DerivationTree) : FramedShape.OutgoingAssignment (encode t) := by
  rw [← SquareTree.encode_expand]
  exact SquareTree.outgoingAssignment (SquareTree.expand t)

/-- Multiplying the number of outgoing profiles by the leaf factor
`2^leafCount` gives exactly `2^cost`.

Paper: Quantitative-sharpening note §6: automorphisms and derivation fibers. -/
theorem card_outgoingProfile_mul_leaf_factor (t : DerivationTree)
    (p : ∀ a, OutgoingPair (encode t).toShape a) :
    Fintype.card (BipartiteShape.OutgoingProfile p) * 2 ^ t.leafCount = 2 ^ t.cost := by
  calc
    _ = Fintype.card (BipartiteShape.OutgoingProfile p) *
        2 ^ (∑ a, ∑ c, if (encode t).toShape.index a c = 2 then (1 : ℕ) else 0) := by
      rw [encode_indexTwoCount]
    _ = 2 ^ (encode t).toShape.squares :=
      BipartiteShape.card_outgoingProfile_mul_two_pow p (encode_parentPairs t)
    _ = _ := by rw [FramedShape.toShape_squares, encode_squares]

end Cactus
end EllipsoidFitting.Graph

end
