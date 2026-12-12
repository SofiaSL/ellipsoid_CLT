import graph.critical.repeated_circle_completion
import graph.critical.zero_circle_root
import graph.critical.even_restriction_confinement

/-!
# Original owner component

This module collects the following parts, each in its own section:

- `last_circle_components`: One source seed per middle circle for unanchored LAST components
- `original_owner_component`: The actual owned restriction in original derivation coordinates
-/

/-! ## `last_circle_components` -/

section

/-!
# One source seed per middle circle for unanchored LAST components

Rows of one actual regular-LAST component are joined through all shared
local circles, including pure and repeated-edge columns. An S component
either touches an exceptional row or an actual middle circle. All LAST
rows incident to one circle belong to the same component. Choosing one
middle circle for each component without an exceptional anchor is
therefore injective. This counts source seeds, not target mate records.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev LastRegularRow {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k) :=
  {a : Fin (Shapes ts i).squares //
    RegularSquare ts p ⟨i,a⟩ ∧ squareLast p ⟨i,a⟩ = i}

def lastRegularRowStep {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k)
    (a b : LastRegularRow ts p i) : Prop :=
  ∃ c : Fin (Shapes ts i).circles,
    (Shapes ts i).index a.val c ≠ 0 ∧ (Shapes ts i).index b.val c ≠ 0

abbrev LastRegularRowReach {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k) :=
  Relation.ReflTransGen (lastRegularRowStep ts p i)

def lastRowExceptionalPort {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k)
    (a : LastRegularRow ts p i) : Prop :=
  ∃ e : Fin (Shapes ts i).squares, ∃ c : Fin (Shapes ts i).circles,
    ¬RegularSquare ts p ⟨i,e⟩ ∧ (Shapes ts i).index a.val c ≠ 0 ∧
      (Shapes ts i).index e c ≠ 0

/-- No artificial middle-circle cut is imposed on the component. In
particular two LAST rows at the same middle circle remain connected. -/
theorem S_last_component_exceptional_or_middle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hS : MiddleBlockStep p i) (a : LastRegularRow ts p i) :
    ∃ b : LastRegularRow ts p i, LastRegularRowReach ts p i a b ∧
      (lastRowExceptionalPort ts p i b ∨
        ∃ c : Fin (Shapes ts i).circles,
          BlockMiddleCircle p i c ∧ (Shapes ts i).index b.val c ≠ 0) := by
  classical
  by_contra hn
  have hnoMiddle (b : LastRegularRow ts p i)
      (hb : LastRegularRowReach ts p i a b) (c : Fin (Shapes ts i).circles)
      (hbc : (Shapes ts i).index b.val c ≠ 0) : ¬BlockMiddleCircle p i c := by
    intro hc
    exact hn ⟨b,hb,Or.inr ⟨c,hc,hbc⟩⟩
  have hregular (b : LastRegularRow ts p i)
      (hb : LastRegularRowReach ts p i a b) (c : Fin (Shapes ts i).circles)
      (hbc : (Shapes ts i).index b.val c ≠ 0) (u : Fin (Shapes ts i).squares)
      (huc : (Shapes ts i).index u c ≠ 0) : RegularSquare ts p ⟨i,u⟩ := by
    by_contra hu
    exact hn ⟨b,hb,Or.inl ⟨u,c,hu,hbc,huc⟩⟩
  have hproject {v : (Shapes ts i).Vertex}
      (hp : Relation.ReflTransGen (Shapes ts i).Adjacent (.inl a.val) v) :
      match v with
      | .inl b => ∃ hb : RegularSquare ts p ⟨i,b⟩ ∧ squareLast p ⟨i,b⟩ = i,
          LastRegularRowReach ts p i a ⟨b,hb⟩
      | .inr c => ∃ b : LastRegularRow ts p i,
          LastRegularRowReach ts p i a b ∧ (Shapes ts i).index b.val c ≠ 0 := by
    induction hp with
    | refl => exact ⟨a.property,.refl⟩
    | @tail v w hp hstep ih =>
      cases v with
      | inl b =>
        cases w with
        | inl u => exact False.elim hstep
        | inr c =>
          obtain ⟨hb,hreach⟩ := ih
          exact ⟨⟨b,hb⟩,hreach,hstep⟩
      | inr c =>
        cases w with
        | inr e => exact False.elim hstep
        | inl u =>
          obtain ⟨b,hreach,hbc⟩ := ih
          have hu := hregular b hreach c hbc u hstep
          have hul := regular_last_neighbor_of_no_middle_circle ts d p h i b.val u c
            b.property.2 hu hbc hstep (hnoMiddle b hreach c hbc)
          exact ⟨⟨hu,hul⟩,hreach.tail ⟨c,hbc,hstep⟩⟩
  have hpath (v : (Shapes ts i).Vertex) :
      Relation.ReflTransGen (Shapes ts i).Adjacent (.inl a.val) v :=
    (local_shape_path_symm _
      (CactusSeparatorProof.encode_connected (ts i) (.inl a.val))).trans
      (CactusSeparatorProof.encode_connected (ts i) v)
  have hall (b : Fin (Shapes ts i).squares) : squareLast p ⟨i,b⟩ = i :=
    (hproject (hpath (.inl b))).choose.2
  have hnomid (c : Fin (Shapes ts i).circles) : ¬BlockMiddleCircle p i c := by
    obtain ⟨b,hreach,hbc⟩ := hproject (hpath (.inr c))
    exact hnoMiddle b hreach c hbc
  have hzero : middleCircles p i = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro c _
    exact hnomid c
  have hR := lastBlock_of_all_squares_last d p
    (fun j => Cactus.encode_index_le_two (ts j))
    (fun j => Cactus.encode_circle_not_isolated (ts j)) h i hall
    (by rw [hzero,Finset.card_empty]; omega)
  exact hS.2 hR

private theorem lastCirclePort_reach_symm {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k)
    {a b : LastRegularRow ts p i} (h : LastRegularRowReach ts p i a b) :
    LastRegularRowReach ts p i b a := by
  induction h with
  | refl => exact .refl
  | @tail b c hp hbc ih =>
    obtain ⟨e,hbe,hce⟩ := hbc
    exact (Relation.ReflTransGen.single ⟨e,hce,hbe⟩).trans ih

def lastRegularRowSetoid {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k) : Setoid (LastRegularRow ts p i) where
  r := LastRegularRowReach ts p i
  iseqv := ⟨fun _ => .refl,lastCirclePort_reach_symm ts p i,
    fun hab hbc => hab.trans hbc⟩

abbrev LastRegularComponent {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k) :=
  Quotient (lastRegularRowSetoid ts p i)

def lastComponentExceptionalAnchored {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k)
    (C : LastRegularComponent ts p i) : Prop :=
  ∃ a : LastRegularRow ts p i,
    Quotient.mk (lastRegularRowSetoid ts p i) a = C ∧ lastRowExceptionalPort ts p i a

abbrev UnanchoredLastComponent {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k) :=
  {C : LastRegularComponent ts p i // ¬lastComponentExceptionalAnchored ts p i C}

/-- A middle circle has only one LAST-component address, regardless of
whether its column is repeated, pure, mixed, or a trace boundary. -/
theorem last_component_eq_of_shared_circle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k)
    (a b : LastRegularRow ts p i) (c : Fin (Shapes ts i).circles)
    (ha : (Shapes ts i).index a.val c ≠ 0)
    (hb : (Shapes ts i).index b.val c ≠ 0) :
    Quotient.mk (lastRegularRowSetoid ts p i) a =
      Quotient.mk (lastRegularRowSetoid ts p i) b :=
  Quotient.sound (Relation.ReflTransGen.single ⟨c,ha,hb⟩)

theorem unanchored_last_component_has_middle_circle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hS : MiddleBlockStep p i)
    (C : UnanchoredLastComponent ts p i) :
    ∃ c : (middleCircles p i), ∃ a : LastRegularRow ts p i,
      Quotient.mk (lastRegularRowSetoid ts p i) a = C.val ∧
        (Shapes ts i).index a.val c.val ≠ 0 := by
  classical
  let a : LastRegularRow ts p i := Quotient.out C.val
  have ha : Quotient.mk (lastRegularRowSetoid ts p i) a = C.val := Quotient.out_eq C.val
  obtain ⟨b,hab,hE | ⟨c,hc,hbc⟩⟩ := S_last_component_exceptional_or_middle ts d p h i hS a
  · exact False.elim (C.property ⟨b,(Quotient.sound hab).symm.trans ha,hE⟩)
  · exact ⟨⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩,
      b,(Quotient.sound hab).symm.trans ha,hbc⟩

noncomputable def unanchoredLastComponentSeed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hS : MiddleBlockStep p i) :
    UnanchoredLastComponent ts p i → (middleCircles p i) :=
  fun C => Classical.choose (unanchored_last_component_has_middle_circle ts d p h i hS C)

theorem unanchoredLastComponentSeed_injective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hS : MiddleBlockStep p i) :
    Function.Injective (unanchoredLastComponentSeed ts d p h i hS) := by
  classical
  intro C D hCD
  obtain ⟨a,ha,hac⟩ := Classical.choose_spec
    (unanchored_last_component_has_middle_circle ts d p h i hS C)
  obtain ⟨b,hb,hbc⟩ := Classical.choose_spec
    (unanchored_last_component_has_middle_circle ts d p h i hS D)
  have hcircle : (unanchoredLastComponentSeed ts d p h i hS C).val =
      (unanchoredLastComponentSeed ts d p h i hS D).val := congrArg Subtype.val hCD
  change (Shapes ts i).index a.val (unanchoredLastComponentSeed ts d p h i hS C).val ≠ 0 at hac
  change (Shapes ts i).index b.val (unanchoredLastComponentSeed ts d p h i hS D).val ≠ 0 at hbc
  rw [← hcircle] at hbc
  exact Subtype.ext (ha.symm.trans
    ((last_component_eq_of_shared_circle ts p i a b _ hac hbc).trans hb))

/-- The source seed budget is the number of actual middle circles, rather
than twice that number of Fourier slots. No target-image alphabet is counted. -/
theorem unanchoredLastComponent_card_le_middleCircles {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hS : MiddleBlockStep p i) :
    Nat.card (UnanchoredLastComponent ts p i) ≤ (middleCircles p i).card := by
  classical
  calc
    _ ≤ Nat.card (middleCircles p i) := Nat.card_le_card_of_injective
      (unanchoredLastComponentSeed ts d p h i hS)
      (unanchoredLastComponentSeed_injective ts d p h i hS)
    _ = _ := by simp only [Nat.card_eq_fintype_card,Fintype.card_coe]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `original_owner_component` -/

section

/-! # The actual owned restriction in original derivation coordinates

Expansion changes the presentation of an encoded shape, not its incidences.
These definitions transport the actual SquareTree owned restriction into the
original source coordinates. Only its root-connected component is used.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open BipartiteShape

noncomputable def originalOwnedIndex (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (a : Fin σ.squares) :
    Fin σ.squares → Fin σ.circles → ℕ := by
  cases heq
  exact (t.ownedShape a).index

noncomputable abbrev originalOwnedShape (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (a : Fin σ.squares) : BipartiteShape :=
  { squares := σ.squares
    circles := σ.circles
    index := originalOwnedIndex t σ heq a
    left := σ.left
    right := σ.right }

noncomputable def OriginalOwnerUncut (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (D : Finset σ.Vertex) (a : Fin σ.squares) : Prop :=
  Eq.mp (congrArg (fun τ : BipartiteShape => Fin τ.squares) heq.symm) a ∉
    t.cutOwnerRoots (t.cutSlots
      (Eq.mp (congrArg (fun τ : BipartiteShape => Finset τ.Vertex) heq.symm) D))

abbrev OriginalOwnedReach (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (a : Fin σ.squares) :=
  Relation.ReflTransGen (originalOwnedShape t σ heq a).Adjacent (.inl a)

noncomputable def originalOwnedComponentCut (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (a : Fin σ.squares) : Finset σ.Vertex :=
  Finset.univ.filter (fun v => ¬OriginalOwnedReach t σ heq a v)

@[simp] theorem not_mem_originalOwnedComponentCut (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (a : Fin σ.squares) (v : σ.Vertex) :
    v ∉ originalOwnedComponentCut t σ heq a ↔ OriginalOwnedReach t σ heq a v := by
  classical
  simp only [originalOwnedComponentCut, Finset.mem_filter, Finset.mem_univ,
    true_and, not_not]

theorem originalOwnedIndex_le (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (a b : Fin σ.squares) (c : Fin σ.circles) :
    originalOwnedIndex t σ heq a b c ≤ σ.index b c := by
  cases heq
  change (t.ownedShape a).index b c ≤ t.encode.toShape.index b c
  dsimp only [SquareTree.ownedShape]
  split_ifs <;> omega

theorem originalOwned_rows_even (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (a b : Fin σ.squares) :
    Even (∑ c, originalOwnedIndex t σ heq a b c) := by
  cases heq
  exact t.ownedShape_rows_even a b

theorem originalOwned_columns_even (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (a : Fin σ.squares) (c : Fin σ.circles) :
    Even (∑ b, originalOwnedIndex t σ heq a b c) := by
  cases heq
  exact t.ownedShape_columns_even a c

theorem originalOwned_root_active (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (a : Fin σ.squares) :
    ∃ c, originalOwnedIndex t σ heq a a c ≠ 0 := by
  cases heq
  by_contra hn
  push Not at hn
  have hz : (∑ c, (t.ownedShape a).index a c) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    exact hn c
  have hh := t.ownedShape_own_row_sum a
  omega

theorem originalOwned_edge_not_cut (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (D : Finset σ.Vertex) (a : Fin σ.squares)
    (hclean : OriginalOwnerUncut t σ heq D a)
    (b : Fin σ.squares) (c : Fin σ.circles)
    (hbc : originalOwnedIndex t σ heq a b c ≠ 0) :
    (Sum.inl b : σ.Vertex) ∉ D ∧ (Sum.inr c : σ.Vertex) ∉ D := by
  cases heq
  exact t.owned_edge_retained D a hclean b c hbc

theorem originalOwned_reach_not_cut (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (D : Finset σ.Vertex) (a : Fin σ.squares)
    (hclean : OriginalOwnerUncut t σ heq D a)
    {v : σ.Vertex} (hv : OriginalOwnedReach t σ heq a v) : v ∉ D := by
  cases heq
  exact t.owned_root_component_not_cut D a hclean hv

theorem originalOwned_circle_neighbor (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (a : Fin σ.squares) (c : Fin σ.circles)
    (hc : OriginalOwnedReach t σ heq a (.inr c)) :
    ∃ b : Fin σ.squares,
      OriginalOwnedReach t σ heq a (.inl b) ∧ originalOwnedIndex t σ heq a b c ≠ 0 := by
  cases heq
  exact t.owned_component_circle_neighbor a c hc

theorem originalOwned_reached_row_active (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (a b : Fin σ.squares)
    (hb : OriginalOwnedReach t σ heq a (.inl b)) :
    ∃ c, originalOwnedIndex t σ heq a b c ≠ 0 := by
  have hactive {v : σ.Vertex} (hv : OriginalOwnedReach t σ heq a v) :
      match v with
      | .inl b => ∃ c, originalOwnedIndex t σ heq a b c ≠ 0
      | .inr _ => True := by
    induction hv with
    | refl => exact originalOwned_root_active t σ heq a
    | @tail v w hp hstep _ =>
      cases v with
      | inl b =>
        cases w with
        | inl d => exact False.elim hstep
        | inr c => trivial
      | inr c =>
        cases w with
        | inl b => exact ⟨c,hstep⟩
        | inr d => exact False.elim hstep
  exact hactive hb

theorem originalOwned_own_route (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (a : Fin σ.squares) (s q : σ.RowSlot a)
    (hs : ¬σ.ExteriorVertex a (.inr s.1))
    (hq : ¬σ.ExteriorVertex a (.inr q.1)) :
    (originalOwnedShape t σ heq a).ReachAvoid (.inl a) (.inr s.1) (.inr q.1) := by
  cases heq
  exact t.own_slots_reachAvoid_ownedShape a s q
    ((t.rowSlotOwner_eq_self_iff a s).mpr hs) ((t.rowSlotOwner_eq_self_iff a q).mpr hq)

theorem originalOwned_own_route_in_component (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (a : Fin σ.squares) (s : σ.RowSlot a)
    (hs : ¬σ.ExteriorVertex a (.inr s.1)) {v : σ.Vertex}
    (hv : (originalOwnedShape t σ heq a).ReachAvoid (.inl a) (.inr s.1) v) :
    OriginalOwnedReach t σ heq a v := by
  cases heq
  exact t.own_route_in_root_component a s ((t.rowSlotOwner_eq_self_iff a s).mpr hs) hv

theorem originalOwned_adjacent_original (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (a : Fin σ.squares) {x y : σ.Vertex}
    (hxy : (originalOwnedShape t σ heq a).Adjacent x y) : σ.Adjacent x y := by
  cases heq
  exact t.owned_adjacent_original a hxy

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
