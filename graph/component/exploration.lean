import graph.regular.wick_partition
import graph.unmatched_receiver_budget
import graph.rooted.transport_encoder
import graph.regular.component_partition

/-!
# Exploration

This module collects the following parts, each in its own section:

- `wick_transport`: Every actual regular-component Wick family is a full-slot transport
- `exploration`: A source-fixed exploration of each regular square component
-/

/-! ## `wick_transport` -/

section

/-!
# Every actual regular-component Wick family is a full-slot transport

The component embeddings come from the actual overlap quotient. All Wick
choices are retained through the exact Wick-to-slot equivalence and normalized
in fixed actual row pair coordinates. Physically uncut roots preserve pairs;
cut owner roots use the six-choice code. No target onto claim is required.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open BipartiteShape

/-- The ambient transport data are finite independent of any decoder. -/
instance component_wick_transport_finite {τ σ : BipartiteShape} {D : Finset τ.Vertex}
    {src : ∀ a : TraceTransport.SquareDomain τ D, τ.RowSlot a.val ≃ FourSlot.Slot}
    {dst : ∀ b : Fin σ.squares, σ.RowSlot b ≃ FourSlot.Slot}
    {good : TraceTransport.SquareDomain τ D → Prop} :
    Finite (TraceTransport.Transport τ σ D src dst good) := by
  apply Finite.of_injective (fun T : TraceTransport.Transport τ σ D src dst good =>
    (T.square, T.circle, T.star))
  intro T U h
  exact TraceTransport.Transport.ext_data (congrArg Prod.fst h)
    (congrArg (fun z => z.2.1) h) (congrArg (fun z => z.2.2) h)

/-- The good source roots are exactly those whose actual owned slots are
untouched by the physical exceptional-vertex cut. -/
def componentGoodOwner {k : ℕ} (ts : Fin k → SquareTree)
    (p : TraceOverlapPattern (fun i => (ts i).encode.toShape)) (i : Fin k)
    (root : TraceCut.Retained (regularDeleted p i))
    (a : TraceTransport.SquareDomain (ts i).encode.toShape (componentDeleted p i root)) : Prop :=
  a.val ∉ (ts i).cutOwnerRoots ((ts i).cutSlots (regularDeleted p i))

/-- The ambient transport type is determined by the physical component,
source and target graphs, and their fixed pair coordinates. -/
abbrev ActualComponentTransport {k : ℕ} (ts : Fin k → SquareTree)
    (p : TraceOverlapPattern (fun i => (ts i).encode.toShape)) (i j : Fin k)
    (root : TraceCut.Retained (regularDeleted p i)) :=
  TraceTransport.Transport (ts i).encode.toShape (ts j).encode.toShape
    (componentDeleted p i root)
    (fun a => (ts i).rowPairCoordinates a.val)
    (fun b => (ts j).rowPairCoordinates b)
    (componentGoodOwner ts p i root)

/-- The exact local equivalence keeps every actual coordinate Wick pairing,
including every permutation of repeated Hermite slots. -/
noncomputable def RegularComponentMatching.wickRowEquiv {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k)
    (root : TraceCut.Retained (regularDeleted p i))
    (e : RegularComponentMatching p i root j)
    (a : TraceTransport.SquareDomain (ts i).encode.toShape (componentDeleted p i root)) :
    RegularSquareWickChoices p i a.val ≃ ClassPreservingEquiv
      (fun s : (ts i).encode.toShape.RowSlot a.val => Quotient.mk p.circle ⟨i, s.1⟩)
      (fun s : (ts j).encode.toShape.RowSlot (e.map.square a) => Quotient.mk p.circle ⟨j, s.1⟩) :=
  regularSquareWickEquiv p i j e.partner_ne a.val (e.map.square a) (e.square_class a)
    (square_class_exclusive_of_appearance_pair p i j a.val
      (component_appearance_pair d p hindex h i j root e.appearance_pair (.inl a.val) a.property))

/-- Construct the actual transport; partition recognition is proved from the
owned route and is not part of the input. -/
noncomputable def RegularComponentMatching.wickTransport {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k)
    (root : TraceCut.Retained (regularDeleted p i))
    (e : RegularComponentMatching p i root j)
    (w : ∀ a : TraceTransport.SquareDomain (ts i).encode.toShape (componentDeleted p i root),
      RegularSquareWickChoices p i a.val) : ActualComponentTransport ts p i j root := by
  classical
  let f (a : TraceTransport.SquareDomain (ts i).encode.toShape (componentDeleted p i root)) :=
    RegularComponentMatching.wickRowEquiv ts d p hindex h i j root e a (w a)
  refine
    { square := e.map.square
      circle := e.map.circle
      star := fun a => SquareTree.normalizeRowEquiv (ts i) (ts j) a.val (e.map.square a) (f a).val
      compatible := ?_
      preserves := ?_ }
  · intro a s hs
    rw [SquareTree.normalizeRowEquiv_slot]
    exact RegularComponentMatching.classPreserving_circle p i j root e a (f a) s hs
  · intro a hgood
    apply SquareTree.normalizeRowEquiv_preservesPairs
    exact RegularComponentMatching.classPreserving_partition_preserved ts p i j root e a hgood (f a)

/-- The full transport loses no actual Wick choices. The same slot family
therefore accounts jointly for orientation and Wick multiplicity. -/
theorem RegularComponentMatching.wickTransport_injective {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k)
    (root : TraceCut.Retained (regularDeleted p i))
    (e : RegularComponentMatching p i root j) :
    Function.Injective (RegularComponentMatching.wickTransport ts d p hindex h i j root e) := by
  intro w v hwv
  funext a
  apply (RegularComponentMatching.wickRowEquiv ts d p hindex h i j root e a).injective
  apply Subtype.ext
  apply Equiv.ext
  intro s
  have hstar := congrArg (fun T : ActualComponentTransport ts p i j root => T.star a) hwv
  have hslot := congrArg (fun f : FourSlot.Slot ≃ FourSlot.Slot =>
    ((ts j).rowPairCoordinates (e.map.square a)).symm
      (f ((ts i).rowPairCoordinates a.val s))) hstar
  simpa only [RegularComponentMatching.wickTransport, SquareTree.normalizeRowEquiv_slot] using hslot

/-- The actual finite family of coordinate Wick choices injects into the
ambient full-slot transports, rather than requiring an independent factor. -/
theorem RegularComponentMatching.wickFamily_card_le {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k)
    (root : TraceCut.Retained (regularDeleted p i))
    (e : RegularComponentMatching p i root j) :
    Nat.card (∀ a : TraceTransport.SquareDomain (ts i).encode.toShape (componentDeleted p i root),
      RegularSquareWickChoices p i a.val) ≤ Nat.card (ActualComponentTransport ts p i j root) := by
  exact Nat.card_le_card_of_injective _
    (RegularComponentMatching.wickTransport_injective ts d p hindex h i j root e)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `exploration` -/

section

/-!
# A source-fixed exploration of each regular square component

A shortest path supplies a predecessor of strictly smaller rank, without
recording any target images. Projecting actual retained bipartite paths onto
successive distinct square rows gives such an exploration for every regular
component containing a square. Each exploration edge remembers its common
retained circle. Isolated circle components are separate root seed cases.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.TraceTransport

universe u

variable {α : Type u}

/-- A path with an explicit natural length, used only to fix source ranks. -/
inductive LengthPath (R : α → α → Prop) (root : α) : α → ℕ → Prop where
  | root : LengthPath R root root 0
  | tail {x y : α} {n : ℕ} : LengthPath R root x n → R x y → LengthPath R root y (n + 1)

theorem exists_lengthPath {R : α → α → Prop} {root x : α}
    (h : Relation.ReflTransGen R root x) : ∃ n, LengthPath R root x n := by
  induction h with
  | refl => exact ⟨0, .root⟩
  | tail _ hstep ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, hn.tail hstep⟩

theorem LengthPath.last {R : α → α → Prop} {root x : α} {n : ℕ}
    (h : LengthPath R root x n) (hx : x ≠ root) :
    ∃ y m, n = m + 1 ∧ LengthPath R root y m ∧ R y x := by
  cases h with
  | root => exact (hx rfl).elim
  | @tail y x m hp hyx => exact ⟨y, m, rfl, hp, hyx⟩

/-- Every root-connected relation admits a fixed source rank and lower-rank
predecessors. No target-dependent entering slots or graph decoder is assumed. -/
theorem exists_source_rank (R : α → α → Prop) (root : α)
    (hconnected : ∀ x, Relation.ReflTransGen R root x) :
    ∃ rank : α → ℕ, rank root = 0 ∧
      ∀ x, x ≠ root → ∃ y, rank y < rank x ∧ R y x := by
  classical
  let hex (x : α) := exists_lengthPath (hconnected x)
  let rank (x : α) := Nat.find (hex x)
  refine ⟨rank, ?_, ?_⟩
  · apply Nat.eq_zero_of_le_zero
    exact Nat.find_min' (hex root) LengthPath.root
  · intro x hx
    have hp : LengthPath R root x (rank x) := Nat.find_spec (hex x)
    obtain ⟨y, m, hm, hprev, hstep⟩ := hp.last hx
    refine ⟨y, ?_, hstep⟩
    have hy : rank y ≤ m := Nat.find_min' (hex y) hprev
    omega

end EllipsoidFitting.Graph.TraceTransport

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- The square vertices of one actual retained component. -/
abbrev RegularComponentSquare {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (root : TraceCut.Retained (regularDeleted p i)) :=
  {a : Fin (τ i).squares // (.inl a : (τ i).Vertex) ∉ componentDeleted p i root}

/-- A source exploration edge crosses one retained circle between two
DIFFERENT square rows. Such bridges use index one in both target rows. -/
def regularSquareStep {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (root : TraceCut.Retained (regularDeleted p i))
    (a b : RegularComponentSquare p i root) : Prop :=
  a ≠ b ∧ ∃ c : Fin (τ i).circles,
    (.inr c : (τ i).Vertex) ∉ regularDeleted p i ∧
      (τ i).index a.val c ≠ 0 ∧ (τ i).index b.val c ≠ 0

/-- Projecting actual retained paths gives square-to-square connectivity of
each component rooted at a square, without a target-dependent spanning tree. -/
theorem regular_square_step_connected {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (a : Fin (τ i).squares)
    (ha : (.inl a : (τ i).Vertex) ∉ regularDeleted p i) :
    let root : TraceCut.Retained (regularDeleted p i) := ⟨.inl a, ha⟩
    let a0 : RegularComponentSquare p i root := ⟨a, root_not_mem_componentDeleted p i root⟩
    ∀ b : RegularComponentSquare p i root,
      Relation.ReflTransGen (regularSquareStep p i root) a0 b := by
  let root : TraceCut.Retained (regularDeleted p i) := ⟨.inl a, ha⟩
  let a0 : RegularComponentSquare p i root := ⟨a, root_not_mem_componentDeleted p i root⟩
  have hproject {x : TraceCut.Retained (regularDeleted p i)}
      (hpath : Relation.ReflTransGen (TraceCut.retainedStep (τ i).Adjacent (regularDeleted p i)) root x) :
      match x.val with
      | .inl b => ∃ hb : (.inl b : (τ i).Vertex) ∉ componentDeleted p i root,
          Relation.ReflTransGen (regularSquareStep p i root) a0 ⟨b, hb⟩
      | .inr c => ∃ b : RegularComponentSquare p i root,
          Relation.ReflTransGen (regularSquareStep p i root) a0 b ∧ (τ i).index b.val c ≠ 0 := by
    induction hpath with
    | refl => exact ⟨a0.property, .refl⟩
    | @tail z w hprev hzw ih =>
      rcases z with ⟨z, hz⟩
      rcases w with ⟨w, hw⟩
      cases z with
      | inl b =>
        cases w with
        | inl b' => exact hzw.elim
        | inr c =>
          obtain ⟨hb, hreach⟩ := ih
          exact ⟨⟨b, hb⟩, hreach, hzw⟩
      | inr c =>
        cases w with
        | inl b' =>
          obtain ⟨b, hreach, hbc⟩ := ih
          have hb' : (.inl b' : (τ i).Vertex) ∉ componentDeleted p i root :=
            (not_mem_componentDeleted_iff p i root (.inl b')).mpr ⟨hw, hprev.tail hzw⟩
          refine ⟨hb', ?_⟩
          by_cases heq : b.val = b'
          · have hsub : b = (⟨b', hb'⟩ : RegularComponentSquare p i root) := Subtype.ext heq
            exact hsub ▸ hreach
          · exact hreach.tail ⟨fun h => heq (congrArg Subtype.val h), c, hz, hbc, hzw⟩
        | inr c' => exact hzw.elim
  change ∀ b : RegularComponentSquare p i root,
    Relation.ReflTransGen (regularSquareStep p i root) a0 b
  intro b
  obtain ⟨hb, hpath⟩ := (not_mem_componentDeleted_iff p i root (.inl b.val)).mp b.property
  obtain ⟨_, hreach⟩ := hproject hpath
  exact hreach

/-- An actual source-only lower-rank predecessor exploration for every regular
component containing a square. Entering target slots are not recorded here. -/
theorem regular_component_source_rank {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (a : Fin (τ i).squares)
    (ha : (.inl a : (τ i).Vertex) ∉ regularDeleted p i) :
    let root : TraceCut.Retained (regularDeleted p i) := ⟨.inl a, ha⟩
    let a0 : RegularComponentSquare p i root := ⟨a, root_not_mem_componentDeleted p i root⟩
    ∃ rank : RegularComponentSquare p i root → ℕ, rank a0 = 0 ∧
      ∀ b, b ≠ a0 → ∃ c, rank c < rank b ∧ regularSquareStep p i root c b := by
  exact TraceTransport.exists_source_rank _ _ (regular_square_step_connected p i a ha)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
