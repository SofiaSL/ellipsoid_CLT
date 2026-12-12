import graph.regular.component_partition
import graph.component.exploration
import graph.rooted.transport_encoder
import graph.regular.mate_transport

/-!
# Wick transport

This module collects the following parts, each in its own section:

- `components`: Components determined solely by physical vertex cuts
- `exploration`: Source-only geometry on physical components
- `wick_transport`: Actual Wick transports in ambient physical component types
-/

/-! ## `components` -/

section

/-!
# Components determined solely by physical vertex cuts

The ambient component set and its support depend only on the source graph
and the explicitly stored removed vertices. They do not depend on an overlap
quotient or a hidden partner map. Actual overlap components identify with
these physical components by their ordinary retained graph paths.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.PhysicalCut

open BipartiteShape

abbrev Component (τ : BipartiteShape) (D : Finset τ.Vertex) :=
  TraceCut.Component τ.Adjacent (fun _ _ h => h.symm) D

abbrev componentSetoid (τ : BipartiteShape) (D : Finset τ.Vertex) :=
  TraceCut.componentSetoid τ.Adjacent (fun _ _ h => h.symm) D

/-- Remove every vertex outside the specified retained graph component. -/
noncomputable def componentDeleted (τ : BipartiteShape) (D : Finset τ.Vertex)
    (C : Component τ D) : Finset τ.Vertex :=
  Finset.univ.filter (fun x => ¬∃ hx : x ∉ D,
    Quotient.mk (componentSetoid τ D) ⟨x, hx⟩ = C)

theorem not_mem_componentDeleted_iff (τ : BipartiteShape) (D : Finset τ.Vertex)
    (C : Component τ D) (x : τ.Vertex) :
    x ∉ componentDeleted τ D C ↔ ∃ hx : x ∉ D,
      Quotient.mk (componentSetoid τ D) ⟨x, hx⟩ = C := by
  classical
  simp only [componentDeleted, Finset.mem_filter, Finset.mem_univ, true_and, not_not]

/-- Rooted path membership is exactly physical component membership. -/
theorem not_mem_componentDeleted_root_iff (τ : BipartiteShape) (D : Finset τ.Vertex)
    (root : TraceCut.Retained D) (x : τ.Vertex) :
    x ∉ componentDeleted τ D (Quotient.mk (componentSetoid τ D) root) ↔
      ∃ hx : x ∉ D,
        Relation.ReflTransGen (TraceCut.retainedStep τ.Adjacent D) root ⟨x, hx⟩ := by
  rw [not_mem_componentDeleted_iff]
  constructor
  · rintro ⟨hx, hclass⟩
    exact ⟨hx, Quotient.exact hclass.symm⟩
  · rintro ⟨hx, hpath⟩
    exact ⟨hx, (Quotient.sound hpath).symm⟩

abbrev Square (τ : BipartiteShape) (D : Finset τ.Vertex) (C : Component τ D) :=
  {a : Fin τ.squares // (.inl a : τ.Vertex) ∉ componentDeleted τ D C}

abbrev Circle (τ : BipartiteShape) (D : Finset τ.Vertex) (C : Component τ D) :=
  {c : Fin τ.circles // (.inr c : τ.Vertex) ∉ componentDeleted τ D C}

/-- Whether the physical component needs a square-root transport record. -/
def HasSquare (τ : BipartiteShape) (D : Finset τ.Vertex) (C : Component τ D) : Prop :=
  Nonempty (Square τ D C)

/-- A source-only root choice, determined from the physical graph component. -/
noncomputable def rootSquare (τ : BipartiteShape) (D : Finset τ.Vertex)
    (C : Component τ D) (h : HasSquare τ D C) : Square τ D C := Classical.choice h

/-- The chosen square is physically retained. -/
theorem rootSquare_retained (τ : BipartiteShape) (D : Finset τ.Vertex)
    (C : Component τ D) (h : HasSquare τ D C) :
    (.inl (rootSquare τ D C h).val : τ.Vertex) ∉ D :=
  ((not_mem_componentDeleted_iff τ D C _).mp (rootSquare τ D C h).property).choose

noncomputable def rootVertex (τ : BipartiteShape) (D : Finset τ.Vertex)
    (C : Component τ D) (h : HasSquare τ D C) : TraceCut.Retained D :=
  ⟨.inl (rootSquare τ D C h).val, rootSquare_retained τ D C h⟩

theorem rootVertex_class (τ : BipartiteShape) (D : Finset τ.Vertex)
    (C : Component τ D) (h : HasSquare τ D C) :
    Quotient.mk (componentSetoid τ D) (rootVertex τ D C h) = C :=
  ((not_mem_componentDeleted_iff τ D C _).mp (rootSquare τ D C h).property).choose_spec

/-- A component without retained squares has no slot whose square endpoint
is retained. Such slots are already part of the explicit cut-slot data. -/
theorem noSquare_incident_square_deleted (τ : BipartiteShape) (D : Finset τ.Vertex)
    (C : Component τ D) (h : ¬HasSquare τ D C)
    (c : Circle τ D C) (a : Fin τ.squares) (hpos : τ.index a c.val ≠ 0) :
    (.inl a : τ.Vertex) ∈ D := by
  classical
  by_contra ha
  obtain ⟨hc, hclass⟩ := (not_mem_componentDeleted_iff τ D C (.inr c.val)).mp c.property
  have hpath : Relation.ReflTransGen (TraceCut.retainedStep τ.Adjacent D)
      ⟨.inr c.val, hc⟩ ⟨.inl a, ha⟩ := .single hpos
  have haclass : Quotient.mk (componentSetoid τ D) ⟨.inl a, ha⟩ = C :=
    (Quotient.sound hpath).symm.trans hclass
  exact h ⟨⟨a, (not_mem_componentDeleted_iff τ D C (.inl a)).mpr ⟨ha, haclass⟩⟩⟩

/-- The physical component relation is symmetric by actual graph paths. -/
theorem same_component_of_adjacent (τ : BipartiteShape) (D : Finset τ.Vertex)
    (x y : TraceCut.Retained D) (h : τ.Adjacent x.val y.val) :
    Quotient.mk (componentSetoid τ D) x = Quotient.mk (componentSetoid τ D) y :=
  Quotient.sound (Relation.ReflTransGen.single h)

end EllipsoidFitting.Graph.PhysicalCut

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Existing overlap-rooted support is exactly the physical graph support;
this equality removes `p` from ambient component code types once physical
removed vertices have been stored. -/
theorem componentDeleted_eq_physical {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (root : TraceCut.Retained (regularDeleted p i)) :
    componentDeleted p i root = PhysicalCut.componentDeleted (τ i) (regularDeleted p i)
      (Quotient.mk (PhysicalCut.componentSetoid (τ i) (regularDeleted p i)) root) := by
  classical
  ext x
  have hnot : x ∉ componentDeleted p i root ↔
      x ∉ PhysicalCut.componentDeleted (τ i) (regularDeleted p i)
        (Quotient.mk (PhysicalCut.componentSetoid (τ i) (regularDeleted p i)) root) := by
    rw [not_mem_componentDeleted_iff, PhysicalCut.not_mem_componentDeleted_root_iff]
    rfl
  exact not_iff_not.mp hnot

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `exploration` -/

section

/-!
# Source-only geometry on physical components

All choices here depend solely on the graph, its stored vertex cut and its
retained component. They can therefore be used as common ambient codebooks
for different overlap patterns having the same physical cut record.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.PhysicalCut

open BipartiteShape

/-- Bridges of distinct retained square rows through a retained circle. -/
def squareStep (τ : BipartiteShape) (D : Finset τ.Vertex) (C : Component τ D)
    (a b : Square τ D C) : Prop :=
  a ≠ b ∧ ∃ c : Circle τ D C, τ.index a.val c.val ≠ 0 ∧ τ.index b.val c.val ≠ 0

/-- The physical source square graph is connected whenever the component
contains a square. -/
theorem square_connected (τ : BipartiteShape) (D : Finset τ.Vertex)
    (C : Component τ D) (h : HasSquare τ D C) :
    ∀ b : Square τ D C, Relation.ReflTransGen (squareStep τ D C) (rootSquare τ D C h) b := by
  let r := rootVertex τ D C h
  let a0 := rootSquare τ D C h
  have hrclass : Quotient.mk (componentSetoid τ D) r = C := rootVertex_class τ D C h
  have hproject {x : TraceCut.Retained D}
      (hpath : Relation.ReflTransGen (TraceCut.retainedStep τ.Adjacent D) r x) :
      match x.val with
      | .inl b => ∃ hb : (.inl b : τ.Vertex) ∉ componentDeleted τ D C,
          Relation.ReflTransGen (squareStep τ D C) a0 ⟨b, hb⟩
      | .inr c => ∃ b : Square τ D C,
          Relation.ReflTransGen (squareStep τ D C) a0 b ∧ τ.index b.val c ≠ 0 := by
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
          have hbclass : Quotient.mk (componentSetoid τ D) ⟨.inl b', hw⟩ = C :=
            (Quotient.sound (hprev.tail hzw)).symm.trans hrclass
          have hb' : (.inl b' : τ.Vertex) ∉ componentDeleted τ D C :=
            (not_mem_componentDeleted_iff τ D C _).mpr ⟨hw, hbclass⟩
          have hcclass : Quotient.mk (componentSetoid τ D) ⟨.inr c, hz⟩ = C :=
            (Quotient.sound hprev).symm.trans hrclass
          have hc : (.inr c : τ.Vertex) ∉ componentDeleted τ D C :=
            (not_mem_componentDeleted_iff τ D C _).mpr ⟨hz, hcclass⟩
          refine ⟨hb', ?_⟩
          by_cases heq : b.val = b'
          · have hsub : b = (⟨b', hb'⟩ : Square τ D C) := Subtype.ext heq
            exact hsub ▸ hreach
          · exact hreach.tail ⟨fun hh => heq (congrArg Subtype.val hh), ⟨c, hc⟩, hbc, hzw⟩
        | inr c' => exact hzw.elim
  intro b
  obtain ⟨hb, hbclass⟩ := (not_mem_componentDeleted_iff τ D C (.inl b.val)).mp b.property
  have hpath : Relation.ReflTransGen (TraceCut.retainedStep τ.Adjacent D) r ⟨.inl b.val, hb⟩ :=
    Quotient.exact (hrclass.trans hbclass.symm)
  obtain ⟨_, hreach⟩ := hproject hpath
  exact hreach

/-- Every retained circle in a square-containing component has a retained
square neighbor. -/
theorem circle_covered (τ : BipartiteShape) (D : Finset τ.Vertex)
    (C : Component τ D) (h : HasSquare τ D C) :
    ∀ c : Circle τ D C, ∃ a : Square τ D C, τ.index a.val c.val ≠ 0 := by
  let r := rootVertex τ D C h
  have hrclass : Quotient.mk (componentSetoid τ D) r = C := rootVertex_class τ D C h
  intro c
  obtain ⟨hc, hcclass⟩ := (not_mem_componentDeleted_iff τ D C (.inr c.val)).mp c.property
  have hpath : Relation.ReflTransGen (TraceCut.retainedStep τ.Adjacent D) r ⟨.inr c.val, hc⟩ :=
    Quotient.exact (hrclass.trans hcclass.symm)
  rcases hpath.cases_tail with heq | ⟨v, hprefix, hstep⟩
  · have heq' : (.inr c.val : τ.Vertex) = .inl (rootSquare τ D C h).val := congrArg Subtype.val heq
    cases heq'
  · rcases v with ⟨v, hv⟩
    cases v with
    | inl a =>
      have haclass : Quotient.mk (componentSetoid τ D) ⟨.inl a, hv⟩ = C :=
        (Quotient.sound hprefix).symm.trans hrclass
      exact ⟨⟨a, (not_mem_componentDeleted_iff τ D C _).mpr ⟨hv, haclass⟩⟩, hstep⟩
    | inr d => exact hstep.elim

/-- Source-only slots and lower-rank predecessors, with no target map in the
statement or construction. -/
theorem encoder_geometry (τ : BipartiteShape) (D : Finset τ.Vertex)
    (C : Component τ D) (h : HasSquare τ D C)
    (src : ∀ a : Square τ D C, τ.RowSlot a.val ≃ FourSlot.Slot) :
    ∃ (enter : ∀ a : Square τ D C, τ.RowSlot a.val) (rank : Square τ D C → ℕ),
      (∀ a, a ≠ rootSquare τ D C h → ∃ p, rank p < rank a ∧ ∃ c : Circle τ D C,
        τ.index p.val c.val ≠ 0 ∧ (enter a).1 = c.val) ∧
      (∀ c : Circle τ D C, ∃ a : Square τ D C, τ.index a.val c.val ≠ 0) := by
  classical
  let a0 := rootSquare τ D C h
  obtain ⟨rank, _, hparent⟩ := TraceTransport.exists_source_rank
    (squareStep τ D C) a0 (square_connected τ D C h)
  have hex (a : Square τ D C) (ha : a ≠ a0) :
      ∃ p, rank p < rank a ∧ ∃ c : Circle τ D C,
        τ.index p.val c.val ≠ 0 ∧ τ.index a.val c.val ≠ 0 := by
    obtain ⟨p, hp, _, c, hpc, hac⟩ := hparent a ha
    exact ⟨p, hp, c, hpc, hac⟩
  let parent (a : Square τ D C) (ha : a ≠ a0) := (hex a ha).choose
  let circle (a : Square τ D C) (ha : a ≠ a0) := (hex a ha).choose_spec.2.choose
  let enter (a : Square τ D C) : τ.RowSlot a.val :=
    if ha : a = a0 then ha.symm ▸ (src a0).symm (false, false)
    else ⟨(circle a ha).val, ⟨0, Nat.pos_of_ne_zero (hex a ha).choose_spec.2.choose_spec.2⟩⟩
  refine ⟨enter, rank, ?_, circle_covered τ D C h⟩
  intro a ha
  refine ⟨parent a ha, (hex a ha).choose_spec.1, circle a ha,
    (hex a ha).choose_spec.2.choose_spec.1, ?_⟩
  dsimp only [enter]
  rw [dite_eq_right ha]

/-- The canonical ambient entering-slot choice depends only on physical data. -/
noncomputable def sourceEnter (τ : BipartiteShape) (D : Finset τ.Vertex)
    (C : Component τ D) (h : HasSquare τ D C)
    (src : ∀ a : Square τ D C, τ.RowSlot a.val ≃ FourSlot.Slot) :
    ∀ a : Square τ D C, τ.RowSlot a.val := (encoder_geometry τ D C h src).choose

noncomputable def sourceRank (τ : BipartiteShape) (D : Finset τ.Vertex)
    (C : Component τ D) (h : HasSquare τ D C)
    (src : ∀ a : Square τ D C, τ.RowSlot a.val ≃ FourSlot.Slot) : Square τ D C → ℕ :=
  (encoder_geometry τ D C h src).choose_spec.choose

theorem sourcePredecessor (τ : BipartiteShape) (D : Finset τ.Vertex)
    (C : Component τ D) (h : HasSquare τ D C)
    (src : ∀ a : Square τ D C, τ.RowSlot a.val ≃ FourSlot.Slot) :
    ∀ a, a ≠ rootSquare τ D C h →
      ∃ p, sourceRank τ D C h src p < sourceRank τ D C h src a ∧
        ∃ c : Circle τ D C, τ.index p.val c.val ≠ 0 ∧ (sourceEnter τ D C h src a).1 = c.val :=
  (encoder_geometry τ D C h src).choose_spec.choose_spec.1

end EllipsoidFitting.Graph.PhysicalCut

end

/-! ## `wick_transport` -/

section

/-!
# Actual Wick transports in ambient physical component types

Equal stored physical cuts give the same component support and code type,
regardless of the overlap pattern. Every square-containing physical component
of an actual nonzero overlap has its single target block and a full transport
whose slot images are exactly the original global Wick mates.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open BipartiteShape

/-- Physical good-root status contains no overlap quotient parameter. -/
def physicalGoodOwner {k : ℕ} (ts : Fin k → SquareTree)
    (D : ∀ i, Finset (ts i).encode.toShape.Vertex) (i : Fin k)
    (C : PhysicalCut.Component (ts i).encode.toShape (D i))
    (a : PhysicalCut.Square (ts i).encode.toShape (D i) C) : Prop :=
  a.val ∉ (ts i).cutOwnerRoots ((ts i).cutSlots (D i))

abbrev PhysicalComponentTransport {k : ℕ} (ts : Fin k → SquareTree)
    (D : ∀ i, Finset (ts i).encode.toShape.Vertex) (i j : Fin k)
    (C : PhysicalCut.Component (ts i).encode.toShape (D i)) :=
  TraceTransport.Transport (ts i).encode.toShape (ts j).encode.toShape
    (PhysicalCut.componentDeleted (ts i).encode.toShape (D i) C)
    (fun a => (ts i).rowPairCoordinates a.val)
    (fun b => (ts j).rowPairCoordinates b)
    (physicalGoodOwner ts D i C)

/-- The already-constructed normalized transport sends every actual source
Fourier slot to its actual global Wick mate. -/
theorem RegularComponentMatching.wickTransport_mate {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p) (i j : Fin k)
    (root : TraceCut.Retained (regularDeleted p i))
    (e : RegularComponentMatching p i root j)
    (a : TraceTransport.SquareDomain (ts i).encode.toShape (componentDeleted p i root))
    (s : (ts i).encode.toShape.RowSlot a.val) :
    let T := RegularComponentMatching.wickTransport ts d p hindex h i j root e
      (fun a C => W (Quotient.mk p.square ⟨i, a.val⟩, C))
    W.mate (rowSlotOccurrence i a.val s) = rowSlotOccurrence j (T.square a) (T.slot a s) := by
  let f := RegularComponentMatching.wickRowEquiv ts d p hindex h i j root e a
    (fun C => W (Quotient.mk p.square ⟨i, a.val⟩, C))
  change W.mate (rowSlotOccurrence i a.val s) = rowSlotOccurrence j (e.map.square a)
    (((ts j).rowPairCoordinates (e.map.square a)).symm
      (SquareTree.normalizeRowEquiv (ts i) (ts j) a.val (e.map.square a) f.val
        ((ts i).rowPairCoordinates a.val s)))
  rw [SquareTree.normalizeRowEquiv_slot]
  exact regularSquareWickEquiv_mate W i j e.partner_ne a.val (e.map.square a) (e.square_class a)
    (square_class_exclusive_of_appearance_pair p i j a.val
      (component_appearance_pair d p hindex h i j root e.appearance_pair (.inl a.val) a.property)) s

/-- The ambient component transport is constructed from the actual overlap
and Wick witness. Neither its partner block nor a local transport is assumed.
Its ambient type depends only on the stored physical cut `D`. -/
theorem physicalComponentWickTransport_exists {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (D : ∀ i, Finset (ts i).encode.toShape.Vertex) (hD : ∀ i, regularDeleted p i = D i)
    (i : Fin k) (C : PhysicalCut.Component (ts i).encode.toShape (D i))
    (hC : PhysicalCut.HasSquare (ts i).encode.toShape (D i) C) :
    ∃ j, i ≠ j ∧ ∃ T : PhysicalComponentTransport ts D i j C,
      ∀ (a : PhysicalCut.Square (ts i).encode.toShape (D i) C)
        (s : (ts i).encode.toShape.RowSlot a.val),
        W.mate (rowSlotOccurrence i a.val s) = rowSlotOccurrence j (T.square a) (T.slot a s) := by
  classical
  have hDeq : (fun i => regularDeleted p i) = D := funext hD
  subst D
  let a0 := PhysicalCut.rootSquare (ts i).encode.toShape (regularDeleted p i) C hC
  let root := PhysicalCut.rootVertex (ts i).encode.toShape (regularDeleted p i) C hC
  have hareg : Quotient.mk p.square ⟨i, a0.val⟩ ∉ exceptionalSquares p :=
    (square_not_mem_regularDeleted p i a0.val).mp root.property
  have hnonisolated (t : Fin k) (b : Fin (ts t).encode.toShape.squares) :
      ∃ c, (ts t).encode.toShape.index b c ≠ 0 := by
    have hh := Cactus.encode_square_not_isolated (ts t).compress
    rw [SquareTree.encode_compress] at hh
    exact hh b
  obtain ⟨j, hij, ⟨e⟩⟩ := regular_component_matching_exists d p hindex hnonisolated h i a0.val hareg
  have e' : RegularComponentMatching p i root j := e
  have hcomp : componentDeleted p i root =
      PhysicalCut.componentDeleted (ts i).encode.toShape (regularDeleted p i) C := by
    rw [componentDeleted_eq_physical]
    exact congrArg (PhysicalCut.componentDeleted (ts i).encode.toShape (regularDeleted p i))
      (PhysicalCut.rootVertex_class (ts i).encode.toShape (regularDeleted p i) C hC)
  have hexOld : ∃ T : ActualComponentTransport ts p i j root,
      ∀ (a : TraceTransport.SquareDomain (ts i).encode.toShape (componentDeleted p i root))
        (s : (ts i).encode.toShape.RowSlot a.val),
        W.mate (rowSlotOccurrence i a.val s) = rowSlotOccurrence j (T.square a) (T.slot a s) := by
    refine ⟨RegularComponentMatching.wickTransport ts d p hindex h i j root e'
      (fun a C => W (Quotient.mk p.square ⟨i, a.val⟩, C)), ?_⟩
    intro a s
    exact RegularComponentMatching.wickTransport_mate ts d p hindex h W i j root e' a s
  refine ⟨j, hij, ?_⟩
  unfold ActualComponentTransport componentGoodOwner at hexOld
  rw [hcomp] at hexOld
  exact hexOld

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
