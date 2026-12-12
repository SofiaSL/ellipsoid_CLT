import graph.cactus_separator
import graph.even_single_port_component

/-!
# Partition

This module collects the following parts, each in its own section:

- `components`: Starting vertices for components left by a vertex cut
- `partition`: Recognition of an uncut Fourier row partition
-/

/-! ## `components` -/

section

/-!
# Starting vertices for components left by a vertex cut

A retained connected component contains the original root or a retained
neighbor of a removed vertex. Induction on an actual path from the root proves
this without choosing a spanning tree. Consequently component starting points
cost at most one plus the number of actual boundary incidences of the cut.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.TraceCut

universe u

variable {α : Type u}

abbrev Retained (D : Finset α) := {x : α // x ∉ D}

def retainedStep (R : α → α → Prop) (D : Finset α)
    (x y : Retained D) : Prop := R x.val y.val

def componentSetoid (R : α → α → Prop) (hR : Symmetric R) (D : Finset α) :
    Setoid (Retained D) where
  r := Relation.ReflTransGen (retainedStep R D)
  iseqv := ⟨fun _ => .refl,
    fun h => by
      induction h with
      | refl => exact .refl
      | @tail y z hprev hyz ih =>
          have hzy : retainedStep R D z y := hR hyz
          exact (Relation.ReflTransGen.single hzy).trans ih,
    fun h h' => h.trans h'⟩

abbrev Component (R : α → α → Prop) (hR : Symmetric R) (D : Finset α) :=
  Quotient (componentSetoid R hR D)

/-- A boundary incidence remembers its removed endpoint and retained endpoint. -/
abbrev BoundaryPort (R : α → α → Prop) (D : Finset α) :=
  {p : {x : α // x ∈ D} × Retained D // R p.1.val p.2.val}

/-- Every path from the original root supplies a retained component start,
either the root itself or a neighbor of a removed vertex. -/
theorem exists_component_start {R : α → α → Prop} (D : Finset α) (root : α)
    {x : α} (hpath : Relation.ReflTransGen R root x) (hx : x ∉ D) :
    ∃ a : Retained D,
      (a.val = root ∨ ∃ d ∈ D, R d a.val) ∧
        Relation.ReflTransGen (retainedStep R D) a ⟨x, hx⟩ := by
  classical
  revert hx
  induction hpath with
  | refl =>
    intro hx
    exact ⟨⟨root, hx⟩, Or.inl rfl, .refl⟩
  | @tail y z hprev hyz ih =>
    intro hx
    by_cases hy : y ∈ D
    · exact ⟨⟨z, hx⟩, Or.inr ⟨y, hy, hyz⟩, .refl⟩
    · obtain ⟨a, ha, hreach⟩ := ih hy
      exact ⟨a, ha, hreach.tail hyz⟩

/-- All retained components are covered by the root and actual cut incidences. -/
theorem component_card_le [Finite α] (R : α → α → Prop) (hR : Symmetric R)
    (D : Finset α) (root : α)
    (hconnected : ∀ x, Relation.ReflTransGen R root x) :
    Nat.card (Component R hR D) ≤ 1 + Nat.card (BoundaryPort R D) := by
  classical
  let A := {x : Retained D // x.val = root}
  let f : A ⊕ BoundaryPort R D → Component R hR D :=
    Sum.elim (fun a => Quotient.mk _ a.val) (fun p => Quotient.mk _ p.val.2)
  have hf : Function.Surjective f := by
    intro C
    induction C using Quotient.inductionOn with
    | h x =>
      obtain ⟨a, ha, hreach⟩ := exists_component_start D root (hconnected x.val) x.property
      rcases ha with hroot | ⟨d, hd, hda⟩
      · exact ⟨Sum.inl ⟨a, hroot⟩, Quotient.sound hreach⟩
      · exact ⟨Sum.inr ⟨(⟨d, hd⟩, a), hda⟩, Quotient.sound hreach⟩
  have hA : Nat.card A ≤ 1 := by
    have hinj : Function.Injective (fun _ : A => ()) := by
      intro a b _
      apply Subtype.ext
      apply Subtype.ext
      exact a.property.trans b.property.symm
    simpa using Nat.card_le_card_of_injective (fun _ : A => ()) hinj
  have hcard := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_sum] at hcard
  omega

end EllipsoidFitting.Graph.TraceCut

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- The component-start bound for the actual connected Fourier graph of any
encoded cactus and any set of removed vertices. -/
theorem encoded_cut_component_card_le (t : Quantitative.DerivationTree)
    (D : Finset (Cactus.encode t).toShape.Vertex) :
    Nat.card (TraceCut.Component (Cactus.encode t).toShape.Adjacent
      (fun _ _ h => h.symm) D) ≤
      1 + Nat.card (TraceCut.BoundaryPort (Cactus.encode t).toShape.Adjacent D) := by
  apply TraceCut.component_card_le _ _ D (.inr (Cactus.encode t).toShape.left)
  exact CactusSeparatorProof.encode_connected t

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `partition` -/

section

/-!
# Recognition of an uncut Fourier row partition

A cut map is defined only on retained vertices and preserves positive edges.
Actual owner-restricted routes show that an uncut own pair maps into one side
of the target square. Both target sides have two slots, so a full local slot
bijection then preserves the unordered two-plus-two partition. Bad owner
labels are charged directly to removed Fourier slots.

This proves a property of a supplied fragment map; it does not assume or
assert a global decoder or the existence of a fragment reconstruction.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BipartiteShape

/-- A genuine positive-edge map of the retained vertices. Deleted vertices
have no images, and zeros of a cut subgraph need not remain zeros. -/
structure CutPositiveMap (τ σ : BipartiteShape) (D : Finset τ.Vertex) where
  square : {a : Fin τ.squares // (.inl a : τ.Vertex) ∉ D} ↪ Fin σ.squares
  circle : {c : Fin τ.circles // (.inr c : τ.Vertex) ∉ D} ↪ Fin σ.circles
  positive : ∀ a c, τ.index a.val c.val ≠ 0 → σ.index (square a) (circle c) ≠ 0

namespace CutPositiveMap

variable {τ σ : BipartiteShape} {D : Finset τ.Vertex}

/-- The typed map of retained bipartite vertices. -/
def vertex (e : CutPositiveMap τ σ D) : {x : τ.Vertex // x ∉ D} → σ.Vertex
  | ⟨.inl a, ha⟩ => .inl (e.square ⟨a, ha⟩)
  | ⟨.inr c, hc⟩ => .inr (e.circle ⟨c, hc⟩)

theorem vertex_injective (e : CutPositiveMap τ σ D) : Function.Injective e.vertex := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have hab : (⟨a, hx⟩ : {a : Fin τ.squares // (.inl a : τ.Vertex) ∉ D}) = ⟨b, hy⟩ :=
        e.square.injective (Sum.inl.inj h)
      exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val hab))
    | inr d => cases h
  | inr c =>
    cases y with
    | inl b => cases h
    | inr d =>
      have hcd : (⟨c, hx⟩ : {c : Fin τ.circles // (.inr c : τ.Vertex) ∉ D}) = ⟨d, hy⟩ :=
        e.circle.injective (Sum.inr.inj h)
      exact Subtype.ext (congrArg Sum.inr (congrArg Subtype.val hcd))

theorem adjacent_map (e : CutPositiveMap τ σ D)
    (x y : {x : τ.Vertex // x ∉ D}) (h : τ.Adjacent x.val y.val) :
    σ.Adjacent (e.vertex x) (e.vertex y) := by
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  cases x <;> cases y
  · exact h.elim
  · exact e.positive _ _ h
  · exact e.positive _ _ h
  · exact h.elim

end CutPositiveMap

/-- In two finite pairs, homogeneity of one image pair implies preservation
of the entire unordered pair partition. -/
theorem preserves_pairs_of_one_side_constant {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (P : A → Prop) (Q : B → Prop)
    (hP : Fintype.card {x // P x} = 2)
    (hQ : Fintype.card {y // Q y} = 2)
    (hnotQ : Fintype.card {y // ¬Q y} = 2)
    (hconstant : ∀ x y, P x → P y → (Q (e x) ↔ Q (e y))) :
    ∀ x y, (Q (e x) ↔ Q (e y)) ↔ (P x ↔ P y) := by
  classical
  have hnonempty : Nonempty {x // P x} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨s⟩ := hnonempty
  let T := {y : B // Q y ↔ Q (e s.val)}
  have hT : Fintype.card T = 2 := by
    by_cases hs : Q (e s.val)
    · calc
        _ = Fintype.card {y : B // Q y} :=
          Fintype.card_congr (Equiv.subtypeEquivRight (fun y => by simp only [hs, iff_true]))
        _ = 2 := hQ
    · calc
        _ = Fintype.card {y : B // ¬Q y} :=
          Fintype.card_congr (Equiv.subtypeEquivRight (fun y => by simp only [hs, iff_false]))
        _ = 2 := hnotQ
  let f : {x : A // P x} → T := fun x => ⟨e x.val, hconstant x.val s.val x.property s.property⟩
  have hfinj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (e.injective (congrArg Subtype.val h))
  have hfsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hP.trans hT.symm⟩).2
  have hiff (x : A) : P x ↔ (Q (e x) ↔ Q (e s.val)) := by
    constructor
    · exact fun hx => hconstant x s.val hx s.property
    · intro hx
      obtain ⟨z, hz⟩ := hfsurj ⟨e x, hx⟩
      have hzx : z.val = x := e.injective (congrArg Subtype.val hz)
      exact hzx ▸ z.property
  intro x y
  have hx := hiff x
  have hy := hiff y
  tauto

end EllipsoidFitting.Graph.BipartiteShape

namespace EllipsoidFitting.Graph.SquareTree

open BipartiteShape

/-- The full set of distinct Fourier slots in one actual cactus. -/
abbrev FourierSlot (t : SquareTree) := Σ a, t.encode.toShape.RowSlot a

/-- The actual slots incident to at least one deleted vertex. -/
noncomputable def cutSlots (t : SquareTree) (D : Finset t.encode.toShape.Vertex) :
    Finset t.FourierSlot :=
  Finset.univ.filter (fun s => (.inl s.1 : t.encode.toShape.Vertex) ∈ D ∨
    (.inr s.2.1 : t.encode.toShape.Vertex) ∈ D)

theorem mem_cutSlots (t : SquareTree) (D : Finset t.encode.toShape.Vertex)
    (s : t.FourierSlot) :
    s ∈ t.cutSlots D ↔ (.inl s.1 : t.encode.toShape.Vertex) ∈ D ∨
      (.inr s.2.1 : t.encode.toShape.Vertex) ∈ D := by
  classical
  simp only [cutSlots, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A square is charged when some removed slot has that square's owner label. -/
noncomputable def cutOwnerRoots (t : SquareTree) (C : Finset t.FourierSlot) :
    Finset (Fin t.encode.toShape.squares) :=
  Finset.univ.filter (fun a => ∃ s ∈ C, t.circleOwner s.2.1 = some a)

theorem mem_cutOwnerRoots (t : SquareTree) (C : Finset t.FourierSlot)
    (a : Fin t.encode.toShape.squares) :
    a ∈ t.cutOwnerRoots C ↔ ∃ s ∈ C, t.circleOwner s.2.1 = some a := by
  classical
  simp only [cutOwnerRoots, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Distinct bad square roots have distinct owner labels, so each can be
charged to a removed Fourier slot without a cycle-classification argument. -/
theorem cutOwnerRoots_card_le (t : SquareTree) (C : Finset t.FourierSlot) :
    (t.cutOwnerRoots C).card ≤ C.card := by
  classical
  have hsub : (t.cutOwnerRoots C).image some ⊆ C.image (fun s => t.circleOwner s.2.1) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs, howner⟩ := (t.mem_cutOwnerRoots C a).mp ha
    exact Finset.mem_image.mpr ⟨s, hs, howner⟩
  calc
    _ = ((t.cutOwnerRoots C).image some).card :=
      (Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)).symm
    _ ≤ (C.image (fun s => t.circleOwner s.2.1)).card := Finset.card_le_card hsub
    _ ≤ C.card := Finset.card_image_le

/-- Any set of bad regular roots is bounded by the same actual removed slots. -/
theorem bad_regular_roots_card_le (t : SquareTree) (C : Finset t.FourierSlot)
    (B : Finset (Fin t.encode.toShape.squares)) (hB : B ⊆ t.cutOwnerRoots C) :
    B.card ≤ C.card := (Finset.card_le_card hB).trans (t.cutOwnerRoots_card_le C)

theorem own_slot_retained (t : SquareTree) (D : Finset t.encode.toShape.Vertex)
    (a : Fin t.encode.toShape.squares) (hclean : a ∉ t.cutOwnerRoots (t.cutSlots D))
    (b : Fin t.encode.toShape.squares) (s : t.encode.toShape.RowSlot b)
    (howner : t.circleOwner s.1 = some a) :
    (.inl b : t.encode.toShape.Vertex) ∉ D ∧ (.inr s.1 : t.encode.toShape.Vertex) ∉ D := by
  have hn : (⟨b, s⟩ : t.FourierSlot) ∉ t.cutSlots D := by
    intro hs
    exact hclean ((t.mem_cutOwnerRoots (t.cutSlots D) a).mpr ⟨⟨b, s⟩, hs, howner⟩)
  exact not_or.mp (by simpa only [mem_cutSlots] using hn)

theorem owned_edge_retained (t : SquareTree) (D : Finset t.encode.toShape.Vertex)
    (a : Fin t.encode.toShape.squares) (hclean : a ∉ t.cutOwnerRoots (t.cutSlots D))
    (b : Fin t.encode.toShape.squares) (c : Fin t.encode.toShape.circles)
    (hindex : (t.ownedShape a).index b c ≠ 0) :
    (.inl b : t.encode.toShape.Vertex) ∉ D ∧ (.inr c : t.encode.toShape.Vertex) ∉ D := by
  classical
  have howner : t.circleOwner c = some a := by
    by_contra hn
    dsimp only [ownedShape] at hindex
    rw [ite_eq_right hn] at hindex
    exact hindex rfl
  have hpos : 0 < t.encode.toShape.index b c := by
    dsimp only [ownedShape] at hindex
    rw [ite_eq_left howner] at hindex
    omega
  exact own_slot_retained t D a hclean b ⟨c, ⟨0, hpos⟩⟩ howner

theorem owned_adjacent_retained (t : SquareTree) (D : Finset t.encode.toShape.Vertex)
    (a : Fin t.encode.toShape.squares) (hclean : a ∉ t.cutOwnerRoots (t.cutSlots D))
    {x y : t.encode.toShape.Vertex} (h : (t.ownedShape a).Adjacent x y) :
    x ∉ D ∧ y ∉ D := by
  cases x <;> cases y
  · exact h.elim
  · exact owned_edge_retained t D a hclean _ _ h
  · exact (owned_edge_retained t D a hclean _ _ h).symm
  · exact h.elim

theorem owned_adjacent_original (t : SquareTree) (a : Fin t.encode.toShape.squares)
    {x y : t.encode.toShape.Vertex} (h : (t.ownedShape a).Adjacent x y) :
    t.encode.toShape.Adjacent x y := by
  cases x <;> cases y
  · exact h.elim
  · dsimp only [ownedShape, Adjacent] at h
    change t.encode.toShape.index _ _ ≠ 0
    intro hz
    exact h (by simp only [hz, ite_self])
  · dsimp only [ownedShape, Adjacent] at h
    change t.encode.toShape.index _ _ ≠ 0
    intro hz
    exact h (by simp only [hz, ite_self])
  · exact h.elim

/-- Transport an actual owned route through a positive-edge map of retained
vertices. The cut-free owner condition supplies every needed retained vertex. -/
theorem owned_route_cut_map (t : SquareTree) (σ : BipartiteShape)
    (D : Finset t.encode.toShape.Vertex) (a : Fin t.encode.toShape.squares)
    (ha : (.inl a : t.encode.toShape.Vertex) ∉ D)
    (hclean : a ∉ t.cutOwnerRoots (t.cutSlots D))
    (e : CutPositiveMap t.encode.toShape σ D)
    {x y : t.encode.toShape.Vertex}
    (h : (t.ownedShape a).ReachAvoid (.inl a) x y)
    (hx : x ∉ D) (hy : y ∉ D) :
    σ.ReachAvoid (.inl (e.square ⟨a, ha⟩)) (e.vertex ⟨x, hx⟩) (e.vertex ⟨y, hy⟩) := by
  revert hx hy
  induction h with
  | refl =>
    intro hx hy
    exact .refl
  | @tail z w hprev hstep ih =>
    intro hx hy
    have hz : z ∉ D := (owned_adjacent_retained t D a hclean hstep.2.2).1
    have hroot (z : {v : t.encode.toShape.Vertex // v ∉ D})
        (hne : z.val ≠ .inl a) : e.vertex z ≠ .inl (e.square ⟨a, ha⟩) := by
      intro heq
      have heq' : e.vertex z = e.vertex ⟨.inl a, ha⟩ := heq
      exact hne (congrArg Subtype.val (e.vertex_injective heq'))
    exact (ih hx hz).tail ⟨hroot ⟨z, hz⟩ hstep.1,
      hroot ⟨w, hy⟩ hstep.2.1,
      e.adjacent_map ⟨z, hz⟩ ⟨w, hy⟩ (owned_adjacent_original t a hstep.2.2)⟩

/-- In any actual target cactus, the image of an uncut own pair lies entirely
on one side of the target square. -/
theorem uncut_own_pair_target_side (t u : SquareTree)
    (D : Finset t.encode.toShape.Vertex) (a : Fin t.encode.toShape.squares)
    (ha : (.inl a : t.encode.toShape.Vertex) ∉ D)
    (hclean : a ∉ t.cutOwnerRoots (t.cutSlots D))
    (e : CutPositiveMap t.encode.toShape u.encode.toShape D)
    (s q : t.encode.toShape.RowSlot a)
    (hs : t.rowSlotOwner a s = some a) (hq : t.rowSlotOwner a q = some a)
    (hsc : (.inr s.1 : t.encode.toShape.Vertex) ∉ D)
    (hqc : (.inr q.1 : t.encode.toShape.Vertex) ∉ D) :
    u.encode.toShape.ExteriorVertex (e.square ⟨a, ha⟩) (.inr (e.circle ⟨s.1, hsc⟩)) ↔
      u.encode.toShape.ExteriorVertex (e.square ⟨a, ha⟩) (.inr (e.circle ⟨q.1, hqc⟩)) := by
  have hroute := t.owned_route_cut_map u.encode.toShape D a ha hclean e
    (t.own_slots_reachAvoid_ownedShape a s q hs hq) hsc hqc
  exact ⟨fun h => h.append hroute, fun h => h.append hroute.symm⟩

/-- A supplied full local slot bijection whose retained circle endpoints
agree with the fragment map preserves the unordered actual two-plus-two
partition whenever its square's own-cycle label is untouched by the cut. -/
theorem uncut_rowSlot_partition_preserved (t u : SquareTree)
    (D : Finset t.encode.toShape.Vertex) (a : Fin t.encode.toShape.squares)
    (ha : (.inl a : t.encode.toShape.Vertex) ∉ D)
    (hclean : a ∉ t.cutOwnerRoots (t.cutSlots D))
    (e : CutPositiveMap t.encode.toShape u.encode.toShape D)
    (f : t.encode.toShape.RowSlot a ≃ u.encode.toShape.RowSlot (e.square ⟨a, ha⟩))
    (hcircle : ∀ (s : t.encode.toShape.RowSlot a) (hs : (.inr s.1 : t.encode.toShape.Vertex) ∉ D),
      (f s).1 = e.circle ⟨s.1, hs⟩) :
    ∀ s q,
      (u.encode.toShape.ExteriorVertex (e.square ⟨a, ha⟩) (.inr (f s).1) ↔
        u.encode.toShape.ExteriorVertex (e.square ⟨a, ha⟩) (.inr (f q).1)) ↔
      (t.encode.toShape.ExteriorVertex a (.inr s.1) ↔
        t.encode.toShape.ExteriorVertex a (.inr q.1)) := by
  classical
  have hconstant (s q : t.encode.toShape.RowSlot a)
      (hs : ¬t.encode.toShape.ExteriorVertex a (.inr s.1))
      (hq : ¬t.encode.toShape.ExteriorVertex a (.inr q.1)) :
      u.encode.toShape.ExteriorVertex (e.square ⟨a, ha⟩) (.inr (f s).1) ↔
        u.encode.toShape.ExteriorVertex (e.square ⟨a, ha⟩) (.inr (f q).1) := by
    have hso := (t.rowSlotOwner_eq_self_iff a s).mpr hs
    have hqo := (t.rowSlotOwner_eq_self_iff a q).mpr hq
    have hsc := (own_slot_retained t D a hclean a s hso).2
    have hqc := (own_slot_retained t D a hclean a q hqo).2
    rw [hcircle s hsc, hcircle q hqc]
    exact t.uncut_own_pair_target_side u D a ha hclean e s q hso hqo hsc hqc
  have hp := preserves_pairs_of_one_side_constant f
    (fun s => ¬t.encode.toShape.ExteriorVertex a (.inr s.1))
    (fun z => u.encode.toShape.ExteriorVertex (e.square ⟨a, ha⟩) (.inr z.1))
    (by convert (encode_rowSlot_partition t a).2 using 1; congr!)
    (by convert (encode_rowSlot_partition u (e.square ⟨a, ha⟩)).1 using 1)
    (by convert (encode_rowSlot_partition u (e.square ⟨a, ha⟩)).2 using 1) hconstant
  intro s q
  simpa only [not_iff_not] using hp s q

end EllipsoidFitting.Graph.SquareTree

end
