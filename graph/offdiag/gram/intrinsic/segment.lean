import graph.offdiag.gram.intrinsic.segment_coordinates
import graph.offdiag.gram.intrinsic.dirty_strip_outgoing

/-!
# Segment

This module collects the following parts, each in its own section:

- `segment_four_cycle`: A literal four-cycle traps its actual intrinsic dart component
- `segment_internal_dart`: A genuine long marked segment has an internal original incidence
- `segment_status`: One actual clean/dirty kind for each marked core segment
- `segment_coordinate_pair`: One actual global coordinate pair per dirty marked strip
- `segment_strip`: Actual chronological physical-strip positions
-/

/-! ## `segment_four_cycle` -/

section

/-! # A literal four-cycle traps its actual intrinsic dart component

At an unmarked original core vertex, the two cycle neighbors exhaust the
actual degree-two neighborhood. A marked vertex allows reversal but no
turn in the original dart graph. Therefore a component meeting this
four-cycle has at most four physical incidences. Its two boundary tags
may still lie at the same physical attachment vertex.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance fourCycleQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance fourCycleCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

private noncomputable def fourCycleEdges {k : ℕ} {p : GramWickPattern k}
    (a0 a1 a2 a3 : GramIntrinsicCoreVertex p) : Finset (Sym2 (GramIntrinsicCoreVertex p)) :=
  {s(a0,a1),s(a1,a2),s(a2,a3),s(a3,a0)}

private theorem fourCycleEdges_card_le {k : ℕ} {p : GramWickPattern k}
    (a0 a1 a2 a3 : GramIntrinsicCoreVertex p) :
    (fourCycleEdges a0 a1 a2 a3).card ≤ 4 := by
  have h0 := Finset.card_insert_le s(a0,a1) {s(a1,a2),s(a2,a3),s(a3,a0)}
  have h1 := Finset.card_insert_le s(a1,a2) {s(a2,a3),s(a3,a0)}
  have h2 := Finset.card_insert_le s(a2,a3) {s(a3,a0)}
  simp only [Finset.card_singleton] at h2
  change (insert s(a0,a1) (insert s(a1,a2) (insert s(a2,a3)
    ({s(a3,a0)} : Finset (Sym2 (GramIntrinsicCoreVertex p)))))).card ≤ 4
  omega

/-- This is exhaustion of the actual core neighbors, rather than a
supplied local two-neighbor or path-cover premise. -/
private theorem fourCycle_neighbor_cases {k : ℕ} (p : GramWickPattern k)
    (v a b x : GramIntrinsicCoreVertex p) (hv : v∉gramIntrinsicCoreAttachments p)
    (ha : (gramIntrinsicCoreGraph p).Adj v a)
    (hb : (gramIntrinsicCoreGraph p).Adj v b) (hab : a≠b)
    (hx : (gramIntrinsicCoreGraph p).Adj v x) : x=a ∨ x=b := by
  have haF := (SimpleGraph.mem_neighborFinset (G := gramIntrinsicCoreGraph p) v a).mpr ha
  have hbF := (SimpleGraph.mem_neighborFinset (G := gramIntrinsicCoreGraph p) v b).mpr hb
  have hs : ({a,b} : Finset (GramIntrinsicCoreVertex p))⊆
      (gramIntrinsicCoreGraph p).neighborFinset v := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h|h
    · exact h.symm ▸ haF
    · exact (Finset.mem_singleton.mp h).symm ▸ hbF
  have hc : ({a,b} : Finset (GramIntrinsicCoreVertex p)).card=2 := Finset.card_pair hab
  have hd := gramIntrinsicCore_degree_two_of_not_attachment p v hv
  have heq : ({a,b} : Finset (GramIntrinsicCoreVertex p))=
      (gramIntrinsicCoreGraph p).neighborFinset v :=
    Finset.eq_of_subset_of_card_le hs (by
      change (gramIntrinsicCoreGraph p).degree v ≤ ({a,b} : Finset _).card
      rw [hd,hc])
  have hxF := (SimpleGraph.mem_neighborFinset (G := gramIntrinsicCoreGraph p) v x).mpr hx
  rw [←heq] at hxF
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hxF

private theorem fourCycle_source_cases {k : ℕ} {p : GramWickPattern k}
    (a0 a1 a2 a3 : GramIntrinsicCoreVertex p) (d : GramIntrinsicCoreDart p)
    (hd : d.edge∈fourCycleEdges a0 a1 a2 a3) :
    d.fst=a0 ∨ d.fst=a1 ∨ d.fst=a2 ∨ d.fst=a3 := by
  have hm : d.fst∈d.edge := Sym2.mem_mk_left _ _
  simp only [fourCycleEdges,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with h|h|h|h
  · rw [h] at hm
    rcases Sym2.mem_iff.mp hm with hh|hh
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
  · rw [h] at hm
    rcases Sym2.mem_iff.mp hm with hh|hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr (Or.inl hh))
  · rw [h] at hm
    rcases Sym2.mem_iff.mp hm with hh|hh
    · exact Or.inr (Or.inr (Or.inl hh))
    · exact Or.inr (Or.inr (Or.inr hh))
  · rw [h] at hm
    rcases Sym2.mem_iff.mp hm with hh|hh
    · exact Or.inr (Or.inr (Or.inr hh))
    · exact Or.inl hh

private theorem fourCycle_adj_edge_mem {k : ℕ} (p : GramWickPattern k)
    (a0 a1 a2 a3 : GramIntrinsicCoreVertex p)
    (h01 : (gramIntrinsicCoreGraph p).Adj a0 a1)
    (h12 : (gramIntrinsicCoreGraph p).Adj a1 a2)
    (h23 : (gramIntrinsicCoreGraph p).Adj a2 a3)
    (h30 : (gramIntrinsicCoreGraph p).Adj a3 a0) (h02 : a0≠a2) (h13 : a1≠a3)
    (v x : GramIntrinsicCoreVertex p)
    (hv : v=a0 ∨ v=a1 ∨ v=a2 ∨ v=a3)
    (hn : v∉gramIntrinsicCoreAttachments p) (hx : (gramIntrinsicCoreGraph p).Adj v x) :
    s(v,x)∈fourCycleEdges a0 a1 a2 a3 := by
  rcases hv with hv|hv|hv|hv
  · subst v
    rcases fourCycle_neighbor_cases p a0 a1 a3 x hn h01 h30.symm h13 hx with hx'|hx'
    · rw [hx']
      simp [fourCycleEdges]
    · rw [hx',Sym2.eq_swap (a := a0) (b := a3)]
      simp [fourCycleEdges]
  · subst v
    rcases fourCycle_neighbor_cases p a1 a0 a2 x hn h01.symm h12 h02 hx with hx'|hx'
    · rw [hx',Sym2.eq_swap (a := a1) (b := a0)]
      simp [fourCycleEdges]
    · rw [hx']
      simp [fourCycleEdges]
  · subst v
    rcases fourCycle_neighbor_cases p a2 a1 a3 x hn h12.symm h23 h13 hx with hx'|hx'
    · rw [hx',Sym2.eq_swap (a := a2) (b := a1)]
      simp [fourCycleEdges]
    · rw [hx']
      simp [fourCycleEdges]
  · subst v
    rcases fourCycle_neighbor_cases p a3 a2 a0 x hn h23.symm h30 h02.symm hx with hx'|hx'
    · rw [hx',Sym2.eq_swap (a := a3) (b := a2)]
      simp [fourCycleEdges]
    · rw [hx']
      simp [fourCycleEdges]

/-- One literal original dart step cannot leave the four physical edges:
reversal keeps its edge, and every allowed turn is at a real degree-two
unmarked vertex. No global connectivity or parity argument is used. -/
private theorem fourCycle_step_closed {k : ℕ} (p : GramWickPattern k)
    (a0 a1 a2 a3 : GramIntrinsicCoreVertex p)
    (h01 : (gramIntrinsicCoreGraph p).Adj a0 a1)
    (h12 : (gramIntrinsicCoreGraph p).Adj a1 a2)
    (h23 : (gramIntrinsicCoreGraph p).Adj a2 a3)
    (h30 : (gramIntrinsicCoreGraph p).Adj a3 a0) (h02 : a0≠a2) (h13 : a1≠a3)
    (d e : GramIntrinsicCoreDart p) (hde : (gramIntrinsicCoreDartGraph p).Adj d e)
    (hd : d.edge∈fourCycleEdges a0 a1 a2 a3) :
    e.edge∈fourCycleEdges a0 a1 a2 a3 := by
  rcases hde.2 with he|⟨hfst,hn⟩
  · rw [he,SimpleGraph.Dart.edge_symm]
    exact hd
  · have hs := fourCycle_source_cases a0 a1 a2 a3 d hd
    have heN : e.fst∉gramIntrinsicCoreAttachments p := hfst ▸ hn
    have heS : e.fst=a0 ∨ e.fst=a1 ∨ e.fst=a2 ∨ e.fst=a3 := hfst ▸ hs
    exact fourCycle_adj_edge_mem p a0 a1 a2 a3 h01 h12 h23 h30 h02 h13
      e.fst e.snd heS heN e.adj

private theorem fourCycle_walk_closed {k : ℕ} (p : GramWickPattern k)
    (a0 a1 a2 a3 : GramIntrinsicCoreVertex p)
    (h01 : (gramIntrinsicCoreGraph p).Adj a0 a1)
    (h12 : (gramIntrinsicCoreGraph p).Adj a1 a2)
    (h23 : (gramIntrinsicCoreGraph p).Adj a2 a3)
    (h30 : (gramIntrinsicCoreGraph p).Adj a3 a0) (h02 : a0≠a2) (h13 : a1≠a3)
    {d e : GramIntrinsicCoreDart p} (w : (gramIntrinsicCoreDartGraph p).Walk d e) :
    d.edge∈fourCycleEdges a0 a1 a2 a3 → e.edge∈fourCycleEdges a0 a1 a2 a3 := by
  induction w with
  | nil => exact id
  | cons h w ih =>
      exact fun hd => ih (fourCycle_step_closed p a0 a1 a2 a3 h01 h12 h23 h30 h02 h13 _ _ h hd)

/-- An actual core segment meeting the middle edge of a literal
four-cycle has at most four original PHYSICAL incidences. The component
relation is the actual original dart graph, including same-attachment
returns and reversal at every attachment. -/
theorem gramIntrinsicCoreSegment_four_cycle_card_le {k : ℕ} (p : GramWickPattern k)
    (a0 a1 a2 a3 : GramIntrinsicCoreVertex p)
    (h01 : (gramIntrinsicCoreGraph p).Adj a0 a1)
    (h12 : (gramIntrinsicCoreGraph p).Adj a1 a2)
    (h23 : (gramIntrinsicCoreGraph p).Adj a2 a3)
    (h30 : (gramIntrinsicCoreGraph p).Adj a3 a0) (h02 : a0≠a2) (h13 : a1≠a3) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge p
      (Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid
        (⟨(a1,a2),h12⟩ : GramIntrinsicCoreDart p))) ≤ 4 := by
  let d0 : GramIntrinsicCoreDart p := ⟨(a1,a2),h12⟩
  let C : GramIntrinsicCoreSegmentClass p := Quotient.mk _ d0
  let F := fourCycleEdges a0 a1 a2 a3
  let f : GramIntrinsicSegmentPhysicalEdge p C → {e : Sym2 (GramIntrinsicCoreVertex p) // e∈F} :=
    fun e => ⟨e.val.val,by
      let d := gramIntrinsicCorePhysicalEdgeDart p e.val
      have hc : Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid d=
          Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid d0 := e.property
      obtain ⟨w⟩ := (Quotient.exact hc).symm
      have hd0 : d0.edge∈fourCycleEdges a0 a1 a2 a3 := by simp [d0,fourCycleEdges]
      have hd := fourCycle_walk_closed p a0 a1 a2 a3 h01 h12 h23 h30 h02 h13 w hd0
      have he := congrArg Subtype.val (gramIntrinsicCorePhysicalEdgeDart_edge p e.val)
      change d.edge=e.val.val at he
      exact he ▸ hd⟩
  have hf : Function.Injective f := by
    intro e e' h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun a : {e : Sym2 (GramIntrinsicCoreVertex p) // e∈F} => a.val) h
  have hc := Nat.card_le_card_of_injective f hf
  have hF : Nat.card {e : Sym2 (GramIntrinsicCoreVertex p) // e∈F}=F.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  change Nat.card (GramIntrinsicSegmentPhysicalEdge p C) ≤ 4
  exact (hc.trans_eq hF).trans (fourCycleEdges_card_le a0 a1 a2 a3)

/-- A genuine segment longer than four physical incidences cannot fold
a three-edge chain back along a fourth edge. This is the local safe-pivot
obstruction only; it asserts no inverse-clean or kernel preservation. -/
theorem gramIntrinsicCoreSegment_long_chain_no_fold {k : ℕ} (p : GramWickPattern k)
    (a0 a1 a2 a3 : GramIntrinsicCoreVertex p)
    (h01 : (gramIntrinsicCoreGraph p).Adj a0 a1)
    (h12 : (gramIntrinsicCoreGraph p).Adj a1 a2)
    (h23 : (gramIntrinsicCoreGraph p).Adj a2 a3) (h02 : a0≠a2) (h13 : a1≠a3)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p
      (Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid
        (⟨(a1,a2),h12⟩ : GramIntrinsicCoreDart p)))) :
    ¬(gramIntrinsicCoreGraph p).Adj a3 a0 := by
  intro h30
  have h := gramIntrinsicCoreSegment_four_cycle_card_le p a0 a1 a2 a3
    h01 h12 h23 h30 h02 h13
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `segment_internal_dart` -/

section

/-! # A genuine long marked segment has an internal original incidence

If every physical edge touched an attachment, orient each edge at that
attachment. The actual physical edge is recovered from this boundary
dart, injecting the edge fiber into its exact two-element boundary fiber.
Thus more than two edges force an original dart with BOTH ends unmarked.
No path-position, parity or supplied component-cover premise is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance internalDartQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance internalDartCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- This is an actual original incidence in the true segment component.
Aempty pure cycles are a separate case; the nonempty mark hypothesis is
used only for the checked exact two-boundary-fiber theorem. -/
theorem gramIntrinsicSegment_exists_internal_dart {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (hA : (gramIntrinsicCoreAttachments p).Nonempty)
    (C : GramIntrinsicCoreSegmentClass p)
    (hlong : 2< Nat.card (GramIntrinsicSegmentPhysicalEdge p C)) :
    ∃d : GramIntrinsicCoreDart p,
      Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid d=C ∧
        d.fst∉gramIntrinsicCoreAttachments p ∧ d.snd∉gramIntrinsicCoreAttachments p := by
  by_contra hnone
  have hother (e : GramIntrinsicSegmentPhysicalEdge p C)
      (hn : (gramIntrinsicCorePhysicalEdgeDart p e.val).fst∉gramIntrinsicCoreAttachments p) :
      (gramIntrinsicCorePhysicalEdgeDart p e.val).snd∈gramIntrinsicCoreAttachments p := by
    by_contra ht
    exact hnone ⟨gramIntrinsicCorePhysicalEdgeDart p e.val,e.property,hn,ht⟩
  let f : GramIntrinsicSegmentPhysicalEdge p C →
      {b : GramIntrinsicCoreBoundaryDart p // gramIntrinsicCoreBoundarySegmentProjection p b=C} :=
    fun e => if h : (gramIntrinsicCorePhysicalEdgeDart p e.val).fst∈gramIntrinsicCoreAttachments p then
      ⟨⟨gramIntrinsicCorePhysicalEdgeDart p e.val,h⟩,e.property⟩ else
      ⟨⟨(gramIntrinsicCorePhysicalEdgeDart p e.val).symm,hother e h⟩,
        (gramIntrinsicCoreDart_class_symm p (gramIntrinsicCorePhysicalEdgeDart p e.val)).trans e.property⟩
  have hrec (e : GramIntrinsicSegmentPhysicalEdge p C) :
      gramIntrinsicCoreDartPhysicalEdge p (f e).val.val=e.val := by
    dsimp only [f]
    split_ifs
    · exact gramIntrinsicCorePhysicalEdgeDart_edge p e.val
    · exact (gramIntrinsicCoreDartPhysicalEdge_symm p _).trans
        (gramIntrinsicCorePhysicalEdgeDart_edge p e.val)
  have hinj : Function.Injective f := by
    intro e e' h
    have hh := congrArg
      (fun b : {b : GramIntrinsicCoreBoundaryDart p // gramIntrinsicCoreBoundarySegmentProjection p b=C} =>
        gramIntrinsicCoreDartPhysicalEdge p b.val.val) h
    exact Subtype.ext ((hrec e).symm.trans (hh.trans (hrec e')))
  have hc := Nat.card_le_card_of_injective f hinj
  rw [gramIntrinsicCoreSegmentBoundaryFiber_card p hk hA C] at hc
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `segment_status` -/

section

/-! # One actual clean/dirty kind for each marked core segment

The literal dirty-block status is invariant under original reversal and
under every allowed turn at an unmarked core vertex. Sample turns use the
actual Wick-mate neighbor-exhaustion theorem. Thus no arbitrary clean/dirty
word needs to be supplied along a marked segment. This is a structural
invariant, not a full original Wick-scheme reconstruction or count.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance segmentStatusQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance segmentStatusCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

def GramIntrinsicCoreDartIsDirty {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) : Prop :=
  GramIntrinsicCoreVertexIsDirty p d.fst ∨ GramIntrinsicCoreVertexIsDirty p d.snd

@[simp] theorem gramIntrinsicCoreDartIsDirty_symm {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) :
    GramIntrinsicCoreDartIsDirty p d.symm ↔ GramIntrinsicCoreDartIsDirty p d := by
  change (GramIntrinsicCoreVertexIsDirty p d.snd ∨ GramIntrinsicCoreVertexIsDirty p d.fst) ↔ _
  exact or_comm

private theorem segmentDirty_of_turn {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (d e : GramIntrinsicCoreDart p)
    (hf : d.fst=e.fst) (hn : d.fst∉gramIntrinsicCoreAttachments p)
    (hd : GramIntrinsicCoreDartIsDirty p d) : GramIntrinsicCoreDartIsDirty p e := by
  rcases hd with hs|ht
  · exact Or.inl (hf ▸ hs)
  · obtain ⟨S,hS⟩ := gramIntrinsicCore_adj_dirty_implies_sample p d.fst d.snd d.adj ht
    obtain ⟨a,ha⟩ := ht
    have heq : d.snd=gramIntrinsicCoreDirtyBlockVertex p a := Subtype.ext ha
    have hda : (gramIntrinsicCoreGraph p).Adj d.fst (gramIntrinsicCoreDirtyBlockVertex p a) :=
      heq ▸ d.adj
    have hea : (gramIntrinsicCoreGraph p).Adj d.fst e.snd := by
      rw [hf]
      exact e.adj
    exact Or.inr (gramIntrinsicCoreSample_neighbors_dirty_of_one p W d.fst S hS hn a hda e.snd hea)

/-- The actual generator permits reversal or a turn only away from A;
its clean/dirty preservation is DERIVED, not an input to the component. -/
theorem gramIntrinsicCoreDartIsDirty_step_iff {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (d e : GramIntrinsicCoreDart p)
    (h : GramIntrinsicCoreDartStep p d e) :
    GramIntrinsicCoreDartIsDirty p d ↔ GramIntrinsicCoreDartIsDirty p e := by
  rcases h with h|⟨hf,hn⟩
  · subst e
    exact (gramIntrinsicCoreDartIsDirty_symm p d).symm
  · exact ⟨segmentDirty_of_turn p W d e hf hn,
      segmentDirty_of_turn p W e d hf.symm (hf ▸ hn)⟩

theorem gramIntrinsicCoreDartIsDirty_reachable_iff {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (d e : GramIntrinsicCoreDart p)
    (h : (gramIntrinsicCoreDartGraph p).Reachable d e) :
    GramIntrinsicCoreDartIsDirty p d ↔ GramIntrinsicCoreDartIsDirty p e := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Iff.rfl
  | cons h w ih => exact (gramIntrinsicCoreDartIsDirty_step_iff p W _ _ h.2).trans ih

/-- The kind descends to the ACTUAL component quotient. It is not a
freely assigned status array whose realizability is assumed. -/
noncomputable def gramIntrinsicSegmentIsDirty {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) : GramIntrinsicCoreSegmentClass p→ Prop :=
  Quotient.lift (GramIntrinsicCoreDartIsDirty p)
    (fun d e h => propext (gramIntrinsicCoreDartIsDirty_reachable_iff p W d e h))

@[simp] theorem gramIntrinsicSegmentIsDirty_at_dart {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (d : GramIntrinsicCoreDart p) :
    gramIntrinsicSegmentIsDirty p W (Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid d) ↔
      GramIntrinsicCoreDartIsDirty p d := Iff.rfl

noncomputable def gramIntrinsicCorePhysicalEdgeIsDirty {k : ℕ} (p : GramWickPattern k)
    (e : GramIntrinsicCorePhysicalEdge p) : Prop :=
  GramIntrinsicCoreDartIsDirty p (gramIntrinsicCorePhysicalEdgeDart p e)

/-- Orientation choice introduces no independent status: the physical
edge has the same kind as either literal original dart. -/
theorem gramIntrinsicCorePhysicalEdgeIsDirty_at_dart {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (d : GramIntrinsicCoreDart p) :
    gramIntrinsicCorePhysicalEdgeIsDirty p (gramIntrinsicCoreDartPhysicalEdge p d) ↔
      GramIntrinsicCoreDartIsDirty p d := by
  exact gramIntrinsicCoreDartIsDirty_reachable_iff p W _ _
    (Quotient.exact (gramIntrinsicCorePhysicalEdgeSegment_at_dart p d))

/-- All physical incidences in the genuine marked segment have exactly
one computed kind, including original returns to the same attachment. -/
theorem gramIntrinsicSegmentPhysicalEdge_kind {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C : GramIntrinsicCoreSegmentClass p)
    (e : GramIntrinsicSegmentPhysicalEdge p C) :
    gramIntrinsicCorePhysicalEdgeIsDirty p e.val ↔ gramIntrinsicSegmentIsDirty p W C := by
  change gramIntrinsicSegmentIsDirty p W (gramIntrinsicCorePhysicalEdgeSegment p e.val) ↔ _
  rw [e.property]

noncomputable def gramIntrinsicSegmentKind {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C : GramIntrinsicCoreSegmentClass p) : Bool :=
  decide (gramIntrinsicSegmentIsDirty p W C)

/-- A single actual Bool per segment replaces an arbitrary word of
independently chosen clean/dirty incidence statuses. -/
theorem gramIntrinsicSegmentPhysicalEdge_decide_kind {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C : GramIntrinsicCoreSegmentClass p)
    (e : GramIntrinsicSegmentPhysicalEdge p C) :
    decide (gramIntrinsicCorePhysicalEdgeIsDirty p e.val)=gramIntrinsicSegmentKind p W C := by
  have h := propext (gramIntrinsicSegmentPhysicalEdge_kind p W C e)
  simp only [gramIntrinsicSegmentKind,h]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `segment_coordinate_pair` -/

section

/-! # One actual global coordinate pair per dirty marked strip

The label is empty at sample/clean vertices and is the literal unordered
global pair at a dirty singleton block. Original reversal and every allowed
unmarked turn preserve the union of endpoint labels. Hence it descends to
the ACTUAL component quotient. Dirty strips have one pair/card2 contained
in the actual dirty coordinate domain; clean strips have the empty label.
No generalized base regularity or signed scheme-fiber count is asserted.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance segmentPairQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance segmentPairCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

noncomputable def gramIntrinsicCoreVertexDirtyPair {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p) : Finset (Quotient p.coordinate) :=
  match v.val with
  | .inr (.inr e) => gramIntrinsicDirtyEdgePair p e
  | _ => ∅

theorem gramIntrinsicCoreVertexDirtyPair_of_sample {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample) (hv : v.val=Sum.inl S) :
    gramIntrinsicCoreVertexDirtyPair p v=∅ := by
  simp only [gramIntrinsicCoreVertexDirtyPair,hv]

theorem gramIntrinsicCoreVertexDirtyPair_of_dirty {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p) (e : gramIntrinsicDirtyOriginalEdges p)
    (hv : v.val=Sum.inr (Sum.inr e)) :
    gramIntrinsicCoreVertexDirtyPair p v=gramIntrinsicDirtyEdgePair p e := by
  simp only [gramIntrinsicCoreVertexDirtyPair,hv]

theorem gramIntrinsicCoreVertexDirtyPair_empty_of_not_dirty {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p) (hv : ¬GramIntrinsicCoreVertexIsDirty p v) :
    gramIntrinsicCoreVertexDirtyPair p v=∅ := by
  rcases h : v.val with S|b
  · simp only [gramIntrinsicCoreVertexDirtyPair,h]
  · rcases b with B|e
    · simp only [gramIntrinsicCoreVertexDirtyPair,h]
    · exact False.elim (hv ⟨e,h⟩)

theorem gramIntrinsicCoreVertexDirtyPair_card_of_dirty {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p) (hv : GramIntrinsicCoreVertexIsDirty p v) :
    (gramIntrinsicCoreVertexDirtyPair p v).card=2 := by
  obtain ⟨e,he⟩ := hv
  rw [gramIntrinsicCoreVertexDirtyPair_of_dirty p v e he]
  exact gramIntrinsicDirtyEdgePair_card p e

theorem gramIntrinsicCoreVertexDirtyPair_empty_iff {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p) :
    gramIntrinsicCoreVertexDirtyPair p v=∅ ↔ ¬GramIntrinsicCoreVertexIsDirty p v := by
  constructor
  · intro h hd
    have hc := gramIntrinsicCoreVertexDirtyPair_card_of_dirty p v hd
    rw [h,Finset.card_empty] at hc
    omega
  · exact gramIntrinsicCoreVertexDirtyPair_empty_of_not_dirty p v

theorem gramIntrinsicCoreVertexDirtyPair_subset_dirty {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p) :
    gramIntrinsicCoreVertexDirtyPair p v⊆gramIntrinsicDirtyCoordinateClasses p := by
  rcases h : v.val with S|b
  · simpa only [gramIntrinsicCoreVertexDirtyPair,h] using
      (Finset.empty_subset (gramIntrinsicDirtyCoordinateClasses p))
  · rcases b with B|e
    · simpa only [gramIntrinsicCoreVertexDirtyPair,h] using
        (Finset.empty_subset (gramIntrinsicDirtyCoordinateClasses p))
    · simpa only [gramIntrinsicCoreVertexDirtyPair,h] using gramIntrinsicDirtyEdgePair_subset_dirty p e

noncomputable def gramIntrinsicCoreDartDirtyPair {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) : Finset (Quotient p.coordinate) :=
  gramIntrinsicCoreVertexDirtyPair p d.fst∪gramIntrinsicCoreVertexDirtyPair p d.snd

@[simp] theorem gramIntrinsicCoreDartDirtyPair_symm {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) :
    gramIntrinsicCoreDartDirtyPair p d.symm=gramIntrinsicCoreDartDirtyPair p d := by
  change gramIntrinsicCoreVertexDirtyPair p d.snd∪gramIntrinsicCoreVertexDirtyPair p d.fst=
    gramIntrinsicCoreVertexDirtyPair p d.fst∪gramIntrinsicCoreVertexDirtyPair p d.snd
  exact Finset.union_comm _ _

theorem gramIntrinsicCoreDartDirtyPair_empty_iff {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) :
    gramIntrinsicCoreDartDirtyPair p d=∅ ↔ ¬GramIntrinsicCoreDartIsDirty p d := by
  simp only [gramIntrinsicCoreDartDirtyPair,Finset.union_eq_empty,
    gramIntrinsicCoreVertexDirtyPair_empty_iff,GramIntrinsicCoreDartIsDirty,not_or]

theorem gramIntrinsicCoreDartDirtyPair_of_dirty_source {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) (hd : GramIntrinsicCoreVertexIsDirty p d.fst) :
    gramIntrinsicCoreDartDirtyPair p d=gramIntrinsicCoreVertexDirtyPair p d.fst := by
  obtain ⟨S,hS⟩ := gramIntrinsicCore_adj_dirty_implies_sample p d.snd d.fst d.adj.symm hd
  simp only [gramIntrinsicCoreDartDirtyPair,gramIntrinsicCoreVertexDirtyPair_of_sample p d.snd S hS,
    Finset.union_empty]

theorem gramIntrinsicCoreDartDirtyPair_of_dirty_target {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) (hd : GramIntrinsicCoreVertexIsDirty p d.snd) :
    gramIntrinsicCoreDartDirtyPair p d=gramIntrinsicCoreVertexDirtyPair p d.snd := by
  obtain ⟨S,hS⟩ := gramIntrinsicCore_adj_dirty_implies_sample p d.fst d.snd d.adj hd
  simp only [gramIntrinsicCoreDartDirtyPair,gramIntrinsicCoreVertexDirtyPair_of_sample p d.fst S hS,
    Finset.empty_union]

theorem gramIntrinsicCoreDartDirtyPair_card_of_dirty {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) (hd : GramIntrinsicCoreDartIsDirty p d) :
    (gramIntrinsicCoreDartDirtyPair p d).card=2 := by
  rcases hd with hs|ht
  · rw [gramIntrinsicCoreDartDirtyPair_of_dirty_source p d hs]
    exact gramIntrinsicCoreVertexDirtyPair_card_of_dirty p d.fst hs
  · rw [gramIntrinsicCoreDartDirtyPair_of_dirty_target p d ht]
    exact gramIntrinsicCoreVertexDirtyPair_card_of_dirty p d.snd ht

/-- Both actual dirty incidences at a sample carry one GLOBAL pair; turns
at a dirty block preserve its own literal pair. -/
theorem gramIntrinsicCoreDartDirtyPair_turn_eq {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (d e : GramIntrinsicCoreDart p)
    (hf : d.fst=e.fst) (hn : d.fst∉gramIntrinsicCoreAttachments p) :
    gramIntrinsicCoreDartDirtyPair p d=gramIntrinsicCoreDartDirtyPair p e := by
  have hkind := gramIntrinsicCoreDartIsDirty_step_iff p W d e (Or.inr ⟨hf,hn⟩)
  by_cases hd : GramIntrinsicCoreDartIsDirty p d
  · have he := hkind.mp hd
    by_cases hs : GramIntrinsicCoreVertexIsDirty p d.fst
    · calc
        _=gramIntrinsicCoreVertexDirtyPair p d.fst := gramIntrinsicCoreDartDirtyPair_of_dirty_source p d hs
        _=gramIntrinsicCoreVertexDirtyPair p e.fst := congrArg (gramIntrinsicCoreVertexDirtyPair p) hf
        _=_ := (gramIntrinsicCoreDartDirtyPair_of_dirty_source p e (hf ▸ hs)).symm
    · have hsd := hd.resolve_left hs
      have hse := he.resolve_left (fun h => hs (hf.symm ▸ h))
      obtain ⟨S,hS⟩ := gramIntrinsicCore_adj_dirty_implies_sample p d.fst d.snd d.adj hsd
      obtain ⟨a,ha⟩ := hsd
      obtain ⟨b,hb⟩ := hse
      have hda : S∈gramIntrinsicDamagedBlockSamples p (Sum.inr a) := by
        have h := d.adj
        change (gramIntrinsicDamagedGraph p).Adj d.fst.val d.snd.val at h
        rw [hS,ha] at h
        exact h
      have hea : S∈gramIntrinsicDamagedBlockSamples p (Sum.inr b) := by
        have h := e.adj
        have hSe : e.fst.val=Sum.inl S := (congrArg Subtype.val hf.symm).trans hS
        change (gramIntrinsicDamagedGraph p).Adj e.fst.val e.snd.val at h
        rw [hSe,hb] at h
        exact h
      calc
        _=gramIntrinsicCoreVertexDirtyPair p d.snd := gramIntrinsicCoreDartDirtyPair_of_dirty_target p d ⟨a,ha⟩
        _=gramIntrinsicDirtyEdgePair p a := gramIntrinsicCoreVertexDirtyPair_of_dirty p d.snd a ha
        _=gramIntrinsicDirtyEdgePair p b := gramIntrinsicCoreSample_dirty_neighbor_pair_eq p W d.fst S hS hn a b hda hea
        _=gramIntrinsicCoreVertexDirtyPair p e.snd := (gramIntrinsicCoreVertexDirtyPair_of_dirty p e.snd b hb).symm
        _=_ := (gramIntrinsicCoreDartDirtyPair_of_dirty_target p e ⟨b,hb⟩).symm
  · have he : ¬GramIntrinsicCoreDartIsDirty p e := fun h => hd (hkind.mpr h)
    rw [(gramIntrinsicCoreDartDirtyPair_empty_iff p d).mpr hd,
      (gramIntrinsicCoreDartDirtyPair_empty_iff p e).mpr he]

theorem gramIntrinsicCoreDartDirtyPair_step_eq {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (d e : GramIntrinsicCoreDart p)
    (h : GramIntrinsicCoreDartStep p d e) :
    gramIntrinsicCoreDartDirtyPair p d=gramIntrinsicCoreDartDirtyPair p e := by
  rcases h with h|⟨hf,hn⟩
  · subst e
    exact (gramIntrinsicCoreDartDirtyPair_symm p d).symm
  · exact gramIntrinsicCoreDartDirtyPair_turn_eq p W d e hf hn

theorem gramIntrinsicCoreDartDirtyPair_reachable_eq {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (d e : GramIntrinsicCoreDart p)
    (h : (gramIntrinsicCoreDartGraph p).Reachable d e) :
    gramIntrinsicCoreDartDirtyPair p d=gramIntrinsicCoreDartDirtyPair p e := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons h w ih => exact (gramIntrinsicCoreDartDirtyPair_step_eq p W _ _ h.2).trans ih

noncomputable def gramIntrinsicSegmentDirtyPair {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) : GramIntrinsicCoreSegmentClass p→ Finset (Quotient p.coordinate) :=
  Quotient.lift (gramIntrinsicCoreDartDirtyPair p)
    (fun d e h => gramIntrinsicCoreDartDirtyPair_reachable_eq p W d e h)

theorem gramIntrinsicSegmentDirtyPair_empty_iff {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C : GramIntrinsicCoreSegmentClass p) :
    gramIntrinsicSegmentDirtyPair p W C=∅ ↔ ¬gramIntrinsicSegmentIsDirty p W C := by
  induction C using Quotient.inductionOn with
  | h d => exact gramIntrinsicCoreDartDirtyPair_empty_iff p d

theorem gramIntrinsicSegmentDirtyPair_card_of_dirty {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C : GramIntrinsicCoreSegmentClass p)
    (hC : gramIntrinsicSegmentIsDirty p W C) :
    (gramIntrinsicSegmentDirtyPair p W C).card=2 := by
  induction C using Quotient.inductionOn with
  | h d => exact gramIntrinsicCoreDartDirtyPair_card_of_dirty p d hC

theorem gramIntrinsicSegmentDirtyPair_subset_dirty {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C : GramIntrinsicCoreSegmentClass p) :
    gramIntrinsicSegmentDirtyPair p W C⊆gramIntrinsicDirtyCoordinateClasses p := by
  induction C using Quotient.inductionOn with
  | h d =>
    exact Finset.union_subset (gramIntrinsicCoreVertexDirtyPair_subset_dirty p d.fst)
      (gramIntrinsicCoreVertexDirtyPair_subset_dirty p d.snd)

/-- Every original physical incidence of this segment uses the SAME
computed dirty-pair label, rather than a fresh global pair per interior. -/
theorem gramIntrinsicSegmentPhysicalEdge_dirtyPair {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C : GramIntrinsicCoreSegmentClass p)
    (e : GramIntrinsicSegmentPhysicalEdge p C) :
    gramIntrinsicCoreDartDirtyPair p (gramIntrinsicCorePhysicalEdgeDart p e.val)=
      gramIntrinsicSegmentDirtyPair p W C := by
  change gramIntrinsicSegmentDirtyPair p W (gramIntrinsicCorePhysicalEdgeSegment p e.val)=_
  rw [e.property]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `segment_strip` -/

section

/-! # Actual chronological physical-strip positions

The order is proved from literal dart adjacency, no backtracking of the
actual simple path, and the two outgoing darts at a nonattachment vertex.
It is not inferred merely from the even component cardinal. Consecutive
even/odd positions are the two original orientations of one incidence.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance segmentStripQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance segmentStripCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

private theorem segmentInteriorDart_unique_other {k : ℕ} (p : GramWickPattern k)
    (a b c : GramIntrinsicCoreDart p)
    (ha : a.fst∉gramIntrinsicCoreAttachments p) (hb : b.fst=a.fst) (hc : c.fst=a.fst)
    (hab : a≠b) (hbc : b≠c) : c=a := by
  let F : Finset (GramIntrinsicCoreDart p) := Finset.univ.filter (fun d => d.fst=a.fst)
  have hF : F.card=2 := by
    rw [show F=Finset.univ.filter (fun d : GramIntrinsicCoreDart p => d.fst=a.fst) from rfl,
      SimpleGraph.dart_fst_fiber_card_eq_degree]
    exact gramIntrinsicCore_degree_two_of_not_attachment p a.fst ha
  have haF : a∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hbF : b∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  have hcF : c∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
  have hsub : ({a,b} : Finset (GramIntrinsicCoreDart p))⊆F := by
    intro d hd
    rcases Finset.mem_insert.mp hd with h|h
    · exact h.symm ▸ haF
    · exact (Finset.mem_singleton.mp h).symm ▸ hbF
  have hEq : ({a,b} : Finset (GramIntrinsicCoreDart p))=F :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab,hF])
  rw [←hEq] at hcF
  rcases Finset.mem_insert.mp hcF with h|h
  · exact h
  · exact False.elim (hbc (Finset.mem_singleton.mp h).symm)

/-- Reversal occurs at every EVEN step of the actual whole dart path.
The proof uses the literal original reversal/turn generator and degree2. -/
theorem gramIntrinsicWholeSegmentPath_reversal_positions {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) (j : ℕ) :
    2*j+1≤(gramIntrinsicWholeSegmentPath p b).length →
      (gramIntrinsicWholeSegmentPath p b).getVert (2*j+1)=
        ((gramIntrinsicWholeSegmentPath p b).getVert (2*j)).symm := by
  let w := gramIntrinsicWholeSegmentPath p b
  have hw := (gramIntrinsicWholeSegmentPath_properties p b).1
  induction j with
  | zero =>
    intro hj
    change w.getVert 1=(w.getVert 0).symm
    have hadj := w.adj_getVert_succ (show 0 < w.length from
      (gramIntrinsicWholeSegmentPath_properties p b).2.1)
    have hn : w.getVert 1∈(gramIntrinsicCoreDartGraph p).neighborFinset b.val := by
      simpa only [SimpleGraph.mem_neighborFinset,SimpleGraph.Walk.getVert_zero] using hadj
    rw [gramIntrinsicCoreDartGraph_boundary_neighbors p b.val b.property] at hn
    simpa only [SimpleGraph.Walk.getVert_zero] using Finset.mem_singleton.mp hn
  | succ j ih =>
    intro hj
    have hjw : 2*(j+1)+1≤ w.length := hj
    have hp : w.getVert (2*j+1)=(w.getVert (2*j)).symm := ih (by omega)
    have hadj1 := w.adj_getVert_succ (show 2*j+1 < w.length from by omega)
    have hadj2 := w.adj_getVert_succ (show 2*j+2 < w.length from by omega)
    have ht : (w.getVert (2*j+1)).fst=(w.getVert (2*j+2)).fst ∧
        (w.getVert (2*j+1)).fst∉gramIntrinsicCoreAttachments p := by
      rcases hadj1.2 with h|h
      · rw [hp,SimpleGraph.Dart.symm_symm] at h
        have he := hw.getVert_injOn
          (show 2*j+2≤ w.length from by omega) (show 2*j≤ w.length from by omega) h
        omega
      · exact h
    rcases hadj2.2 with h|h
    · simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using h
    · have he := segmentInteriorDart_unique_other p
        (w.getVert (2*j+1)) (w.getVert (2*j+2)) (w.getVert (2*j+3))
        ht.2 ht.1.symm (ht.1.trans h.1).symm hadj1.1 hadj2.1
      have hi := hw.getVert_injOn
        (show 2*j+3≤ w.length from by omega) (show 2*j+1≤ w.length from by omega) he
      omega

noncomputable abbrev gramIntrinsicWholeSegmentEdgeCount {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) :=
  Nat.card (GramIntrinsicSegmentPhysicalEdge p (gramIntrinsicCoreBoundarySegmentProjection p b))

/-- Position j is the actual original physical incidence at dart2j. -/
noncomputable def gramIntrinsicWholeSegmentPhysicalEdgeAt {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) (j : Fin (gramIntrinsicWholeSegmentEdgeCount p b)) :
    GramIntrinsicSegmentPhysicalEdge p (gramIntrinsicCoreBoundarySegmentProjection p b) :=
  gramIntrinsicSegmentDartPhysicalEdge p _ (gramIntrinsicWholeSegmentDartAt p b
    ⟨2*j.val,by
      have h := gramIntrinsicWholeSegmentPath_length_add_one p b
      have hj := j.isLt
      change j.val < Nat.card (GramIntrinsicSegmentPhysicalEdge p
        (gramIntrinsicCoreBoundarySegmentProjection p b)) at hj
      omega⟩)

theorem gramIntrinsicWholeSegmentPhysicalEdgeAt_injective {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) :
    Function.Injective (gramIntrinsicWholeSegmentPhysicalEdgeAt p b) := by
  intro i j hij
  let w := gramIntrinsicWholeSegmentPath p b
  have hw := (gramIntrinsicWholeSegmentPath_properties p b).1
  have hlen : w.length+1=2*gramIntrinsicWholeSegmentEdgeCount p b :=
    gramIntrinsicWholeSegmentPath_length_add_one p b
  have hi := i.isLt
  have hj := j.isLt
  have he := congrArg (fun e : GramIntrinsicSegmentPhysicalEdge p
      (gramIntrinsicCoreBoundarySegmentProjection p b) => e.val.val) hij
  change (w.getVert (2*i.val)).edge=(w.getVert (2*j.val)).edge at he
  apply Fin.ext
  rcases (SimpleGraph.dart_edge_eq_iff _ _).mp he with h|h
  · have hh := hw.getVert_injOn (show 2*i.val≤ w.length from by omega)
      (show 2*j.val≤ w.length from by omega) h
    omega
  · have hp : w.getVert (2*j.val+1)=(w.getVert (2*j.val)).symm :=
      gramIntrinsicWholeSegmentPath_reversal_positions p b j.val
        (show 2*j.val+1≤ w.length from by omega)
    have hh := hw.getVert_injOn (show 2*i.val≤ w.length from by omega)
      (show 2*j.val+1≤ w.length from by omega) (h.trans hp.symm)
    omega

/-- Literal chronological positions biject with original physical core
incidences. Surjectivity follows from the exact original edge ledger only
AFTER injection is proved using the real reversal order above. -/
noncomputable def gramIntrinsicWholeSegmentPhysicalEdgeEquiv {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) :
    Fin (gramIntrinsicWholeSegmentEdgeCount p b) ≃
      GramIntrinsicSegmentPhysicalEdge p (gramIntrinsicCoreBoundarySegmentProjection p b) :=
  Equiv.ofBijective (gramIntrinsicWholeSegmentPhysicalEdgeAt p b)
    ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨gramIntrinsicWholeSegmentPhysicalEdgeAt_injective p b,by simp only [Nat.card_fin]⟩)

/-- The first physical incidence retains the exact actual starting dart. -/
theorem gramIntrinsicWholeSegmentPhysicalEdgeAt_first {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) :
    (gramIntrinsicWholeSegmentPhysicalEdgeAt p b
      ⟨0,gramIntrinsicWholeSegmentPhysicalEdge_card_pos p b⟩).val=
        gramIntrinsicCoreDartPhysicalEdge p b.val := by
  change gramIntrinsicCoreDartPhysicalEdge p
    ((gramIntrinsicWholeSegmentPath p b).getVert 0)=gramIntrinsicCoreDartPhysicalEdge p b.val
  rw [SimpleGraph.Walk.getVert_zero]

/-- The final physical incidence retains the exact matched endpoint dart,
including when both original attachment vertices are physically the same. -/
theorem gramIntrinsicWholeSegmentPhysicalEdgeAt_last {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) :
    (gramIntrinsicWholeSegmentPhysicalEdgeAt p b
      ⟨gramIntrinsicWholeSegmentEdgeCount p b-1,by
        have hp := gramIntrinsicWholeSegmentPhysicalEdge_card_pos p b
        change 0 < gramIntrinsicWholeSegmentEdgeCount p b at hp
        omega⟩).val=
      gramIntrinsicCoreDartPhysicalEdge p ((gramIntrinsicCoreBoundaryMatching p).val b).val := by
  let w := gramIntrinsicWholeSegmentPath p b
  have hlen : w.length+1=2*gramIntrinsicWholeSegmentEdgeCount p b :=
    gramIntrinsicWholeSegmentPath_length_add_one p b
  have hp : 0 < gramIntrinsicWholeSegmentEdgeCount p b := gramIntrinsicWholeSegmentPhysicalEdge_card_pos p b
  have hindex : 2*(gramIntrinsicWholeSegmentEdgeCount p b-1)+1=w.length := by omega
  have hrev := gramIntrinsicWholeSegmentPath_reversal_positions p b
    (gramIntrinsicWholeSegmentEdgeCount p b-1)
      (show 2*(gramIntrinsicWholeSegmentEdgeCount p b-1)+1≤ w.length from hindex.le)
  change w.getVert (2*(gramIntrinsicWholeSegmentEdgeCount p b-1)+1)=
    (w.getVert (2*(gramIntrinsicWholeSegmentEdgeCount p b-1))).symm at hrev
  rw [hindex,SimpleGraph.Walk.getVert_length] at hrev
  change gramIntrinsicCoreDartPhysicalEdge p
    (w.getVert (2*(gramIntrinsicWholeSegmentEdgeCount p b-1)))=_
  exact (gramIntrinsicCoreDartPhysicalEdge_symm p
    (w.getVert (2*(gramIntrinsicWholeSegmentEdgeCount p b-1)))).symm.trans
      (congrArg (gramIntrinsicCoreDartPhysicalEdge p) hrev.symm)

end EllipsoidFitting.Graph.CompressedLiftGram

end
