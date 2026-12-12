import graph.graph.marked_edge_segments_iso
import graph.offdiag.gram.physical_edge_segment_relation
import graph.offdiag.gram.core.path_endpoint_ports
import graph.offdiag.gram.core.path_tagged_ports
import graph.offdiag.gram.intrinsic.segment_tagged_ports
import graph.offdiag.gram.tagged.short_core_mass
import graph.offdiag.gram.core.path_graph_iso

/-!
# Path segment status

This module collects the following parts, each in its own section:

- `path_segments`: The actual clean stretch preserves the true segment classes
- `path_segment_mass`: Exact true segment lengths under an actual clean stretch
- `path_tagged_segments`: True segment membership of transported original attachment tags
- `path_segment_status`: Actual clean subdivision preserves the computed segment kind
-/

/-! ## `path_segments` -/

section

/-! # The actual clean stretch preserves the true segment classes

The literal core graph is the genuine three-edge subdivision, and its
actual attachments are precisely the old attachments. Thus this map
acts on actual components of the original dart graph; no supplied
segment labels or simple physical path assumption is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))
variable (hBc : GramIntrinsicBridgeCore (gramMinimalPattern W) (.inr (.inl B)))
variable (hSc : GramIntrinsicBridgeCore (gramMinimalPattern W) (.inl S))
local notation "old" => gramMinimalPattern W
local notation "new" => gramCorePathInsertedPattern p W B S A π
local notation "oldB" => (Subtype.mk (Sum.inr (Sum.inl B)) hBc : GramIntrinsicCoreVertex old)
local notation "oldS" => (Subtype.mk (Sum.inl S) hSc : GramIntrinsicCoreVertex old)
local notation "Mo" => (fun x : GramIntrinsicCoreVertex old=>x∈gramIntrinsicCoreAttachments old)
local notation "Mn" => (fun x : GramIntrinsicCoreVertex new=>x∈gramIntrinsicCoreAttachments new)
local notation "f" => gramCorePathCoreGraphIso p W B S A π hBc hSc

 include A in
 theorem gramCorePathCore_subdivision_edge :
    (gramIntrinsicCoreGraph old).Adj oldB oldS:=
  gramCorePathSubdivision_old_edge p W B S A

 theorem gramCorePathCore_subdivision_marks (v : GramIntrinsicCoreVertex old ⊕ Fin 2) :
    graphSubdivisionMarks Mo v ↔ Mn (f v) := by
  cases v with
  | inl x => exact (gramCorePathCoreAttachments_old p W B S A π hBc hSc x).symm
  | inr i =>
    constructor
    · intro h
      exact False.elim h
    · intro h
      exact False.elim (gramCorePathCoreAttachments_new_not p W B S A π hBc hSc i h)

 noncomputable def gramCorePathSegmentEquiv :
    GramIntrinsicCoreSegmentClass old ≃ GramIntrinsicCoreSegmentClass new:=
  (gramIntrinsicCorePhysicalSegmentEquiv old).symm.trans
    ((graphSubdivisionMarkedSegmentEquiv (gramIntrinsicCoreGraph old)
      (gramCorePathCore_subdivision_edge p W B S A hBc hSc) Mo).symm.trans
      ((graphMarkedEdgeSegmentIso f (graphSubdivisionMarks Mo) Mn
        (gramCorePathCore_subdivision_marks p W B S A π hBc hSc)).trans
          (gramIntrinsicCorePhysicalSegmentEquiv new)))

 include hBc hSc in
 theorem gramCorePathSegmentClass_card_eq :
    Nat.card (GramIntrinsicCoreSegmentClass old)=Nat.card (GramIntrinsicCoreSegmentClass new):=
  Nat.card_congr (gramCorePathSegmentEquiv p W B S A π hBc hSc)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_segment_mass` -/

section

/-! # Exact true segment lengths under an actual clean stretch

The selected actual component gains two physical incidences. Every other
actual component has the same length. No freely chosen segment mask is
introduced by this transport.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance corePathMassFiniteFintype {T : Type*} [Finite T] : Fintype T:=Fintype.ofFinite T

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))
variable (hBc : GramIntrinsicBridgeCore (gramMinimalPattern W) (.inr (.inl B)))
variable (hSc : GramIntrinsicBridgeCore (gramMinimalPattern W) (.inl S))
local notation "old" => gramMinimalPattern W
local notation "new" => gramCorePathInsertedPattern p W B S A π
local notation "oldB" => (Subtype.mk (Sum.inr (Sum.inl B)) hBc : GramIntrinsicCoreVertex old)
local notation "oldS" => (Subtype.mk (Sum.inl S) hSc : GramIntrinsicCoreVertex old)
local notation "f" => gramCorePathCoreGraphIso p W B S A π hBc hSc
local notation "E" => gramCorePathSegmentEquiv p W B S A π hBc hSc
local notation "hab" => gramCorePathCore_subdivision_edge p W B S A hBc hSc

 noncomputable def gramCorePathPhysicalEdgeCollapse (e : GramIntrinsicCorePhysicalEdge new) :
    GramIntrinsicCorePhysicalEdge old:=
  graphSubdivisionEdgeCollapse (gramIntrinsicCoreGraph old) hab ((f).mapEdgeSet.symm e)

 theorem gramCorePathSegmentEquiv_symm_at_edge (e : GramIntrinsicCorePhysicalEdge new) :
    (E).symm (gramIntrinsicCorePhysicalEdgeSegment new e)=
      gramIntrinsicCorePhysicalEdgeSegment old (gramCorePathPhysicalEdgeCollapse p W B S A π hBc hSc e) := by
  rw [←gramIntrinsicCorePhysicalSegmentEquiv_mk new e]
  simp only [gramCorePathSegmentEquiv,Equiv.symm_trans_apply,Equiv.symm_apply_apply,Equiv.symm_symm]
  rfl

 noncomputable def gramCorePathSegmentPhysicalFiberEquiv (C : GramIntrinsicCoreSegmentClass old) :
    GramIntrinsicSegmentPhysicalEdge new (E C) ≃
      {e : (graphEdgeSubdivision3 (gramIntrinsicCoreGraph old) oldB oldS).edgeSet //
        gramIntrinsicCorePhysicalEdgeSegment old
          (graphSubdivisionEdgeCollapse (gramIntrinsicCoreGraph old) hab e)=C}:=
  Equiv.subtypeEquiv (f).mapEdgeSet.symm (fun e=>by
    change gramIntrinsicCorePhysicalEdgeSegment new e=E C ↔
      gramIntrinsicCorePhysicalEdgeSegment old (gramCorePathPhysicalEdgeCollapse p W B S A π hBc hSc e)=C
    rw [←gramCorePathSegmentEquiv_symm_at_edge p W B S A π hBc hSc e]
    exact ⟨fun h=>by rw [h,Equiv.symm_apply_apply],fun h=>by
      apply (E).symm.injective
      simpa only [Equiv.symm_apply_apply] using h⟩)

 theorem gramCorePathSegmentPhysicalEdge_card (C : GramIntrinsicCoreSegmentClass old) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge new (E C))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge old C)+
        if gramIntrinsicCorePhysicalEdgeSegment old (⟨s(oldB,oldS),hab⟩ : GramIntrinsicCorePhysicalEdge old)=C
          then 2 else 0 := by
  rw [Nat.card_congr (gramCorePathSegmentPhysicalFiberEquiv p W B S A π hBc hSc C)]
  have h:=graphSubdivisionEdgeCollapse_label_fiber_card (gramIntrinsicCoreGraph old) hab
    (gramIntrinsicCorePhysicalEdgeSegment old) C
  by_cases hC : gramIntrinsicCorePhysicalEdgeSegment old
      (⟨s(oldB,oldS),hab⟩ : GramIntrinsicCorePhysicalEdge old)=C
  · simpa only [ite_eq_left hC] using h
  · simpa only [ite_eq_right hC] using h

 theorem gramCorePathSegmentPhysicalEdge_card_other (C : GramIntrinsicCoreSegmentClass old)
    (hC : gramIntrinsicCorePhysicalEdgeSegment old (⟨s(oldB,oldS),hab⟩ : GramIntrinsicCorePhysicalEdge old)≠C) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge new (E C))=Nat.card (GramIntrinsicSegmentPhysicalEdge old C):=by
  rw [gramCorePathSegmentPhysicalEdge_card p W B S A π hBc hSc C,ite_eq_right hC,Nat.add_zero]

 theorem gramCorePathSegmentPhysicalEdge_card_selected :
    Nat.card (GramIntrinsicSegmentPhysicalEdge new
      (E (gramIntrinsicCorePhysicalEdgeSegment old (⟨s(oldB,oldS),hab⟩ : GramIntrinsicCorePhysicalEdge old))))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge old
        (gramIntrinsicCorePhysicalEdgeSegment old (⟨s(oldB,oldS),hab⟩ : GramIntrinsicCorePhysicalEdge old)))+2:=by
  rw [gramCorePathSegmentPhysicalEdge_card p W B S A π hBc hSc,ite_eq_left rfl]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_tagged_segments` -/

section

/-! # True segment membership of transported original attachment tags

The tagged sample and block copies of a selected endpoint follow different
new physical incidences. Both incidences collapse to the same old selected
edge. Every unselected original incidence is retained literally. Thus the
actual component labels commute with the genuine tagged-port bijection.
No independent scheme labels or endpoint deduplication are introduced.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance taggedSegmentQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance taggedSegmentCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- The physical edge is the true outgoing boundary dart's incidence.
Both tagged copies of one endpoint are retained as separate inputs. -/
noncomputable def gramIntrinsicTaggedCorePortPhysicalEdge {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicTaggedCorePort p) : GramIntrinsicCorePhysicalEdge p :=
  gramIntrinsicCoreDartPhysicalEdge p (gramIntrinsicTaggedCorePortBoundary p z).val

@[simp] theorem gramIntrinsicTaggedCorePortPhysicalEdge_ambient {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicTaggedCorePort p) :
    Sym2.map Subtype.val (gramIntrinsicTaggedCorePortPhysicalEdge p z).val=
      gramIntrinsicEndpointEdge p (gramIntrinsicTaggedCorePort_original z) :=
  (gramIntrinsicTaggedCorePortBoundary_edge p z).symm

@[simp] theorem gramIntrinsicTaggedCorePortPhysicalEdge_segment {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicCorePhysicalEdgeSegment p (gramIntrinsicTaggedCorePortPhysicalEdge p z)=
      gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z) :=
  gramIntrinsicCorePhysicalEdgeSegment_at_dart p _

theorem taggedPhysicalEdge_ext {k : ℕ} {p : GramWickPattern k}
    {e f : GramIntrinsicCorePhysicalEdge p}
    (h : Sym2.map Subtype.val e.val=Sym2.map Subtype.val f.val) : e=f :=
  Subtype.ext (Sym2.map.injective Subtype.val_injective h)

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))
variable (hBc : GramIntrinsicBridgeCore (gramMinimalPattern W) (Sum.inr (Sum.inl B)))
variable (hSc : GramIntrinsicBridgeCore (gramMinimalPattern W) (Sum.inl S))
local notation "old" => gramMinimalPattern W
local notation "new" => gramCorePathInsertedPattern p W B S A π
local notation "oldB" => (Subtype.mk (Sum.inr (Sum.inl B)) hBc : GramIntrinsicCoreVertex old)
local notation "oldS" => (Subtype.mk (Sum.inl S) hSc : GramIntrinsicCoreVertex old)
local notation "f" => gramCorePathCoreGraphIso p W B S A π hBc hSc
local notation "hab" => gramCorePathCore_subdivision_edge p W B S A hBc hSc
local notation "T" => gramCorePathTaggedPortEquiv p W B S A π hBc hSc

private theorem taggedPathEdge_ambient (j : Fin 3) :
    Sym2.map Subtype.val ((f).mapEdgeSet
      (graphSubdivisionPathEdge (gramIntrinsicCoreGraph old) (a:=oldB) (b:=oldS) j)).val=
      if j=0 then s(gramCorePathDamagedVertexMap p W B S A π (Sum.inr (Sum.inl B)),
        Sum.inl (gramCorePathNewSampleClass p W B S A π)) else
      if j=1 then s((Sum.inl (gramCorePathNewSampleClass p W B S A π) : GramIntrinsicDamagedVertex new),
        Sum.inr (Sum.inl (gramCorePathNewBlock p W B S A π))) else
        s((Sum.inr (Sum.inl (gramCorePathNewBlock p W B S A π)) : GramIntrinsicDamagedVertex new),
          gramCorePathDamagedVertexMap p W B S A π (Sum.inl S)) := by
  fin_cases j <;> rfl

private theorem taggedRetainedEdge_ambient
    (e : {e : GramIntrinsicCorePhysicalEdge old // e.val≠s(oldB,oldS)}) :
    Sym2.map Subtype.val ((f).mapEdgeSet
      (graphSubdivisionRetainedEdge (gramIntrinsicCoreGraph old) e)).val=
      Sym2.map (gramCorePathDamagedVertexMap p W B S A π) (Sym2.map Subtype.val e.val.val) := by
  change Sym2.map Subtype.val (Sym2.map f (Sym2.map Sum.inl e.val.val))=_
  simp only [Sym2.map_map]
  rfl

include π in
private theorem taggedOldEdge_selected
    (z : GramIntrinsicTaggedCorePort old) (ha : A.Selected (gramIntrinsicTaggedCorePort_original z)) :
    gramIntrinsicTaggedCorePortPhysicalEdge old z=
      (Subtype.mk s(oldB,oldS) hab : GramIntrinsicCorePhysicalEdge old) := by
  apply taggedPhysicalEdge_ext
  rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient]
  change gramIntrinsicEndpointEdge old (gramIntrinsicTaggedCorePort_original z)=
    s((Sum.inr (Sum.inl B) : GramIntrinsicDamagedVertex old),Sum.inl S)
  unfold gramIntrinsicEndpointEdge
  rw [A.selected_class _ ha,gramCorePathSelectedEndpoint_block p W B S A _ ha]
  exact Sym2.eq_swap

include π in
private theorem taggedOldEdge_not_selected
    (z : GramIntrinsicTaggedCorePort old) (ha : ¬A.Selected (gramIntrinsicTaggedCorePort_original z)) :
    (gramIntrinsicTaggedCorePortPhysicalEdge old z).val≠s(oldB,oldS) := by
  intro he
  have hh := congrArg (Sym2.map (Subtype.val : GramIntrinsicCoreVertex old→ GramIntrinsicDamagedVertex old)) he
  rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient] at hh
  change gramIntrinsicEndpointEdge old (gramIntrinsicTaggedCorePort_original z)=
    s((Sum.inr (Sum.inl B) : GramIntrinsicDamagedVertex old),Sum.inl S) at hh
  unfold gramIntrinsicEndpointEdge at hh
  rcases Sym2.eq_iff.mp hh with ⟨hbad,_⟩|⟨hs,hb⟩
  · cases hbad
  · apply ha
    exact A.cover _ (by
      have hb' := Sum.inr.inj hb
      change (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDamagedBlockEdges old (Sum.inl B)
      rw [←hb']
      exact gramIntrinsicDamagedBlockOfEdge_mem old (gramIntrinsicTaggedCorePort_original z).1)
      (Sum.inl.inj hs)

/-- The literal original physical edge of every transported tag collapses
to its old edge, including selected S/B duplicate endpoint tags. -/
theorem gramCorePathTaggedPortPhysicalEdge_collapse
    (z : GramIntrinsicTaggedCorePort old) :
    gramCorePathPhysicalEdgeCollapse p W B S A π hBc hSc
      (gramIntrinsicTaggedCorePortPhysicalEdge new (T z))=
        gramIntrinsicTaggedCorePortPhysicalEdge old z := by
  by_cases ha : A.Selected (gramIntrinsicTaggedCorePort_original z)
  · have hm := (gramIntrinsicCoreAttachmentPortsAt_mem_iff old
      (gramIntrinsicTaggedCorePort_attachment z) (gramIntrinsicTaggedCorePort_original z)).mp z.2.property
    rw [A.selected_class _ ha,gramCorePathSelectedEndpoint_block p W B S A _ ha] at hm
    obtain ⟨j,hj⟩ := ha
    rcases hm.2.2 with hs|hb
    · have he : gramIntrinsicTaggedCorePortPhysicalEdge new (T z)=
          (f).mapEdgeSet (graphSubdivisionPathEdge (gramIntrinsicCoreGraph old) (a:=oldB) (b:=oldS) 2) := by
        apply taggedPhysicalEdge_ext
        rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient,gramCorePathTaggedPortEquiv_original,
          ←hj,gramCorePathPortImage_sample_selected p W B S A π _ hs,
          taggedPathEdge_ambient]
        simp only [show (2 : Fin 3)≠0 from by decide,show (2 : Fin 3)≠1 from by decide,ite_false]
        unfold gramIntrinsicEndpointEdge
        have hblock : gramIntrinsicDamagedBlockOfEdge new (gramCorePathNewEndpoint A 0 j).1=
            Sum.inl (gramCorePathNewBlock p W B S A π) :=
          gramCorePathNewEndpoint_block p W B S A π j
        rw [gramCorePathNewEndpoint_sample,ite_eq_left rfl,hblock]
        exact Sym2.eq_swap
      rw [he,gramCorePathPhysicalEdgeCollapse,Equiv.symm_apply_apply,
        graphSubdivisionEdgeCollapse_path]
      exact (taggedOldEdge_selected p W B S A π hBc hSc z ⟨j,hj⟩).symm
    · have he : gramIntrinsicTaggedCorePortPhysicalEdge new (T z)=
          (f).mapEdgeSet (graphSubdivisionPathEdge (gramIntrinsicCoreGraph old) (a:=oldB) (b:=oldS) 0) := by
        apply taggedPhysicalEdge_ext
        rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient,gramCorePathTaggedPortEquiv_original,←hj]
        rw [gramCorePathPortImage_unselected p W B S A π _ _ (by
          rintro ⟨h,_⟩
          have hh := hb.symm.trans h
          cases hh)]
        rw [taggedPathEdge_ambient]
        simp only [ite_true]
        unfold gramIntrinsicEndpointEdge
        have hblock : gramIntrinsicDamagedBlockOfEdge new (gramCorePathOldEndpoint A.layout (A.endpoint j)).1=
            gramCorePathDamagedBlockMap p W B S A π
              (gramIntrinsicDamagedBlockOfEdge old (A.endpoint j).1) :=
          gramCorePathOldEndpoint_block p W B S A π (A.endpoint j).1
        rw [gramCorePathOldEndpoint_sample,ite_eq_left (show A.Selected (A.endpoint j) from ⟨j,rfl⟩),
          hblock,gramCorePathSelectedEndpoint_block p W B S A _ ⟨j,rfl⟩]
        exact Sym2.eq_swap
      rw [he,gramCorePathPhysicalEdgeCollapse,Equiv.symm_apply_apply,
        graphSubdivisionEdgeCollapse_path]
      exact (taggedOldEdge_selected p W B S A π hBc hSc z ⟨j,hj⟩).symm
  · let e : {e : GramIntrinsicCorePhysicalEdge old // e.val≠s(oldB,oldS)} :=
      ⟨gramIntrinsicTaggedCorePortPhysicalEdge old z,
        taggedOldEdge_not_selected p W B S A π hBc hSc z ha⟩
    have he : gramIntrinsicTaggedCorePortPhysicalEdge new (T z)=
        (f).mapEdgeSet (graphSubdivisionRetainedEdge (gramIntrinsicCoreGraph old) e) := by
      apply taggedPhysicalEdge_ext
      rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient,gramCorePathTaggedPortEquiv_original,
        gramCorePathPortImage_unselected p W B S A π _ _ (fun h=>ha h.2),taggedRetainedEdge_ambient]
      change gramIntrinsicEndpointEdge new
        (gramCorePathOldEndpoint A.layout (gramIntrinsicTaggedCorePort_original z))=
          Sym2.map (gramCorePathDamagedVertexMap p W B S A π)
            (Sym2.map Subtype.val (gramIntrinsicTaggedCorePortPhysicalEdge old z).val)
      rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient]
      unfold gramIntrinsicEndpointEdge
      have hblock : gramIntrinsicDamagedBlockOfEdge new
          (gramCorePathOldEndpoint A.layout (gramIntrinsicTaggedCorePort_original z)).1=
            gramCorePathDamagedBlockMap p W B S A π
              (gramIntrinsicDamagedBlockOfEdge old (gramIntrinsicTaggedCorePort_original z).1) :=
        gramCorePathOldEndpoint_block p W B S A π (gramIntrinsicTaggedCorePort_original z).1
      rw [gramCorePathOldEndpoint_sample,ite_eq_right ha,hblock]
      rfl
    rw [he,gramCorePathPhysicalEdgeCollapse,Equiv.symm_apply_apply,
      graphSubdivisionEdgeCollapse_retained]

/-- Actual original segment labels commute with the tagged-port map.
The statement concerns the true DartGraph quotient, not a supplied label. -/
theorem gramCorePathTaggedPort_segment
    (z : GramIntrinsicTaggedCorePort old) :
    gramIntrinsicCoreBoundarySegmentProjection new
        (gramIntrinsicTaggedCorePortBoundary new (T z))=
      gramCorePathSegmentEquiv p W B S A π hBc hSc
        (gramIntrinsicCoreBoundarySegmentProjection old
          (gramIntrinsicTaggedCorePortBoundary old z)) := by
  apply (gramCorePathSegmentEquiv p W B S A π hBc hSc).symm.injective
  rw [Equiv.symm_apply_apply,←gramIntrinsicTaggedCorePortPhysicalEdge_segment,
    gramCorePathSegmentEquiv_symm_at_edge,gramCorePathTaggedPortPhysicalEdge_collapse,
    gramIntrinsicTaggedCorePortPhysicalEdge_segment]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_segment_status` -/

section

/-! # Actual clean subdivision preserves the computed segment kind

Selected sample tags move to a genuine new clean edge; selected block
tags retain the old clean edge. All other original dirty tests are exact.
Actual tag coverage then proves the kind of every whole segment is fixed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))
local notation "old" => gramMinimalPattern W
local notation "new" => gramCorePathInsertedPattern p W B S A π

theorem gramCorePathPortImage_dirty_iff (u : GramIntrinsicDamagedVertex old) (x : GramSampleEndpoint k) :
    (gramCorePathPortImage p W B S A π u x).1∈gramIntrinsicDirtyOriginalEdges new ↔
      x.1∈gramIntrinsicDirtyOriginalEdges old := by
  unfold gramCorePathPortImage
  split_ifs with h
  · have hn : x.1∉gramIntrinsicDirtyOriginalEdges old:=by
      intro hx
      have hm:=(A.member (Classical.choose h.2)).1
      rw [Classical.choose_spec h.2] at hm
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨B,Finset.mem_univ _,hm⟩)
    exact iff_of_false (gramCorePathNewEdge_not_dirty p W B S A π (Classical.choose h.2)) hn
  · change FiniteDoubleGap.old A.layout x.1∈gramIntrinsicDirtyOriginalEdges new ↔
      x.1∈gramIntrinsicDirtyOriginalEdges old
    exact gramCorePathOldDirtyEdge_iff p W B S A π x.1

variable (hBc : GramIntrinsicBridgeCore (gramMinimalPattern W) (Sum.inr (Sum.inl B)))
variable (hSc : GramIntrinsicBridgeCore (gramMinimalPattern W) (Sum.inl S))

include hBc hSc

theorem gramCorePathTaggedPort_dirty_iff (z : GramIntrinsicTaggedCorePort old) :
    (gramIntrinsicTaggedCorePort_original (gramCorePathTaggedPortEquiv p W B S A π hBc hSc z)).1∈
      gramIntrinsicDirtyOriginalEdges new ↔
        (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges old := by
  rw [gramCorePathTaggedPortEquiv_original]
  exact gramCorePathPortImage_dirty_iff p W B S A π
    (gramIntrinsicTaggedCorePort_attachment z).val (gramIntrinsicTaggedCorePort_original z)

 theorem gramCorePathSegmentIsDirty_iff (hk : 0 < k)
    (hA : (gramIntrinsicCoreAttachments old).Nonempty) (C : GramIntrinsicCoreSegmentClass old) :
    gramIntrinsicSegmentIsDirty new (gramCorePathInsertedPairing p W B S A π)
      (gramCorePathSegmentEquiv p W B S A π hBc hSc C) ↔
        gramIntrinsicSegmentIsDirty old (gramMinimalPairing W) C := by
  apply gramIntrinsicSegmentKind_transport_of_tagged old new (gramMinimalPairing W)
    (gramCorePathInsertedPairing p W B S A π) hk hA
    (gramCorePathTaggedPortEquiv p W B S A π hBc hSc)
    (gramCorePathSegmentEquiv p W B S A π hBc hSc)
    (fun z=>gramCorePathTaggedPort_segment p W B S A π hBc hSc z)
    (fun z=>gramCorePathTaggedPort_dirty_iff p W B S A π hBc hSc z) C

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
