import graph.offdiag.gram.clean.last
import graph.offdiag.gram.clean.last_writer_tags
import graph.offdiag.gram.pattern_eq_segment_metadata
import graph.offdiag.gram.tagged.short_core_mass

/-!
# Last state

This module collects the following parts, each in its own section:

- `last_state_segment_metadata`: All true segment metadata of the proper-state clean reader
- `last_state_normal_form`: The enabled clean stream keeps its actual terminal base and kind
-/

/-! ## `last_state_segment_metadata` -/

section

/-! # All true segment metadata of the proper-state clean reader

Canonicalization is the actual minimum's equality proof. All original
tags then follow the genuine clean insertion and its computed rotation.
The chosen component alone gains two physical incidences.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration n)
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern X.1.2.val),
    GramIntrinsicBridgeCore (gramMinimalPattern X.1.2.val) v)
  (hc : (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot X)).1∈
    gramIntrinsicCoveredEdges (gramMinimalPattern X.1.2.val))
  (π : Equiv.Perm (Fin 2))

noncomputable def gramCleanLastStateReaderSegmentEquiv :
    GramIntrinsicCoreSegmentClass X.1.1 ≃
      GramIntrinsicCoreSegmentClass (gramCleanLastStateReader X hfull hc π).1.1:=
  (GramSafePatternEq.segmentEquiv X.1.2.property.symm).trans
    (gramCanonicalCleanLastReaderSegmentEquiv X.1.1 X.1.2.val
      (gramCleanLastStateCanonicalRoot X) hfull hc π)

theorem gramCleanLastStateReaderTaggedPort_segment (w : GramIntrinsicTaggedCorePort X.1.1) :
    gramIntrinsicTaggedCorePortSegment (gramCleanLastStateReader X hfull hc π).1.1
      (gramCleanLastStateReaderTaggedPortEquiv X hfull hc π w)=
      gramCleanLastStateReaderSegmentEquiv X hfull hc π
        (gramIntrinsicTaggedCorePortSegment X.1.1 w):=by
  have h:=gramCanonicalCleanLastReaderTaggedPort_segment X.1.1 X.1.2.val
    (gramCleanLastStateCanonicalRoot X) hfull hc π
    (GramSafePatternEq.taggedPortEquiv X.1.2.property.symm w)
  exact h.trans (congrArg
    (gramCanonicalCleanLastReaderSegmentEquiv X.1.1 X.1.2.val
      (gramCleanLastStateCanonicalRoot X) hfull hc π)
    (GramSafePatternEq.taggedPort_segment X.1.2.property.symm w))

theorem gramCleanLastStateReaderTaggedPort_length (w : GramIntrinsicTaggedCorePort X.1.1) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge (gramCleanLastStateReader X hfull hc π).1.1
      (gramIntrinsicTaggedCorePortSegment (gramCleanLastStateReader X hfull hc π).1.1
        (gramCleanLastStateReaderTaggedPortEquiv X hfull hc π w)))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1 (gramIntrinsicTaggedCorePortSegment X.1.1 w))+
        if gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val=
          gramIntrinsicTaggedCorePortSegment X.1.1 w then 2 else 0:=by
  have h:=gramCanonicalCleanLastReaderTaggedPort_length X.1.1 X.1.2.val
    (gramCleanLastStateCanonicalRoot X) hfull hc π
    (GramSafePatternEq.taggedPortEquiv X.1.2.property.symm w)
  have he : gramIntrinsicTaggedCorePortSegment (gramMinimalPattern X.1.2.val)
        (gramCleanLastStateCanonicalRoot X)=
      gramIntrinsicTaggedCorePortSegment (gramMinimalPattern X.1.2.val)
        (GramSafePatternEq.taggedPortEquiv X.1.2.property.symm w) ↔
      gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val=gramIntrinsicTaggedCorePortSegment X.1.1 w:=by
    change gramIntrinsicTaggedCorePortSegment (gramMinimalPattern X.1.2.val)
        (GramSafePatternEq.taggedPortEquiv X.1.2.property.symm X.2.val)=_ ↔ _
    rw [GramSafePatternEq.taggedPort_segment,GramSafePatternEq.taggedPort_segment]
    exact (GramSafePatternEq.segmentEquiv X.1.2.property.symm).injective.eq_iff
  rw [GramSafePatternEq.taggedPort_segment_length] at h
  by_cases hC:gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val=
      gramIntrinsicTaggedCorePortSegment X.1.1 w
  · rw [ite_eq_left (he.mpr hC)] at h
    rw [ite_eq_left hC]
    exact h
  · rw [ite_eq_right (fun hh=>hC (he.mp hh))] at h
    rw [ite_eq_right hC]
    exact h

theorem gramCleanLastStateReaderTaggedPort_dirty_iff (w : GramIntrinsicTaggedCorePort X.1.1) :
    (gramIntrinsicTaggedCorePort_original (gramCleanLastStateReaderTaggedPortEquiv X hfull hc π w)).1∈
      gramIntrinsicDirtyOriginalEdges (gramCleanLastStateReader X hfull hc π).1.1 ↔
    (gramIntrinsicTaggedCorePort_original w).1∈gramIntrinsicDirtyOriginalEdges X.1.1:=
  (gramCanonicalCleanLastReaderTaggedPort_dirty_iff X.1.1 X.1.2.val
    (gramCleanLastStateCanonicalRoot X) hfull hc π
    (GramSafePatternEq.taggedPortEquiv X.1.2.property.symm w)).trans
      (GramDirtyPatternEq.tagged_dirty_iff X.1.2.property.symm w)

theorem gramCleanLastStateReaderTaggedPort_clean_iff (w : GramIntrinsicTaggedCorePort X.1.1) :
    (gramIntrinsicTaggedCorePort_original (gramCleanLastStateReaderTaggedPortEquiv X hfull hc π w)).1∈
      gramIntrinsicCoveredEdges (gramCleanLastStateReader X hfull hc π).1.1 ↔
    (gramIntrinsicTaggedCorePort_original w).1∈gramIntrinsicCoveredEdges X.1.1:=by
  have h:=not_congr (gramCleanLastStateReaderTaggedPort_dirty_iff X hfull hc π w)
  simpa only [gramIntrinsicDirtyOriginalEdges,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not] using h

theorem gramCleanLastStateReaderTaggedPort_normalForm_other (w : GramIntrinsicTaggedCorePort X.1.1)
    (hne : gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val≠
      gramIntrinsicTaggedCorePortSegment X.1.1 w) :
    gramIntrinsicSegmentStripLength (gramCleanLastStateReader X hfull hc π).1.1
      (gramIntrinsicTaggedCorePortSegment (gramCleanLastStateReader X hfull hc π).1.1
        (gramCleanLastStateReaderTaggedPortEquiv X hfull hc π w))=
      gramIntrinsicSegmentStripLength X.1.1 (gramIntrinsicTaggedCorePortSegment X.1.1 w):=by
  apply GramCanonicalStripLength.decode_injective
  rw [gramIntrinsicSegmentStripLength_decode,gramIntrinsicSegmentStripLength_decode,
    gramCleanLastStateReaderTaggedPort_length,ite_eq_right hne,Nat.add_zero]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_state_normal_form` -/

section

/-! # The enabled clean stream keeps its actual terminal base and kind

The true selected long component gains one orientation unit. Its base
length and every component's clean/dirty kind are preserved; no mask or
status is included as an independent record field.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration n)
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern X.1.2.val),
    GramIntrinsicBridgeCore (gramMinimalPattern X.1.2.val) v)
  (hc : (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot X)).1∈
    gramIntrinsicCoveredEdges (gramMinimalPattern X.1.2.val))
  (π : Equiv.Perm (Fin 2))

theorem gramCleanLastStateReaderTaggedPort_normalForm_selected
    (w : GramIntrinsicTaggedCorePort X.1.1)
    (hC : gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val=
      gramIntrinsicTaggedCorePortSegment X.1.1 w)
    (hl : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
      (gramIntrinsicTaggedCorePortSegment X.1.1 w))) :
    (gramIntrinsicSegmentStripLength (gramCleanLastStateReader X hfull hc π).1.1
      (gramIntrinsicTaggedCorePortSegment (gramCleanLastStateReader X hfull hc π).1.1
        (gramCleanLastStateReaderTaggedPortEquiv X hfull hc π w))).base=
      (gramIntrinsicSegmentStripLength X.1.1 (gramIntrinsicTaggedCorePortSegment X.1.1 w)).base ∧
    (gramIntrinsicSegmentStripLength (gramCleanLastStateReader X hfull hc π).1.1
      (gramIntrinsicTaggedCorePortSegment (gramCleanLastStateReader X hfull hc π).1.1
        (gramCleanLastStateReaderTaggedPortEquiv X hfull hc π w))).units=
      (gramIntrinsicSegmentStripLength X.1.1 (gramIntrinsicTaggedCorePortSegment X.1.1 w)).units+1:=by
  have hn : gramIntrinsicSegmentStripLength (gramCleanLastStateReader X hfull hc π).1.1
      (gramIntrinsicTaggedCorePortSegment (gramCleanLastStateReader X hfull hc π).1.1
        (gramCleanLastStateReaderTaggedPortEquiv X hfull hc π w))=
      gramCanonicalStripLengthOf (Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
        (gramIntrinsicTaggedCorePortSegment X.1.1 w))+2) (by omega):=by
    apply GramCanonicalStripLength.decode_injective
    rw [gramIntrinsicSegmentStripLength_decode,gramCanonicalStripLengthOf_decode,
      gramCleanLastStateReaderTaggedPort_length,ite_eq_left hC]
  rw [hn]
  exact gramCanonicalStripLengthOf_add_two _
    (gramIntrinsicSegmentPhysicalEdge_card_pos X.1.1 (gramIntrinsicTaggedCorePortSegment X.1.1 w)) hl

theorem gramCleanLastStateReaderSegment_dirty_iff (C : GramIntrinsicCoreSegmentClass X.1.1) :
    gramIntrinsicSegmentIsDirty (gramCleanLastStateReader X hfull hc π).1.1
      (gramCleanLastStateReader X hfull hc π).1.2.val
      (gramCleanLastStateReaderSegmentEquiv X hfull hc π C) ↔
      gramIntrinsicSegmentIsDirty X.1.1 X.1.2.val C:=by
  exact gramIntrinsicSegmentKind_transport_of_tagged X.1.1
    (gramCleanLastStateReader X hfull hc π).1.1 X.1.2.val
    (gramCleanLastStateReader X hfull hc π).1.2.val (by omega)
    ⟨X.2.val.1.val,X.2.val.1.property⟩
    (gramCleanLastStateReaderTaggedPortEquiv X hfull hc π)
    (gramCleanLastStateReaderSegmentEquiv X hfull hc π)
    (gramCleanLastStateReaderTaggedPort_segment X hfull hc π)
    (gramCleanLastStateReaderTaggedPort_dirty_iff X hfull hc π) C

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
