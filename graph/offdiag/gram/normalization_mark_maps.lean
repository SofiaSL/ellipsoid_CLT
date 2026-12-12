import graph.local_group_support_code
import graph.offdiag.gram.core.path_segment_status
import graph.offdiag.gram.original.singleton_mark_transport
import graph.offdiag.gram.glued.intrinsic_tagged_ports

/-!
# Normalization mark maps

This module collects the following parts, each in its own section:

- `segment_strip_normal_form`: Computed terminal masks of genuine physical segments
- `normalization_mark_maps`: Composable actual core and enriched-mark maps
-/

/-! ## `segment_strip_normal_form` -/

section

/-! # Computed terminal masks of genuine physical segments

The canonical base and extension count are computed from each original
physical-edge fiber. Actual clean insertion changes only the selected
fiber by two incidences. In the admissible long branch its terminal base
stays fixed and its extension count increases by exactly one.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance stripNormalFormFiniteFintype {T : Type*} [Finite T] :
    Fintype T:=Fintype.ofFinite T

theorem gramIntrinsicSegmentPhysicalEdge_card_pos {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) :
    0 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C) := by
  induction C using Quotient.inductionOn with
  | h d=>
    exact Nat.card_pos_iff.mpr ⟨⟨⟨gramIntrinsicCoreDartPhysicalEdge p d,
      gramIntrinsicCorePhysicalEdgeSegment_at_dart p d⟩⟩,inferInstance⟩

noncomputable def gramIntrinsicSegmentStripLength {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) : GramCanonicalStripLength:=
  gramCanonicalStripLengthOf (Nat.card (GramIntrinsicSegmentPhysicalEdge p C))
    (gramIntrinsicSegmentPhysicalEdge_card_pos p C)

theorem gramIntrinsicSegmentStripLength_decode {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) :
    (gramIntrinsicSegmentStripLength p C).decode=
      Nat.card (GramIntrinsicSegmentPhysicalEdge p C):=
  gramCanonicalStripLengthOf_decode _ _

/-- The frozen flag is a consequence of the true length, rather than a
separate choice of terminal scheme. -/
theorem gramIntrinsicSegmentStripLength_frozen_iff {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) :
    (gramIntrinsicSegmentStripLength p C).base.val < 2 ↔
      Nat.card (GramIntrinsicSegmentPhysicalEdge p C) ≤ 2 := by
  let L:=gramIntrinsicSegmentStripLength p C
  have hd:=gramIntrinsicSegmentStripLength_decode p C
  change L.decode=Nat.card (GramIntrinsicSegmentPhysicalEdge p C) at hd
  constructor
  · intro h
    change L.base.val < 2 at h
    have hu:=L.frozen h
    rw [GramCanonicalStripLength.decode,hu] at hd
    omega
  · intro h
    have hb:=L.base.isLt
    rw [GramCanonicalStripLength.decode] at hd
    change L.base.val < 2
    omega

section Clean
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
local notation "hab" => gramCorePathCore_subdivision_edge p W B S A hBc hSc
local notation "E" => gramCorePathSegmentEquiv p W B S A π hBc hSc
local notation "selected" => gramIntrinsicCorePhysicalEdgeSegment old
  (Subtype.mk s(oldB,oldS) hab : GramIntrinsicCorePhysicalEdge old)

theorem gramCorePathSegmentStripLength_other (C : GramIntrinsicCoreSegmentClass old)
    (hC : selected≠C) :
    gramIntrinsicSegmentStripLength new (E C)=gramIntrinsicSegmentStripLength old C := by
  apply GramCanonicalStripLength.decode_injective
  rw [gramIntrinsicSegmentStripLength_decode,gramIntrinsicSegmentStripLength_decode]
  exact gramCorePathSegmentPhysicalEdge_card_other p W B S A π hBc hSc C hC

/-- Only the genuine long branch has an unrestricted extension stream. -/
theorem gramCorePathSegmentStripLength_selected
    (hL : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge old selected)) :
    (gramIntrinsicSegmentStripLength new (E selected)).base=
        (gramIntrinsicSegmentStripLength old selected).base ∧
      (gramIntrinsicSegmentStripLength new (E selected)).units=
        (gramIntrinsicSegmentStripLength old selected).units+1 := by
  have hcard:=gramCorePathSegmentPhysicalEdge_card_selected p W B S A π hBc hSc
  have hn : gramIntrinsicSegmentStripLength new (E selected)=
      gramCanonicalStripLengthOf (Nat.card (GramIntrinsicSegmentPhysicalEdge old selected)+2) (by omega) := by
    apply GramCanonicalStripLength.decode_injective
    rw [gramIntrinsicSegmentStripLength_decode,gramCanonicalStripLengthOf_decode]
    exact hcard
  rw [hn]
  exact gramCanonicalStripLengthOf_add_two _ (gramIntrinsicSegmentPhysicalEdge_card_pos old selected) hL

end Clean
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `normalization_mark_maps` -/

section

/-! # Composable actual core and enriched-mark maps

Every transport includes the full attachment-tagged original endpoint
formula at a specified literal embedding. The primitive maps below come
from actual leading insertion, covered singleton erasure, and cyclic
reindexing. They make no counting or canonical-fiber assertion.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

structure GramCoreMarkTransport {j k : ℕ} (p : GramWickPattern j) (q : GramWickPattern k)
    (f : GramSampleEndpoint j ↪ GramSampleEndpoint k) where
  core : gramIntrinsicCoreGraph p ≃g gramIntrinsicCoreGraph q
  attachments : gramIntrinsicCoreAttachments p ≃ gramIntrinsicCoreAttachments q
  tagged : GramIntrinsicTaggedCorePort p ≃ GramIntrinsicTaggedCorePort q
  original : ∀z : GramIntrinsicTaggedCorePort p,
    gramIntrinsicTaggedCorePort_original (tagged z)=f (gramIntrinsicTaggedCorePort_original z)

namespace GramCoreMarkTransport

noncomputable def refl {k : ℕ} (p : GramWickPattern k) :
    GramCoreMarkTransport p p (Function.Embedding.refl _) where
  core := SimpleGraph.Iso.refl
  attachments := Equiv.refl _
  tagged := Equiv.refl _
  original _ := rfl

noncomputable def trans {j k l : ℕ} {p : GramWickPattern j} {q : GramWickPattern k}
    {r : GramWickPattern l} {f : GramSampleEndpoint j ↪ GramSampleEndpoint k}
    {g : GramSampleEndpoint k ↪ GramSampleEndpoint l}
    (A : GramCoreMarkTransport p q f) (B : GramCoreMarkTransport q r g) :
    GramCoreMarkTransport p r (f.trans g) where
  core := A.core.trans B.core
  attachments := A.attachments.trans B.attachments
  tagged := A.tagged.trans B.tagged
  original z := by
    change gramIntrinsicTaggedCorePort_original (B.tagged (A.tagged z))=
      g (f (gramIntrinsicTaggedCorePort_original z))
    rw [B.original,A.original]

noncomputable def congrTarget {j k : ℕ} {p : GramWickPattern j}
    {q r : GramWickPattern k} {f : GramSampleEndpoint j ↪ GramSampleEndpoint k}
    (h : q=r) (A : GramCoreMarkTransport p q f) : GramCoreMarkTransport p r f := by
  subst r
  exact A

noncomputable def congrSource {j k : ℕ} {p r : GramWickPattern j}
    {q : GramWickPattern k} {f : GramSampleEndpoint j ↪ GramSampleEndpoint k}
    (h : p=r) (A : GramCoreMarkTransport p q f) : GramCoreMarkTransport r q f := by
  subst r
  exact A

end GramCoreMarkTransport

noncomputable def gramCyclicCoreMarkTransport {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    GramCoreMarkTransport (p.cyclicReindex e) p
      (gramSampleEndpointCyclicEquiv e).toEmbedding where
  core := gramIntrinsicCoreGraphCyclicIso p e he
  attachments := gramIntrinsicCoreAttachmentCyclicEquiv p e he
  tagged := gramIntrinsicTaggedCorePortCyclicEquiv p W e he
  original z := gramIntrinsicTaggedCorePortCyclicEquiv_original p W e he z

noncomputable def gramSingletonCoreMarkTransport {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 2≤ k)
    (i : Fin k) (hsingle : ∀j,p.sample.r i j→ j=i)
    (hcovered : i∈gramIntrinsicCoveredEdges (gramMinimalPattern W)) :
    GramCoreMarkTransport (gramOriginalSingletonErasedPattern p W hk i hsingle)
      (gramMinimalPattern W) (gramOriginalSingletonRetainedEndpoint hk i) where
  core := gramOriginalSingletonErasedCoreGraphIso p W hk i hsingle hcovered
  attachments := gramOriginalSingletonErasedAttachmentEquiv p W hk i hsingle hcovered
  tagged := gramOriginalSingletonErasedTaggedPortEquiv p W hk i hsingle hcovered
  original z := gramOriginalSingletonErasedTaggedPortEquiv_original p W hk i hsingle hcovered z

noncomputable def gramLeadingCoreMarkTransport {k n : ℕ} (hk : 0< k) (a : Fin k)
    (hn : n≤ k) (hn0 : 0< n) (hq0 : 0< k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hδ : gramDimensionDeficit p=0) :
    GramCoreMarkTransport (gramMinimalPattern V) (gramClosedIntervalGluedPattern hk a hn p q W V)
      (gramLocalCyclicEndpoint hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) where
  core := gramGluedIntrinsicCoreGraphIso hk a hn hn0 hq0 p q W V hδ
  attachments := gramGluedIntrinsicCoreAttachmentEquiv hk a hn hn0 hq0 p q W V hδ
  tagged := gramGluedIntrinsicTaggedCorePortEquiv hk a hn hn0 hq0 p q W V hδ
  original z := gramGluedIntrinsicTaggedCorePortEquiv_original hk a hn hn0 hq0 p q W V hδ z

end EllipsoidFitting.Graph.CompressedLiftGram

end
