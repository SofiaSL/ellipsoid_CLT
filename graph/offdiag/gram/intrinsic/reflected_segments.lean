import graph.offdiag.gram.intrinsic.reflected
import graph.offdiag.gram.intrinsic.tagged_core_ports
import graph.offdiag.gram.normalization_mark_maps
import graph.graph.marked_edge_segments_iso
import graph.offdiag.gram.physical_edge_segment_relation
import graph.offdiag.gram.core.path_segment_status

/-!
# Reflected segments

This module collects the following parts, each in its own section:

- `reflected_ports`: Reflection of actual attachment-tagged original ports
- `reflected_segments`: True physical segments under actual whole-trace reflection
-/

/-! ## `reflected_ports` -/

section

/-! # Reflection of actual attachment-tagged original ports

The original edge is reversed and its literal source/target bit is swapped.
No rotation address or independent endpoint field is introduced.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance reflectedCorePortQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance reflectedCorePortVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

theorem gramIntrinsicDamagedBlockOfEdge_reflected {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (i : Fin k) :
    gramIntrinsicDamagedBlockReflectionEquiv p
      (gramIntrinsicDamagedBlockOfEdge p.reflected i)=
      gramIntrinsicDamagedBlockOfEdge p (Fin.rev i) := by
  apply gramIntrinsicDamagedBlock_mem_unique p W (Fin.rev i)
  · exact (gramIntrinsicDamagedBlockReflectionEquiv_edge_mem p _ i).mp
      (gramIntrinsicDamagedBlockOfEdge_mem p.reflected i)
  · exact gramIntrinsicDamagedBlockOfEdge_mem p (Fin.rev i)

theorem gramIntrinsicEndpointEdge_reflected {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (a : GramSampleEndpoint k) :
    Sym2.map (gramIntrinsicDamagedVertexReflectionEquiv p)
      (gramIntrinsicEndpointEdge p.reflected a)=
      gramIntrinsicEndpointEdge p (gramSampleEndpointReflection k a) := by
  change s(Sum.inl (p.reflectionSampleEquiv (gramSampleEndpointClass p.reflected a)),
    Sum.inr (gramIntrinsicDamagedBlockReflectionEquiv p
      (gramIntrinsicDamagedBlockOfEdge p.reflected a.1)))=_
  rw [gramSampleEndpointClass_reflected p a,gramIntrinsicDamagedBlockOfEdge_reflected p W]
  rfl

theorem gramIntrinsicCoreAttachmentPortsAt_reflected_mem {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) 
    (u : GramIntrinsicCoreVertex p.reflected) (a : GramSampleEndpoint k) :
    a∈gramIntrinsicCoreAttachmentPortsAt p.reflected u ↔
      gramSampleEndpointReflection k a∈gramIntrinsicCoreAttachmentPortsAt p
        (gramIntrinsicCoreVertexReflectionEquiv p u) := by
  rw [mem_gramIntrinsicCoreAttachmentPortsAt,mem_gramIntrinsicCoreAttachmentPortsAt]
  constructor
  · rintro ⟨v,huv,ha⟩
    refine ⟨gramIntrinsicCoreVertexReflectionEquiv p v,
      (gramIntrinsicCoreGraphReflectionIso p).map_rel_iff.mpr huv,?_⟩
    have hh := congrArg (Sym2.map (gramIntrinsicDamagedVertexReflectionEquiv p)) ha
    rw [gramIntrinsicEndpointEdge_reflected p W,Sym2.map_mk] at hh
    exact hh
  · rintro ⟨v,huv,ha⟩
    obtain ⟨v,rfl⟩ := (gramIntrinsicCoreVertexReflectionEquiv p).surjective v
    refine ⟨v,(gramIntrinsicCoreGraphReflectionIso p).map_rel_iff.mp huv,?_⟩
    apply Sym2.map.injective (gramIntrinsicDamagedVertexReflectionEquiv p).injective
    rw [gramIntrinsicEndpointEdge_reflected p W,Sym2.map_mk]
    exact ha

noncomputable def gramIntrinsicCorePortFiberReflectionEquiv {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) 
    (u : GramIntrinsicCoreVertex p.reflected) :
    {a : GramSampleEndpoint k // a∈gramIntrinsicCoreAttachmentPortsAt p.reflected u} ≃
      {a : GramSampleEndpoint k // a∈gramIntrinsicCoreAttachmentPortsAt p
        (gramIntrinsicCoreVertexReflectionEquiv p u)} where
  toFun a := ⟨gramSampleEndpointReflection k a.val,
    (gramIntrinsicCoreAttachmentPortsAt_reflected_mem p W u a.val).mp a.property⟩
  invFun a := ⟨(gramSampleEndpointReflection k).symm a.val,
    (gramIntrinsicCoreAttachmentPortsAt_reflected_mem p W u _).mpr
      (by simpa only [Equiv.apply_symm_apply] using a.property)⟩
  left_inv a := by apply Subtype.ext;exact (gramSampleEndpointReflection k).symm_apply_apply a.val
  right_inv a := by apply Subtype.ext;exact (gramSampleEndpointReflection k).apply_symm_apply a.val

noncomputable def gramIntrinsicTaggedCorePortReflectionEquiv {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) :
    GramIntrinsicTaggedCorePort p.reflected ≃ GramIntrinsicTaggedCorePort p :=
  Equiv.sigmaCongr (gramIntrinsicCoreAttachmentReflectionEquiv p)
    (fun u => gramIntrinsicCorePortFiberReflectionEquiv p W u.val)

@[simp] theorem gramIntrinsicTaggedCorePortReflectionEquiv_original {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) 
    (z : GramIntrinsicTaggedCorePort p.reflected) :
    gramIntrinsicTaggedCorePort_original (gramIntrinsicTaggedCorePortReflectionEquiv p W z)=
      gramSampleEndpointReflection k (gramIntrinsicTaggedCorePort_original z) := rfl

theorem gramIntrinsicTaggedCorePort_card_reflected {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) :
    Nat.card (GramIntrinsicTaggedCorePort p.reflected)=
      Nat.card (GramIntrinsicTaggedCorePort p) :=
  Nat.card_congr (gramIntrinsicTaggedCorePortReflectionEquiv p W)

theorem gramIntrinsicTaggedCorePortReflectionEquiv_symm_original {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePort_original
      ((gramIntrinsicTaggedCorePortReflectionEquiv p W).symm z)=
      gramSampleEndpointReflection k (gramIntrinsicTaggedCorePort_original z) := by
  have h := gramIntrinsicTaggedCorePortReflectionEquiv_original p W
    ((gramIntrinsicTaggedCorePortReflectionEquiv p W).symm z)
  rw [Equiv.apply_symm_apply] at h
  have hh := congrArg (gramSampleEndpointReflection k) h
  rw [gramSampleEndpointReflection_twice] at hh
  exact hh.symm

/-- A source-side original mark becomes a target-side original mark.
The side is computed from the actual tag, not supplied as record data. -/
theorem gramIntrinsicTaggedCorePortReflection_source_is_target {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (z : GramIntrinsicTaggedCorePort p)
    (hs : (gramIntrinsicTaggedCorePort_original z).2=0) :
    (gramIntrinsicTaggedCorePort_original
      ((gramIntrinsicTaggedCorePortReflectionEquiv p W).symm z)).2=1 := by
  rw [gramIntrinsicTaggedCorePortReflectionEquiv_symm_original]
  change Fin.rev (gramIntrinsicTaggedCorePort_original z).2=1
  rw [hs]
  rfl

/-- The reflection is an actual enriched mark transport with its literal
edge-and-side endpoint map. -/
noncomputable def gramReflectedCoreMarkTransport {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) :
    GramCoreMarkTransport p.reflected p (gramSampleEndpointReflection k).toEmbedding where
  core := gramIntrinsicCoreGraphReflectionIso p
  attachments := gramIntrinsicCoreAttachmentReflectionEquiv p
  tagged := gramIntrinsicTaggedCorePortReflectionEquiv p W
  original := gramIntrinsicTaggedCorePortReflectionEquiv_original p W

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `reflected_segments` -/

section

/-! # True physical segments under actual whole-trace reflection

The actual core graph reflection and enriched attachment iff transport
the original physical segment quotient, all true fiber lengths and each
literal tagged original incidence. No independently supplied labels.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k)
local notation "new" => p.reflected
local notation "f" => gramIntrinsicCoreGraphReflectionIso p
local notation "Mn" => (fun x : GramIntrinsicCoreVertex new=>x∈gramIntrinsicCoreAttachments new)
local notation "Mo" => (fun x : GramIntrinsicCoreVertex p=>x∈gramIntrinsicCoreAttachments p)

noncomputable def gramIntrinsicCoreSegmentReflectionEquiv :
    GramIntrinsicCoreSegmentClass new ≃ GramIntrinsicCoreSegmentClass p :=
  (gramIntrinsicCorePhysicalSegmentEquiv new).symm.trans
    ((graphMarkedEdgeSegmentIso f Mn Mo (gramIntrinsicCoreAttachments_reflected_mem p)).trans
      (gramIntrinsicCorePhysicalSegmentEquiv p))

theorem gramIntrinsicCoreSegmentReflectionEquiv_at_edge (a : GramIntrinsicCorePhysicalEdge new) :
    gramIntrinsicCoreSegmentReflectionEquiv p (gramIntrinsicCorePhysicalEdgeSegment new a)=
      gramIntrinsicCorePhysicalEdgeSegment p ((f).mapEdgeSet a) := by
  have hx : (gramIntrinsicCorePhysicalSegmentEquiv new).symm
      (gramIntrinsicCorePhysicalEdgeSegment new a)=Quotient.mk _ a := by
    apply (gramIntrinsicCorePhysicalSegmentEquiv new).injective
    rw [Equiv.apply_symm_apply,gramIntrinsicCorePhysicalSegmentEquiv_mk]
  change (gramIntrinsicCorePhysicalSegmentEquiv p)
    (graphMarkedEdgeSegmentIso f Mn Mo (gramIntrinsicCoreAttachments_reflected_mem p)
      ((gramIntrinsicCorePhysicalSegmentEquiv new).symm
        (gramIntrinsicCorePhysicalEdgeSegment new a)))=_
  rw [hx]
  rfl

noncomputable def gramIntrinsicSegmentPhysicalEdgeReflectionEquiv
    (C : GramIntrinsicCoreSegmentClass new) :
    GramIntrinsicSegmentPhysicalEdge new C ≃
      GramIntrinsicSegmentPhysicalEdge p (gramIntrinsicCoreSegmentReflectionEquiv p C) :=
  Equiv.subtypeEquiv (f).mapEdgeSet (fun a=>by
    rw [←gramIntrinsicCoreSegmentReflectionEquiv_at_edge p a]
    exact (gramIntrinsicCoreSegmentReflectionEquiv p).injective.eq_iff.symm)

theorem gramIntrinsicSegmentPhysicalEdge_card_reflected (C : GramIntrinsicCoreSegmentClass new) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge new C)=
      Nat.card (GramIntrinsicSegmentPhysicalEdge p (gramIntrinsicCoreSegmentReflectionEquiv p C)) :=
  Nat.card_congr (gramIntrinsicSegmentPhysicalEdgeReflectionEquiv p C)

theorem gramIntrinsicSegmentStripLength_reflected (C : GramIntrinsicCoreSegmentClass new) :
    gramIntrinsicSegmentStripLength new C=
      gramIntrinsicSegmentStripLength p (gramIntrinsicCoreSegmentReflectionEquiv p C) := by
  apply GramCanonicalStripLength.decode_injective
  rw [gramIntrinsicSegmentStripLength_decode,gramIntrinsicSegmentStripLength_decode]
  exact gramIntrinsicSegmentPhysicalEdge_card_reflected p C

variable (W : GramPatternPairing p)
local notation "T" => gramIntrinsicTaggedCorePortReflectionEquiv p W

theorem gramIntrinsicTaggedCorePortPhysicalEdge_reflected (z : GramIntrinsicTaggedCorePort new) :
    (f).mapEdgeSet (gramIntrinsicTaggedCorePortPhysicalEdge new z)=
      gramIntrinsicTaggedCorePortPhysicalEdge p (T z) := by
  apply Subtype.ext
  apply Sym2.map.injective (Subtype.val_injective :
    Function.Injective (Subtype.val : GramIntrinsicCoreVertex p→ GramIntrinsicDamagedVertex p))
  change Sym2.map (fun x : GramIntrinsicCoreVertex new=>
      (gramIntrinsicCoreVertexReflectionEquiv p x).val)
      (gramIntrinsicTaggedCorePortPhysicalEdge new z).val=
    Sym2.map Subtype.val (gramIntrinsicTaggedCorePortPhysicalEdge p (T z)).val
  rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient,gramIntrinsicTaggedCorePortReflectionEquiv_original]
  have h := congrArg (Sym2.map (gramIntrinsicDamagedVertexReflectionEquiv p))
    (gramIntrinsicTaggedCorePortPhysicalEdge_ambient new z)
  rw [Sym2.map_map,gramIntrinsicEndpointEdge_reflected p W] at h
  exact h

theorem gramIntrinsicTaggedCorePort_segment_reflected (z : GramIntrinsicTaggedCorePort new) :
    gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p (T z))=
      gramIntrinsicCoreSegmentReflectionEquiv p
        (gramIntrinsicCoreBoundarySegmentProjection new (gramIntrinsicTaggedCorePortBoundary new z)) := by
  rw [←gramIntrinsicTaggedCorePortPhysicalEdge_segment,
    ←gramIntrinsicTaggedCorePortPhysicalEdge_segment,
    gramIntrinsicCoreSegmentReflectionEquiv_at_edge,gramIntrinsicTaggedCorePortPhysicalEdge_reflected p W]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
