import graph.offdiag.gram.clean.reader_pivot_identification
import graph.offdiag.gram.tagged.last_state_ext
import graph.offdiag.gram.intrinsic.cyclic_segment_metadata
import graph.offdiag.gram.core.path_segment_status
import graph.offdiag.gram.clean.last_reader_unit_identification

/-!
# Last

This module collects the following parts, each in its own section:

- `last_reader_tags`: All genuine attachment tags of the independent clean reader
- `last_reader_length`: The genuine independent clean reader extends its active segment
- `last_reader_segment_metadata`: Every actual tag of a clean reader retains its true segment metadata
- `last_state_roundtrip`: Full actual tagged-state recovery by the clean primitive
- `last_reader_lower_raw`: Actual lower-word recovery from a genuine clean reader output
- `last_reader_lower_state`: Recovery of the complete proper lower last-tagged state
- `last_state_reader`: The actual clean reader as a function of the proper lower state
-/

/-! ## `last_reader_tags` -/

section

/-! # All genuine attachment tags of the independent clean reader

The whole actual tag set is transported, including duplicate S/B tags.
The distinguished active tag becomes the actual output last tag; other
labels use the same computed attachment-dependent map and cyclic chart.
-/

open scoped Classical
set_option quotPrecheck false
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanReaderTagsQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanReaderTagsCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))
local notation "a" => (Subtype.mk (gramIntrinsicTaggedCorePort_original z) hc :
  GramCleanIncidencePort (gramMinimalPattern W))
local notation "B" => gramCleanIncidencePortBlock (gramMinimalPattern W) a
local notation "S" => gramSampleEndpointClass (gramMinimalPattern W) (a).val
local notation "A" => gramCleanIncidencePortBoundary (gramMinimalPattern W) a
local notation "Q" => gramCorePathInsertedPattern p W B S A π
local notation "U" => gramCorePathInsertedPairing p W B S A π
local notation "T" => gramCorePathTaggedPortEquiv p W B S A π
  (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S))
local notation "i" => (gramIntrinsicTaggedCorePort_original (T z)).1
local notation "r" => gramSingletonRotation i
local notation "E" => gramIntrinsicTaggedCorePortCyclicEquiv Q U r (gramSingletonRotation_next i)
local notation "X" => gramCanonicalCleanLastReader p W z hfull hc π

noncomputable def gramCanonicalCleanLastReaderTaggedPortEquiv :
    GramIntrinsicTaggedCorePort (gramMinimalPattern W) ≃ GramIntrinsicTaggedCorePort (X).1.1 :=
  (T).trans (E).symm

@[simp] theorem gramCanonicalCleanLastReaderTaggedPortEquiv_root :
    gramCanonicalCleanLastReaderTaggedPortEquiv p W z hfull hc π z=(X).2.val := rfl

/-- The literal endpoint map keeps the attachment-dependent split and
then applies only the reader's computed cyclic normalization. -/
theorem gramCanonicalCleanLastReaderTaggedPortEquiv_original
    (w : GramIntrinsicTaggedCorePort (gramMinimalPattern W)) :
    gramIntrinsicTaggedCorePort_original
      (gramCanonicalCleanLastReaderTaggedPortEquiv p W z hfull hc π w)=
      (gramSampleEndpointCyclicEquiv r).symm
        (gramCorePathPortImage p W B S A π (gramIntrinsicTaggedCorePort_attachment w).val
          (gramIntrinsicTaggedCorePort_original w)) := by
  apply (gramSampleEndpointCyclicEquiv r).injective
  have h:=gramIntrinsicTaggedCorePortCyclicEquiv_original Q U r
    (gramSingletonRotation_next i) ((E).symm (T w))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm.trans ((gramCorePathTaggedPortEquiv_original p W B S A π
    (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S)) w).trans
      ((gramSampleEndpointCyclicEquiv r).apply_symm_apply _).symm)

@[simp] theorem gramCanonicalCleanLastReaderTaggedPortEquiv_side
    (w : GramIntrinsicTaggedCorePort (gramMinimalPattern W)) :
    (gramIntrinsicTaggedCorePort_original
      (gramCanonicalCleanLastReaderTaggedPortEquiv p W z hfull hc π w)).2=
        (gramIntrinsicTaggedCorePort_original w).2 := by
  change (gramIntrinsicTaggedCorePort_original ((E).symm (T w))).2=_
  exact (gramIntrinsicTaggedCorePortCyclicEquiv_symm_side Q U r
    (gramSingletonRotation_next i) (T w)).trans
      (gramCorePathTaggedPortEquiv_side p W B S A π
        (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S)) w)

@[simp] theorem gramCanonicalCleanLastReaderTaggedPortEquiv_kind
    (w : GramIntrinsicTaggedCorePort (gramMinimalPattern W)) :
    gramIntrinsicTaggedCorePortKind
      (gramCanonicalCleanLastReaderTaggedPortEquiv p W z hfull hc π w)=
        gramIntrinsicTaggedCorePortKind w := by
  change gramIntrinsicTaggedCorePortKind ((E).symm (T w))=_
  exact (gramIntrinsicTaggedCorePortCyclicEquiv_symm_kind Q U r
    (gramSingletonRotation_next i) (T w)).trans
      (gramCorePathTaggedPortEquiv_kind p W B S A π
        (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S)) w)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_reader_length` -/

section

/-! # The genuine independent clean reader extends its active segment

The original root incidence is the actual selected old physical edge.
True segment transport, the exact +2 fiber ledger and actual cyclic
normalization give the active-root length formula without a chart premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section CorePath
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
local notation "T" => gramCorePathTaggedPortEquiv p W B S A π hBc hSc

include π in
theorem gramCorePathTaggedPortPhysicalEdge_selected (z : GramIntrinsicTaggedCorePort old)
    (hz : A.Selected (gramIntrinsicTaggedCorePort_original z)) :
    gramIntrinsicTaggedCorePortPhysicalEdge old z=
      (Subtype.mk s(oldB,oldS) hab : GramIntrinsicCorePhysicalEdge old) := by
  apply Subtype.ext
  apply Sym2.map.injective (Subtype.val_injective :
    Function.Injective (Subtype.val : GramIntrinsicCoreVertex old→ GramIntrinsicDamagedVertex old))
  rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient]
  change gramIntrinsicEndpointEdge old (gramIntrinsicTaggedCorePort_original z)=
    s((Sum.inr (Sum.inl B) : GramIntrinsicDamagedVertex old),Sum.inl S)
  unfold gramIntrinsicEndpointEdge
  rw [A.selected_class _ hz,gramCorePathSelectedEndpoint_block p W B S A _ hz]
  exact Sym2.eq_swap

theorem gramCorePathTaggedPort_selected_length (z : GramIntrinsicTaggedCorePort old)
    (hz : A.Selected (gramIntrinsicTaggedCorePort_original z)) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge new
      (gramIntrinsicCoreBoundarySegmentProjection new (gramIntrinsicTaggedCorePortBoundary new (T z))))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge old
        (gramIntrinsicCoreBoundarySegmentProjection old (gramIntrinsicTaggedCorePortBoundary old z)))+2 := by
  have hs : gramIntrinsicCoreBoundarySegmentProjection old (gramIntrinsicTaggedCorePortBoundary old z)=
      gramIntrinsicCorePhysicalEdgeSegment old
        (Subtype.mk s(oldB,oldS) hab : GramIntrinsicCorePhysicalEdge old):=by
    rw [←gramIntrinsicTaggedCorePortPhysicalEdge_segment,
      gramCorePathTaggedPortPhysicalEdge_selected p W B S A π hBc hSc z hz]
  rw [gramCorePathTaggedPort_segment,hs]
  exact gramCorePathSegmentPhysicalEdge_card_selected p W B S A π hBc hSc

end CorePath

section Reader
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))
local notation "a" => (Subtype.mk (gramIntrinsicTaggedCorePort_original z) hc :
  GramCleanIncidencePort (gramMinimalPattern W))
local notation "B" => gramCleanIncidencePortBlock (gramMinimalPattern W) a
local notation "S" => gramSampleEndpointClass (gramMinimalPattern W) (Subtype.val a)
local notation "A" => gramCleanIncidencePortBoundary (gramMinimalPattern W) a
local notation "Q" => gramCorePathInsertedPattern p W B S A π
local notation "U" => gramCorePathInsertedPairing p W B S A π
local notation "T" => gramCorePathTaggedPortEquiv p W B S A π
  (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S))
local notation "i" => Prod.fst (gramIntrinsicTaggedCorePort_original (T z))
local notation "r" => gramSingletonRotation i
local notation "E" => gramIntrinsicTaggedCorePortCyclicEquiv Q U r (gramSingletonRotation_next i)
local notation "X" => gramCanonicalCleanLastReader p W z hfull hc π

theorem gramCanonicalCleanLastReader_root_length :
    Nat.card (GramIntrinsicSegmentPhysicalEdge (X).1.1
      (gramIntrinsicCoreBoundarySegmentProjection (X).1.1
        (gramIntrinsicTaggedCorePortBoundary (X).1.1 (X).2.val)))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge (gramMinimalPattern W)
        (gramIntrinsicCoreBoundarySegmentProjection (gramMinimalPattern W)
          (gramIntrinsicTaggedCorePortBoundary (gramMinimalPattern W) z)))+2 := by
  have hseg:=gramIntrinsicTaggedCorePort_segment_cyclic Q r (gramSingletonRotation_next i) U
    ((E).symm (T z))
  rw [Equiv.apply_symm_apply] at hseg
  have hlen:=gramIntrinsicSegmentPhysicalEdge_card_cyclic Q r (gramSingletonRotation_next i)
    (gramIntrinsicCoreBoundarySegmentProjection ((Q).cyclicReindex r)
      (gramIntrinsicTaggedCorePortBoundary ((Q).cyclicReindex r) ((E).symm (T z))))
  rw [←hseg] at hlen
  have hpath:=gramCorePathTaggedPort_selected_length p W B S A π
    (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S)) z
    ((A).cover _ (gramCleanIncidencePortBlock_mem _ a) rfl)
  exact hlen.trans hpath

theorem gramCanonicalCleanLastReader_root_long
    (hl : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge (gramMinimalPattern W)
      (gramIntrinsicCoreBoundarySegmentProjection (gramMinimalPattern W)
        (gramIntrinsicTaggedCorePortBoundary (gramMinimalPattern W) z)))) :
    4 < Nat.card (GramIntrinsicSegmentPhysicalEdge (X).1.1
      (gramIntrinsicCoreBoundarySegmentProjection (X).1.1
        (gramIntrinsicTaggedCorePortBoundary (X).1.1 (X).2.val))) := by
  rw [gramCanonicalCleanLastReader_root_length]
  omega

end Reader
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_reader_segment_metadata` -/

section

/-! # Every actual tag of a clean reader retains its true segment metadata

The selected physical component gains exactly two incidences. Every
other genuine component keeps its exact length and clean/dirty kind.
Coincident attachment tags are all transported by the original tag map.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))
local notation "a" => (Subtype.mk (gramIntrinsicTaggedCorePort_original z) hc :
  GramCleanIncidencePort (gramMinimalPattern W))
local notation "B" => gramCleanIncidencePortBlock (gramMinimalPattern W) a
local notation "S" => gramSampleEndpointClass (gramMinimalPattern W) (Subtype.val a)
local notation "A" => gramCleanIncidencePortBoundary (gramMinimalPattern W) a
local notation "Q" => gramCorePathInsertedPattern p W B S A π
local notation "U" => gramCorePathInsertedPairing p W B S A π
local notation "T" => gramCorePathTaggedPortEquiv p W B S A π
  (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S))
local notation "i" => Prod.fst (gramIntrinsicTaggedCorePort_original (T z))
local notation "r" => gramSingletonRotation i
local notation "E" => gramIntrinsicTaggedCorePortCyclicEquiv Q U r (gramSingletonRotation_next i)
local notation "Cyc" => gramIntrinsicCoreSegmentCyclicEquiv Q r (gramSingletonRotation_next i)
local notation "Path" => gramCorePathSegmentEquiv p W B S A π
  (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S))
local notation "X" => gramCanonicalCleanLastReader p W z hfull hc π

noncomputable def gramCanonicalCleanLastReaderSegmentEquiv :
    GramIntrinsicCoreSegmentClass (gramMinimalPattern W) ≃ GramIntrinsicCoreSegmentClass (X).1.1:=
  (Path).trans (Cyc).symm

theorem gramCanonicalCleanLastReaderTaggedPort_segment
    (w : GramIntrinsicTaggedCorePort (gramMinimalPattern W)) :
    gramIntrinsicTaggedCorePortSegment (X).1.1
      (gramCanonicalCleanLastReaderTaggedPortEquiv p W z hfull hc π w)=
      gramCanonicalCleanLastReaderSegmentEquiv p W z hfull hc π
        (gramIntrinsicTaggedCorePortSegment (gramMinimalPattern W) w):=by
  apply (Cyc).injective
  change Cyc (gramIntrinsicTaggedCorePortSegment (X).1.1 ((E).symm (T w)))=
    Cyc ((Cyc).symm (Path (gramIntrinsicTaggedCorePortSegment (gramMinimalPattern W) w)))
  rw [Equiv.apply_symm_apply]
  have h:=gramIntrinsicTaggedCorePort_segment_cyclic Q r (gramSingletonRotation_next i) U
    ((E).symm (T w))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm.trans (gramCorePathTaggedPort_segment p W B S A π
    (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S)) w)

theorem gramCanonicalCleanLastReaderTaggedPort_length
    (w : GramIntrinsicTaggedCorePort (gramMinimalPattern W)) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge (X).1.1
      (gramIntrinsicTaggedCorePortSegment (X).1.1
        (gramCanonicalCleanLastReaderTaggedPortEquiv p W z hfull hc π w)))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge (gramMinimalPattern W)
        (gramIntrinsicTaggedCorePortSegment (gramMinimalPattern W) w))+
        if gramIntrinsicTaggedCorePortSegment (gramMinimalPattern W) z=
          gramIntrinsicTaggedCorePortSegment (gramMinimalPattern W) w then 2 else 0:=by
  have hseg:=gramIntrinsicTaggedCorePort_segment_cyclic Q r (gramSingletonRotation_next i) U
    ((E).symm (T w))
  rw [Equiv.apply_symm_apply] at hseg
  have hlen:=gramIntrinsicSegmentPhysicalEdge_card_cyclic Q r (gramSingletonRotation_next i)
    (gramIntrinsicTaggedCorePortSegment ((Q).cyclicReindex r) ((E).symm (T w)))
  have hlen' : Nat.card (GramIntrinsicSegmentPhysicalEdge ((Q).cyclicReindex r)
      (gramIntrinsicTaggedCorePortSegment ((Q).cyclicReindex r) ((E).symm (T w))))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge Q (gramIntrinsicTaggedCorePortSegment Q (T w))):=
    hlen.trans (congrArg (fun C=>Nat.card (GramIntrinsicSegmentPhysicalEdge Q C)) hseg.symm)
  have hphys:=gramCorePathTaggedPortPhysicalEdge_selected p W B S A π
    (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S)) z
    ((A).cover _ (gramCleanIncidencePortBlock_mem _ a) rfl)
  have hp:=gramCorePathSegmentPhysicalEdge_card p W B S A π
    (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S))
    (gramIntrinsicTaggedCorePortSegment (gramMinimalPattern W) w)
  rw [←hphys,gramIntrinsicTaggedCorePortPhysicalEdge_segment] at hp
  exact hlen'.trans ((congrArg (fun C=>Nat.card (GramIntrinsicSegmentPhysicalEdge Q C))
    (gramCorePathTaggedPort_segment p W B S A π
      (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S)) w)).trans hp)

theorem gramCanonicalCleanLastReaderTaggedPort_dirty_iff
    (w : GramIntrinsicTaggedCorePort (gramMinimalPattern W)) :
    (gramIntrinsicTaggedCorePort_original
      (gramCanonicalCleanLastReaderTaggedPortEquiv p W z hfull hc π w)).1∈
      gramIntrinsicDirtyOriginalEdges (X).1.1 ↔
    (gramIntrinsicTaggedCorePort_original w).1∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W):=by
  have h:=gramIntrinsicTaggedCorePort_dirty_cyclic_iff Q U r (gramSingletonRotation_next i)
    ((E).symm (T w))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm.trans (gramCorePathTaggedPort_dirty_iff p W B S A π
    (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S)) w)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_state_roundtrip` -/

section

/-! # Full actual tagged-state recovery by the clean primitive

The one-step reader recovers the proper minimum, original raw pairing,
and actual distinguished last tag. Endpoint side and S/B attachment kind
are retained through the genuine attachment-dependent maps. This is a
one-step inverse from a real long-strip pivot, not a global family codec.
-/

open scoped Classical
set_option quotPrecheck false
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanLastStateQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanLastStateCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))
local notation "a" => (Subtype.mk (gramIntrinsicTaggedCorePort_original z) hc :
  GramCleanIncidencePort (gramMinimalPattern W))
local notation "B" => gramCleanIncidencePortBlock (gramMinimalPattern W) a
local notation "S" => gramSampleEndpointClass (gramMinimalPattern W) (a).val
local notation "A" => gramCleanIncidencePortBoundary (gramMinimalPattern W) a
local notation "Q" => gramCorePathInsertedPattern p W B S A π
local notation "U" => gramCorePathInsertedPairing p W B S A π
local notation "hBc" => hfull (Sum.inr (Sum.inl B))
local notation "hSc" => hfull (Sum.inl S)
local notation "zn" => gramCorePathTaggedPortEquiv p W B S A π hBc hSc z
local notation "i" => (gramIntrinsicTaggedCorePort_original zn).1
local notation "r" => gramSingletonRotation i

@[simp] theorem gramCanonicalCleanLastReader_side :
    (gramIntrinsicTaggedCorePort_original
      (gramCanonicalCleanLastReader p W z hfull hc π).2.val).2=
        (gramIntrinsicTaggedCorePort_original z).2 := by
  change (gramIntrinsicTaggedCorePort_original
    ((gramIntrinsicTaggedCorePortCyclicEquiv Q U r (gramSingletonRotation_next i)).symm zn)).2=_
  rw [gramIntrinsicTaggedCorePortCyclicEquiv_symm_side,gramCorePathTaggedPortEquiv_side]

@[simp] theorem gramCanonicalCleanLastReader_kind :
    gramIntrinsicTaggedCorePortKind (gramCanonicalCleanLastReader p W z hfull hc π).2.val=
      gramIntrinsicTaggedCorePortKind z := by
  change gramIntrinsicTaggedCorePortKind
    ((gramIntrinsicTaggedCorePortCyclicEquiv Q U r (gramSingletonRotation_next i)).symm zn)=_
  rw [gramIntrinsicTaggedCorePortCyclicEquiv_symm_kind,gramCorePathTaggedPortEquiv_kind]
end

namespace GramSafeUnitErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hnb : (gramIntrinsicDamagedGraph p).neighborFinset (Sum.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
  (hr : retainedSample L p W hmin B N hne X hnb hN A∉gramActiveSamples p (gramIntrinsicCleanBlockEdges p B))
local notation "OB" => oldBlock L p W hmin B N hne X hnb hN A hr
local notation "OS" => (retainedPair L p W hmin B N hne X hnb hN A).sampleClass
local notation "V" => gramCorePathRestrictedOldEnvelopePairing L p W N hN
local notation "Q" => gramCorePathRestrictedOldEnvelope L p
local notation "D" => oldBoundary L p W hmin B N hne X hnb hN A hr
local notation "πc" => gramCorePathFreshPermutation L p W N hN X A
variable (hBc : GramIntrinsicBridgeCore (gramCorePathRestrictedOldPattern L p W N hN)
    (Sum.inr (Sum.inl (oldBlock L p W hmin B N hne X hnb hN A hr))))
  (hSc : GramIntrinsicBridgeCore (gramCorePathRestrictedOldPattern L p W N hN)
    (Sum.inl (retainedPair L p W hmin B N hne X hnb hN A).sampleClass))
  (z : GramIntrinsicTaggedCorePort (gramCorePathRestrictedOldPattern L p W N hN))

include hBc hSc in
theorem forwardTaggedPort_side :
    (gramIntrinsicTaggedCorePort_original
      (forwardTaggedPortEquiv L p W hmin B N hne X hnb hN A hr hBc hSc z)).2=
        (gramIntrinsicTaggedCorePort_original z).2 :=
  (congrArg Prod.snd (forwardTaggedPort_original L p W hmin B N hne X hnb hN A hr hBc hSc z)).trans
    (gramCorePathPortImage_side Q V OB OS D πc (gramIntrinsicTaggedCorePort_attachment z).val
      (gramIntrinsicTaggedCorePort_original z))

include hBc hSc in
theorem forwardTaggedPort_kind :
    gramIntrinsicTaggedCorePortKind
      (forwardTaggedPortEquiv L p W hmin B N hne X hnb hN A hr hBc hSc z)=
        gramIntrinsicTaggedCorePortKind z := by
  change gramIntrinsicTaggedCorePortKind
    (GramSafePatternEq.taggedPortEquiv (forwardPattern_eq L p W hmin B N hne X hnb hN A hr)
      (gramCorePathTaggedPortEquiv Q V OB OS D πc hBc hSc z))=_
  exact (gramSafePatternEq_taggedPort_kind _ _).trans
    (gramCorePathTaggedPortEquiv_kind Q V OB OS D πc hBc hSc z)
end GramSafeUnitErasure

namespace GramCleanLongStripPivot
variable {n : ℕ} {p : GramWickPattern ((n+1)+2)} {C : GramIntrinsicCoreSegmentClass p}
  (P : GramCleanLongStripPivot p C) (W : GramPatternPairing p)
  (hmin : gramMinimalPattern W=p)
  (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
  (R : GramCyclicUnitChart p P.N P.X)

local notation "Lr" => R.layout
local notation "qr" => R.rotatedPattern
local notation "Vr" => R.rotatedPairing W
local notation "hmr" => R.rotatedPairing_minimal W hmin
local notation "Br" => R.rotatedOther P.B
local notation "Nr" => R.rotatedBlock
local notation "hnr" => R.rotatedOther_ne P.B P.block_ne
local notation "Xr" => R.rotatedSample
local notation "hnbr" => R.rotatedNeighbors P.B P.full_neighbors
local notation "hNr" => R.edges_eq
local notation "Ar" => R.boundary
local notation "hrr" => P.retained_inactive_at W hmin R
local notation "hfr" => P.erased_all_core_at W hmin R hfull
local notation "Or" => P.oldBlock_at W hmin R
local notation "Sr" => (GramSafeUnitErasure.retainedPair Lr qr Vr hmr Br Nr hnr Xr hnbr hNr Ar).sampleClass
local notation "hBcr" => hfr (Sum.inr (Sum.inl Or))
local notation "hScr" => hfr (Sum.inl Sr)
local notation "Fr" => GramSafeUnitErasure.forwardTaggedPortEquiv Lr qr Vr hmr Br Nr hnr Xr hnbr hNr Ar hrr hBcr hScr

@[simp] theorem taggedPortEquiv_at_side
    (z : GramIntrinsicTaggedCorePort ((R).erasedPattern W)) :
    (gramIntrinsicTaggedCorePort_original (P.taggedPortEquiv_at W hmin hfull R z)).2=
      (gramIntrinsicTaggedCorePort_original z).2 := by
  change (gramIntrinsicTaggedCorePort_original
    (gramIntrinsicTaggedCorePortCyclicEquiv p W R.rotation
      (gramSingletonRotation_next R.retained) (Fr z))).2=_
  exact (congrArg Prod.snd (gramIntrinsicTaggedCorePortCyclicEquiv_original p W R.rotation
    (gramSingletonRotation_next R.retained) (Fr z))).trans
      (GramSafeUnitErasure.forwardTaggedPort_side Lr qr Vr hmr Br Nr hnr Xr hnbr hNr Ar hrr hBcr hScr z)

@[simp] theorem taggedPortEquiv_at_kind
    (z : GramIntrinsicTaggedCorePort ((R).erasedPattern W)) :
    gramIntrinsicTaggedCorePortKind (P.taggedPortEquiv_at W hmin hfull R z)=
      gramIntrinsicTaggedCorePortKind z := by
  change gramIntrinsicTaggedCorePortKind
    (gramIntrinsicTaggedCorePortCyclicEquiv p W R.rotation
      (gramSingletonRotation_next R.retained) (Fr z))=_
  exact (gramIntrinsicTaggedCorePortCyclicEquiv_kind p W R.rotation
    (gramSingletonRotation_next R.retained) (Fr z)).trans
      (GramSafeUnitErasure.forwardTaggedPort_kind Lr qr Vr hmr Br Nr hnr Xr hnbr hNr Ar hrr hBcr hScr z)

variable (z : GramIntrinsicTaggedCorePort p)
  (hz : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCleanBlockEdges p P.N ∨
    gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z)=P.X)
local notation "Rc" => P.rootChart W hmin hfull z hz
local notation "y" => (P.taggedPortEquiv_at W hmin hfull Rc).symm z
local notation "hf" => P.erased_all_core_at W hmin Rc hfull
local notation "hc" => (P.lastRootPort W hmin hfull z hz).property

/-- A genuine long clean boundary step is reversed as an entire actual
last-rooted tagged minimum; raw mates alone are not the claimed output. -/
theorem last_root_state_roundtrip
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last (n+2)) :
    gramCanonicalCleanLastReader ((Rc).erasedPattern W) ((Rc).erasedPairing W)
        y hf hc ((Rc).permutation W)=
      (⟨(⟨p,W,hmin⟩ : GramMinimalConfiguration ((n+1)+2)),⟨z,hzlast⟩⟩ :
        GramActualTaggedLastRootConfiguration (n+2)) := by
  apply gramActualTaggedLastRootConfiguration_ext
  · exact (P.last_root_raw_roundtrip W hmin hfull z hz hzlast).symm
  · have hmap : (gramIntrinsicTaggedCorePort_original z).2=
        (gramIntrinsicTaggedCorePort_original y).2 :=
      (congrArg (fun t=>(gramIntrinsicTaggedCorePort_original t).2)
        ((P.taggedPortEquiv_at W hmin hfull Rc).apply_symm_apply z)).symm.trans
          (P.taggedPortEquiv_at_side W hmin hfull Rc y)
    exact (gramCanonicalCleanLastReader_side ((Rc).erasedPattern W) ((Rc).erasedPairing W)
      y hf hc ((Rc).permutation W)).trans hmap.symm
  · have hmap : gramIntrinsicTaggedCorePortKind z=gramIntrinsicTaggedCorePortKind y :=
      (congrArg gramIntrinsicTaggedCorePortKind
        ((P.taggedPortEquiv_at W hmin hfull Rc).apply_symm_apply z)).symm.trans
          (P.taggedPortEquiv_at_kind W hmin hfull Rc y)
    exact (gramCanonicalCleanLastReader_kind ((Rc).erasedPattern W) ((Rc).erasedPairing W)
      y hf hc ((Rc).permutation W)).trans hmap.symm

end GramCleanLongStripPivot
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_reader_lower_raw` -/

section

/-! # Actual lower-word recovery from a genuine clean reader output

The real boundary pivot identifies the computed inserted unit and fresh
sample. Its actual root chart then restricts to the original lower raw
mate word. The pivot, chart and equalities are proof data, rather than
extra symbols in the independent orientation record.
-/

open scoped Classical
set_option quotPrecheck false
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanLowerRawQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanLowerRawCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))

private theorem cleanReaderChart_restrict_raw_of_eq
    (N0 : GramIntrinsicCleanBlocks (gramCanonicalCleanLastReader p W z hfull hc π).1.1)
    (S0 : Quotient (gramCanonicalCleanLastReader p W z hfull hc π).1.1.sample)
    (R : GramCyclicUnitChart (gramCanonicalCleanLastReader p W z hfull hc π).1.1 N0 S0)
    (hN : N0=gramCanonicalCleanLastReaderUnit p W z hfull hc π)
    (hS : S0=gramCanonicalCleanLastReaderFreshSample p W z hfull hc π)
    (hretained : R.retained=(GramSafeUnitErasure.originalRootCounterpart
      (gramCanonicalCleanLastReader p W z hfull hc π).1.1 N0
      (gramCanonicalCleanLastReader p W z hfull hc π).2.val).1)
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    (R.erasedPairing (gramCanonicalCleanLastReader p W z hfull hc π).1.2.val).val=W.val := by
  subst N0
  subst S0
  exact gramCanonicalCleanLastReader_chart_restrict_raw p W z hfull hc π R hretained hzlast

variable
  {C : GramIntrinsicCoreSegmentClass (gramCanonicalCleanLastReader p W z hfull hc π).1.1}
  (P : GramCleanLongStripPivot (gramCanonicalCleanLastReader p W z hfull hc π).1.1 C)
local notation "X" => gramCanonicalCleanLastReader p W z hfull hc π

variable (hdata :
    (P.s=gramIntrinsicTaggedCorePort_attachment (gramCanonicalCleanLastReader p W z hfull hc π).2.val ∧
      (gramIntrinsicTaggedCorePort_original (gramCanonicalCleanLastReader p W z hfull hc π).2.val).1∈
        gramIntrinsicCleanBlockEdges (gramCanonicalCleanLastReader p W z hfull hc π).1.1 P.N ∧
      gramSampleEndpointClass (gramCanonicalCleanLastReader p W z hfull hc π).1.1
        (gramIntrinsicTaggedCorePort_original (gramCanonicalCleanLastReader p W z hfull hc π).2.val)=P.S) ∨
    (P.b=gramIntrinsicTaggedCorePort_attachment (gramCanonicalCleanLastReader p W z hfull hc π).2.val ∧
      (gramIntrinsicTaggedCorePort_original (gramCanonicalCleanLastReader p W z hfull hc π).2.val).1∈
        gramIntrinsicCleanBlockEdges (gramCanonicalCleanLastReader p W z hfull hc π).1.1 P.B ∧
      gramSampleEndpointClass (gramCanonicalCleanLastReader p W z hfull hc π).1.1
        (gramIntrinsicTaggedCorePort_original (gramCanonicalCleanLastReader p W z hfull hc π).2.val)=P.X))
include hdata

/-- These equalities follow from the actual boundary branch of the pivot,
rather than an output unit supplied to the independent reader. -/
theorem gramCanonicalCleanLastReader_pivot_unit_eq :
    P.N=gramCanonicalCleanLastReaderUnit p W z hfull hc π ∧
      P.X=gramCanonicalCleanLastReaderFreshSample p W z hfull hc π :=
  gramCanonicalCleanLastReader_unit_identification p W z hfull hc π
    (P.boundaryData (X).2.val hdata)

/-- The genuine pivot at the root satisfies the actual unit/fresh test. -/
theorem gramCanonicalCleanLastReader_pivot_root_test :
    (gramIntrinsicTaggedCorePort_original (X).2.val).1∈gramIntrinsicCleanBlockEdges (X).1.1 P.N ∨
      gramSampleEndpointClass (X).1.1 (gramIntrinsicTaggedCorePort_original (X).2.val)=P.X := by
  rcases hdata with ⟨_,hm,_⟩|⟨_,_,hs⟩
  · exact Or.inl hm
  · exact Or.inr hs

local notation "hf" => gramCanonicalCleanLastReader_all_core p W z hfull hc π
local notation "hz" => gramCanonicalCleanLastReader_pivot_root_test p W z hfull hc π P hdata
local notation "R" => P.rootChart (X).1.2.val (X).1.2.property hf (X).2.val hz

/-- Restricting the actual root chart of any genuine boundary pivot at a
reader output recovers every original lower mate. -/
theorem gramCanonicalCleanLastReader_pivot_restrict_raw
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    ((R).erasedPairing (X).1.2.val).val=W.val := by
  have hunit:=gramCanonicalCleanLastReader_pivot_unit_eq p W z hfull hc π P hdata
  exact cleanReaderChart_restrict_raw_of_eq p W z hfull hc π P.N P.X R hunit.1 hunit.2
    (P.rootChart_retained (X).1.2.val (X).1.2.property hf (X).2.val hz) hzlast

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_reader_lower_state` -/

section

/-! # Recovery of the complete proper lower last-tagged state

The writer's lower state is computed by the actual counterpart chart and
its attachment-dependent inverse tag. Genuine independent reader outputs
recover the entire original lower state, including endpoint side and
S/B tag kind; duplicate tags are not identified.
-/

open scoped Classical
set_option quotPrecheck false
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanLowerStateQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanLowerStateCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- Canonical actual lower minimum and its original last tag. -/
noncomputable def gramCleanReaderOldLastState {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
    (hz : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    GramActualTaggedLastRootConfiguration n :=
  ⟨⟨gramMinimalPattern W,gramMinimalPairing W,rfl⟩,⟨z,hz⟩⟩

namespace GramCleanLongStripPivot
section
variable {n : ℕ} {p : GramWickPattern ((n+1)+2)} {C : GramIntrinsicCoreSegmentClass p}
  (P : GramCleanLongStripPivot p C) (W : GramPatternPairing p)
  (hmin : gramMinimalPattern W=p)
  (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
  (z : GramIntrinsicTaggedCorePort p)
  (hz : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCleanBlockEdges p P.N ∨
    gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z)=P.X)
local notation "R" => P.rootChart W hmin hfull z hz
local notation "y" => (P.taggedPortEquiv_at W hmin hfull R).symm z

/-- A real boundary pivot computes this lower state; its raw word is
obtained by literal restriction, not retained as an oracle field. -/
noncomputable def lastRootLowerState : GramActualTaggedLastRootConfiguration n :=
  ⟨⟨(R).erasedPattern W,(R).erasedPairing W,rfl⟩,
    ⟨y,P.inverse_root_last W hmin hfull z hz⟩⟩

@[simp] theorem lastRootLowerState_raw :
    gramMinimalConfigurationRaw (P.lastRootLowerState W hmin hfull z hz).1=
      ((R).erasedPairing W).val := rfl

@[simp] theorem lastRootLowerState_side :
    (gramIntrinsicTaggedCorePort_original
      (P.lastRootLowerState W hmin hfull z hz).2.val).2=
        (gramIntrinsicTaggedCorePort_original z).2 := by
  have h : (gramIntrinsicTaggedCorePort_original z).2=
      (gramIntrinsicTaggedCorePort_original y).2 :=
    (congrArg (fun t => (gramIntrinsicTaggedCorePort_original t).2)
      ((P.taggedPortEquiv_at W hmin hfull R).apply_symm_apply z)).symm.trans
        (P.taggedPortEquiv_at_side W hmin hfull R y)
  exact h.symm

@[simp] theorem lastRootLowerState_kind :
    gramIntrinsicTaggedCorePortKind (P.lastRootLowerState W hmin hfull z hz).2.val=
      gramIntrinsicTaggedCorePortKind z := by
  have h : gramIntrinsicTaggedCorePortKind z=gramIntrinsicTaggedCorePortKind y :=
    (congrArg gramIntrinsicTaggedCorePortKind
      ((P.taggedPortEquiv_at W hmin hfull R).apply_symm_apply z)).symm.trans
        (P.taggedPortEquiv_at_kind W hmin hfull R y)
  exact h.symm

end
end GramCleanLongStripPivot

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))
  {C : GramIntrinsicCoreSegmentClass (gramCanonicalCleanLastReader p W z hfull hc π).1.1}
  (P : GramCleanLongStripPivot (gramCanonicalCleanLastReader p W z hfull hc π).1.1 C)
  (hdata :
    (P.s=gramIntrinsicTaggedCorePort_attachment (gramCanonicalCleanLastReader p W z hfull hc π).2.val ∧
      (gramIntrinsicTaggedCorePort_original (gramCanonicalCleanLastReader p W z hfull hc π).2.val).1∈
        gramIntrinsicCleanBlockEdges (gramCanonicalCleanLastReader p W z hfull hc π).1.1 P.N ∧
      gramSampleEndpointClass (gramCanonicalCleanLastReader p W z hfull hc π).1.1
        (gramIntrinsicTaggedCorePort_original (gramCanonicalCleanLastReader p W z hfull hc π).2.val)=P.S) ∨
    (P.b=gramIntrinsicTaggedCorePort_attachment (gramCanonicalCleanLastReader p W z hfull hc π).2.val ∧
      (gramIntrinsicTaggedCorePort_original (gramCanonicalCleanLastReader p W z hfull hc π).2.val).1∈
        gramIntrinsicCleanBlockEdges (gramCanonicalCleanLastReader p W z hfull hc π).1.1 P.B ∧
      gramSampleEndpointClass (gramCanonicalCleanLastReader p W z hfull hc π).1.1
        (gramIntrinsicTaggedCorePort_original (gramCanonicalCleanLastReader p W z hfull hc π).2.val)=P.X))
local notation "X" => gramCanonicalCleanLastReader p W z hfull hc π
local notation "hf" => gramCanonicalCleanLastReader_all_core p W z hfull hc π
local notation "hz" => gramCanonicalCleanLastReader_pivot_root_test p W z hfull hc π P hdata

/-- The actual boundary writer recovers the whole independent lower
last-rooted state, with no supplied lower generated-kernel equality. -/
theorem gramCanonicalCleanLastReader_pivot_lower_state
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    P.lastRootLowerState (X).1.2.val (X).1.2.property hf (X).2.val hz=
      gramCleanReaderOldLastState p W z hzlast := by
  apply gramActualTaggedLastRootConfiguration_ext
  · exact gramCanonicalCleanLastReader_pivot_restrict_raw p W z hfull hc π P hdata hzlast
  · exact (P.lastRootLowerState_side (X).1.2.val (X).1.2.property hf (X).2.val hz).trans
      (gramCanonicalCleanLastReader_side p W z hfull hc π)
  · exact (P.lastRootLowerState_kind (X).1.2.val (X).1.2.property hf (X).2.val hz).trans
      (gramCanonicalCleanLastReader_kind p W z hfull hc π)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_state_reader` -/

section

/-! # The actual clean reader as a function of the proper lower state

Only a genuine last-tagged minimum and its orientation enter the reader.
The canonical generated-root cast is derived from that minimum's proof.
Consequently equality of the complete actual lower states gives equality
of independently read outputs; no equal-chart premise is introduced.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanStateReaderQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanStateReaderCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

noncomputable def gramCleanLastStateCanonicalRoot {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) :
    GramIntrinsicTaggedCorePort (gramMinimalPattern X.1.2.val) :=
  GramSafePatternEq.taggedPortEquiv X.1.2.property.symm X.2.val

noncomputable def gramCleanLastStateReader {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern X.1.2.val),
      GramIntrinsicBridgeCore (gramMinimalPattern X.1.2.val) v)
    (hc : (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot X)).1∈
      gramIntrinsicCoveredEdges (gramMinimalPattern X.1.2.val))
    (π : Equiv.Perm (Fin 2)) : GramActualTaggedLastRootConfiguration (n+2) :=
  gramCanonicalCleanLastReader X.1.1 X.1.2.val (gramCleanLastStateCanonicalRoot X) hfull hc π

/-- At a canonical genuine old state this is the original independent
reader, with all kernel and proof casts computed definitionally. -/
theorem gramCleanLastStateReader_old {n : ℕ}
    (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
    (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
    (hz : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n)
    (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
      GramIntrinsicBridgeCore (gramMinimalPattern W) v)
    (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
    (π : Equiv.Perm (Fin 2)) :
    gramCleanLastStateReader (gramCleanReaderOldLastState p W z hz) hfull hc π=
      gramCanonicalCleanLastReader p W z hfull hc π := by
  apply gramActualTaggedLastRootConfiguration_ext
  · rfl
  · exact (gramCanonicalCleanLastReader_side (gramMinimalPattern W) (gramMinimalPairing W)
      z hfull hc π).trans (gramCanonicalCleanLastReader_side p W z hfull hc π).symm
  · exact (gramCanonicalCleanLastReader_kind (gramMinimalPattern W) (gramMinimalPairing W)
      z hfull hc π).trans (gramCanonicalCleanLastReader_kind p W z hfull hc π).symm

/-- Proof witnesses add no data: equal proper lower states and the same
orientation give literally equal actual outputs. -/
theorem gramCleanLastStateReader_congr {n : ℕ}
    (X Y : GramActualTaggedLastRootConfiguration n) (h : X=Y)
    (hfX : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern X.1.2.val),
      GramIntrinsicBridgeCore (gramMinimalPattern X.1.2.val) v)
    (hfY : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern Y.1.2.val),
      GramIntrinsicBridgeCore (gramMinimalPattern Y.1.2.val) v)
    (hcX : (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot X)).1∈
      gramIntrinsicCoveredEdges (gramMinimalPattern X.1.2.val))
    (hcY : (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot Y)).1∈
      gramIntrinsicCoveredEdges (gramMinimalPattern Y.1.2.val))
    (π : Equiv.Perm (Fin 2)) :
    gramCleanLastStateReader X hfX hcX π=gramCleanLastStateReader Y hfY hcY π := by
  subst Y
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
