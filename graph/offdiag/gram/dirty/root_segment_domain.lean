import graph.offdiag.gram.dirty.pivot_no_fold
import graph.offdiag.gram.cyclic.dirty_singleton_erasure
import graph.offdiag.gram.fresh.intrinsic_incidence
import graph.graph.marked_edge_singleton_segment
import graph.offdiag.gram.fresh.dirty_tagged_segments

/-!
# Root segment domain

This module collects the following parts, each in its own section:

- `pivot_erasure`: Actual nonloop dirty singleton erasure from a long original pivot
- `root_segment_domain`: Actual dirty loop and long-root domain
-/

/-! ## `pivot_erasure` -/

section

/-! # Actual nonloop dirty singleton erasure from a long original pivot

An erased old loop lifts through the exact original mate reinsertion to
an equality of the original predecessor and successor sample classes.
The actual long-component four-cycle obstruction excludes that equality.
The literal rotation, index and Fin2 mate orientation remain explicit.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem dirtyPivot_rotation_predecessor {n : ℕ} (i : Fin (n+2)) :
    gramSingletonRotation i (Fin.castSucc (Fin.last n))=gramPrevIndex i := by
  apply traceNextIndex_injective
  rw [←gramSingletonRotation_next,freshNextOldLast,
    gramSingletonRotation_last,gram_next_prev]

private theorem dirtyPivot_rotation_successor {n : ℕ} (i : Fin (n+2)) :
    gramSingletonRotation i (0 : Fin (n+2))=nextIndex i := by
  have h := gramSingletonRotation_next i (Fin.last (n+1))
  rw [nextIndex_last,gramSingletonRotation_last] at h
  exact h

namespace GramDirtyLongStripPivot
variable {n : ℕ} {p : GramWickPattern (n+2)} {C : GramIntrinsicCoreSegmentClass p}
  (D : GramDirtyLongStripPivot p C) (W : GramPatternPairing p)

/-- The collapsed-loop alternative is genuinely impossible for this
selected long component. It is not inferred from singleton membership. -/
 theorem erased_nonloop
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C)) :
    GramCyclicDirtySingletonNonloop p W D.index D.singleton := by
  intro hloop
  let R := gramPatternPairingReindex W (gramSingletonRotation D.index)
    (gramSingletonRotation_next D.index)
  let hs := gramSingletonRotation_preserves_singleton p D.index D.singleton
  have hOld : (gramSampleSetoid
      (gramFreshSingletonErasedRaw (p.cyclicReindex (gramSingletonRotation D.index)) R hs)).r
      (Fin.last n) (0 : Fin (n+1)) := Quotient.exact hloop
  have hLift := gramFreshSampleSetoid_old_lift n
    (gramFreshRestrictionOrientation (p.cyclicReindex (gramSingletonRotation D.index)) R hs)
    (gramFreshSingletonErasedRaw (p.cyclicReindex (gramSingletonRotation D.index)) R hs) hOld
  change (gramSampleSetoid (gramFreshInsert n
      (gramFreshRestrictionOrientation (p.cyclicReindex (gramSingletonRotation D.index)) R hs)
      (gramFreshSingletonErasedRaw (p.cyclicReindex (gramSingletonRotation D.index)) R hs))).r
      (Fin.castSucc (Fin.last n)) (Fin.castSucc (0 : Fin (n+1))) at hLift
  rw [gramFreshSingletonErasedRaw_reinsert] at hLift
  have hOriginal := gramSampleSetoid_le R hLift
  change p.sample.r
    (gramSingletonRotation D.index (Fin.castSucc (Fin.last n)))
    (gramSingletonRotation D.index (0 : Fin (n+2))) at hOriginal
  rw [dirtyPivot_rotation_predecessor,dirtyPivot_rotation_successor] at hOriginal
  exact D.predecessor_successor_sample_ne W (by omega) hfull hlong (Quotient.sound hOriginal)

/-- Noncovered status is read from the selected ORIGINAL dirty edge,
using the actual generated-minimum equality only at this boundary. -/
 theorem outgoing_noncovered (hmin : gramMinimalPattern W=p) :
    D.index∉gramIntrinsicCoveredEdges (gramMinimalPattern W) := by
  rw [hmin]
  exact (Finset.mem_sdiff.mp D.outgoing_dirty).2

/-- Actual all-core status is reflected through the genuine dirty
nonloop reinsertion. The original raw rotation remains explicit. -/
 theorem erased_all_core (hmin : gramMinimalPattern W=p)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C)) :
    ∀v : GramIntrinsicDamagedVertex (gramCyclicSingletonErasedPattern p W D.index D.singleton),
      GramIntrinsicBridgeCore (gramCyclicSingletonErasedPattern p W D.index D.singleton) v := by
  let e := gramSingletonRotation D.index
  let R := gramPatternPairingReindex W e (gramSingletonRotation_next D.index)
  let hs := gramSingletonRotation_preserves_singleton p D.index D.singleton
  let q := gramCyclicSingletonErasedPattern p W D.index D.singleton
  let V := gramCyclicSingletonErasedPairing p W D.index D.singleton
  let π := gramCyclicSingletonErasureOrientation p W D.index D.singleton
  have hRebuild : gramFreshInsertedPattern q V π=p.cyclicReindex e := by
    exact (gramFreshSingletonErasedPattern_reinsert (p.cyclicReindex e) R hs).trans
      ((gramCyclicDirtySingleton_rotated_minimal p W D.index).trans
        (congrArg (fun t : GramWickPattern (n+2) => t.cyclicReindex e) hmin))
  have hnew : ∀v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern q V π),
      GramIntrinsicBridgeCore (gramFreshInsertedPattern q V π) v := by
    rw [hRebuild]
    intro v
    exact (gramIntrinsicBridgeCore_cyclic_iff p e (gramSingletonRotation_next D.index) v).mpr
      (hfull _)
  have hd := gramCyclicDirtySingletonErased_last_dirty p W D.index D.singleton
    (D.outgoing_noncovered W hmin)
  have hn := D.erased_nonloop W hfull hlong
  intro v
  exact (gramFreshDirtyBridgeCore_old_iff q V π hd hn v).mp (hnew _)

end GramDirtyLongStripPivot
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `root_segment_domain` -/

section

/-! # Actual dirty loop and long-root domain

Dirty-loop blocks and their sample neighbors are genuine attachments.
Their physical incidence is therefore a singleton segment. An actual
dirty last root of physical length greater than two is consequently
nonloop; no independent nonloop test is added to a strip stream.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance dirtyDomainQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance dirtyDomainCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

private theorem dirtyCoreNeighbor_image_subset {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) :
    ((gramIntrinsicCoreGraph p).neighborFinset (gramIntrinsicCoreDirtyBlockVertex p e)).image Subtype.val ⊆
      {(Sum.inl (Quotient.mk p.sample e.val) : GramIntrinsicDamagedVertex p),
        Sum.inl (Quotient.mk p.sample (nextIndex e.val))} := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
  have hadj : (gramIntrinsicDamagedGraph p).Adj (Sum.inr (Sum.inr e)) u.val :=
    (SimpleGraph.mem_neighborFinset (G:=gramIntrinsicCoreGraph p) _ _).mp hu
  cases hU : u.val with
  | inl S =>
    rw [hU] at hadj
    change S∈gramActiveSamples p {e.val} at hadj
    rw [gramIntrinsic_single_edge_active] at hadj
    rcases Finset.mem_insert.mp hadj with h|h
    · exact Finset.mem_insert.mpr (Or.inl (congrArg Sum.inl h))
    · exact Finset.mem_insert.mpr (Or.inr
        (Finset.mem_singleton.mpr (congrArg Sum.inl (Finset.mem_singleton.mp h))))
  | inr B =>
    rw [hU] at hadj
    exact False.elim hadj

theorem gramIntrinsicDirtyCoreBlock_degree_le_two {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) :
    (gramIntrinsicCoreGraph p).degree (gramIntrinsicCoreDirtyBlockVertex p e)≤2 := by
  have hc := Finset.card_le_card (dirtyCoreNeighbor_image_subset p e)
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  have hp : ({(Sum.inl (Quotient.mk p.sample e.val) : GramIntrinsicDamagedVertex p),
      Sum.inl (Quotient.mk p.sample (nextIndex e.val))} : Finset (GramIntrinsicDamagedVertex p)).card≤2 := by
    calc
      _≤({(Sum.inl (Quotient.mk p.sample (nextIndex e.val)) : GramIntrinsicDamagedVertex p)} : Finset (GramIntrinsicDamagedVertex p)).card+1 :=
        Finset.card_insert_le _ _
      _=2 := by simp
  exact hc.trans hp

theorem gramIntrinsicDirtyLoopBlock_attachment {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) (hloop : GramIntrinsicDirtyLoop p e) :
    gramIntrinsicCoreDirtyBlockVertex p e∈gramIntrinsicCoreAttachments p := by
  have hsub := dirtyCoreNeighbor_image_subset p e
  have hl : Quotient.mk p.sample e.val=Quotient.mk p.sample (nextIndex e.val) := hloop
  rw [←hl,Finset.pair_eq_singleton] at hsub
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_singleton] at hc
  have hd : (gramIntrinsicCoreGraph p).degree (gramIntrinsicCoreDirtyBlockVertex p e)≤1 := hc
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hd⟩)

theorem gramIntrinsicDirtyLoopSample_attachment {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) (hloop : GramIntrinsicDirtyLoop p e)
    (v : GramIntrinsicCoreVertex p) (hv : v.val=Sum.inl (Quotient.mk p.sample e.val)) :
    v∈gramIntrinsicCoreAttachments p :=
  Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hloop⟩,hv⟩)

/-- A genuine nonloop dirty block is an unmarked internal vertex. -/
theorem gramIntrinsicDirtyNonloopBlock_not_attachment {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (e : gramIntrinsicDirtyOriginalEdges p)
    (hne : ¬GramIntrinsicDirtyLoop p e) :
    gramIntrinsicCoreDirtyBlockVertex p e∉gramIntrinsicCoreAttachments p := by
  intro h
  have hd := gramIntrinsicDirtyCoreBlock_degree_le_two p e
  have hlo : (gramIntrinsicCoreGraph p).degree (gramIntrinsicCoreDirtyBlockVertex p e)≤1 := by
    rcases Finset.mem_union.mp h with hb|hn
    · rcases (Finset.mem_filter.mp hb).2 with hlo|hhi
      · exact hlo
      · omega
    · obtain ⟨f,hf,he⟩ := (Finset.mem_filter.mp hn).2
      cases he
  obtain ⟨f,hf,he⟩ := gramIntrinsicCoreGraph_low_is_dirty_loop p W hk
    (gramIntrinsicCoreDirtyBlockVertex p e) (by
      rw [←SimpleGraph.ncard_neighborSet] at hlo ⊢
      exact hlo)
  have hfe : e=f := Sum.inr.inj (Sum.inr.inj he)
  subst f
  exact hne (Finset.mem_filter.mp hf).2

/-- Both endpoints of the actual dirty-loop tagged incidence are marked. -/
theorem gramIntrinsicDirtyLoopTaggedPhysicalEdge_marked {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (z : GramIntrinsicTaggedCorePort p)
    (hd : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges p)
    (hloop : Quotient.mk p.sample (gramIntrinsicTaggedCorePort_original z).1=
      Quotient.mk p.sample (nextIndex (gramIntrinsicTaggedCorePort_original z).1)) :
    ∀v : GramIntrinsicCoreVertex p,v∈(gramIntrinsicTaggedCorePortPhysicalEdge p z).val→
      v∈gramIntrinsicCoreAttachments p := by
  let a := gramIntrinsicTaggedCorePort_original z
  let e : gramIntrinsicDirtyOriginalEdges p := ⟨a.1,hd⟩
  have hl : GramIntrinsicDirtyLoop p e := hloop
  have hblock : gramIntrinsicDamagedBlockOfEdge p a.1=Sum.inr e :=
    gramIntrinsicDamagedBlock_mem_unique p W a.1 _ _
      (gramIntrinsicDamagedBlockOfEdge_mem p a.1) (Finset.mem_singleton_self _)
  have hs : gramSampleEndpointClass p a=Quotient.mk p.sample e.val := by
    unfold gramSampleEndpointClass
    split_ifs
    · rfl
    · exact hloop.symm
  intro v hv
  have hm : v.val∈Sym2.map Subtype.val (gramIntrinsicTaggedCorePortPhysicalEdge p z).val :=
    Sym2.mem_map.mpr ⟨v,hv,rfl⟩
  rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient] at hm
  change v.val∈s(Sum.inl (gramSampleEndpointClass p a),
    Sum.inr (gramIntrinsicDamagedBlockOfEdge p a.1)) at hm
  rw [hs,hblock] at hm
  rcases Sym2.mem_iff.mp hm with hS|hB
  · exact gramIntrinsicDirtyLoopSample_attachment p e hl v hS
  · have hvB : v=gramIntrinsicCoreDirtyBlockVertex p e := Subtype.ext hB
    rw [hvB]
    exact gramIntrinsicDirtyLoopBlock_attachment p e hl

theorem gramIntrinsicDirtyLoopTaggedSegment_card_one {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (z : GramIntrinsicTaggedCorePort p)
    (hd : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges p)
    (hloop : Quotient.mk p.sample (gramIntrinsicTaggedCorePort_original z).1=
      Quotient.mk p.sample (nextIndex (gramIntrinsicTaggedCorePort_original z).1)) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge p
      (gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z)))=1 := by
  rw [←gramIntrinsicTaggedCorePortPhysicalEdge_segment]
  exact gramIntrinsicPhysicalSegment_card_one_of_marked p
    (gramIntrinsicTaggedCorePortPhysicalEdge p z)
    (gramIntrinsicDirtyLoopTaggedPhysicalEdge_marked p W z hd hloop)

/-- The real enabled dirty-root domain supplies its nonloop condition. -/
theorem gramIntrinsicDirtyTaggedRoot_nonloop_of_long {n : ℕ}
    (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
    (z : GramIntrinsicTaggedCorePort p)
    (hd : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges p)
    (hz : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n)
    (hl : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge p
      (gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z)))) :
    Quotient.mk p.sample (Fin.last n)≠Quotient.mk p.sample (0 : Fin (n+1)) := by
  intro h
  have hloop : Quotient.mk p.sample (gramIntrinsicTaggedCorePort_original z).1=
      Quotient.mk p.sample (nextIndex (gramIntrinsicTaggedCorePort_original z).1) := by
    rw [hz,nextIndex_last]
    exact h
  have hc := gramIntrinsicDirtyLoopTaggedSegment_card_one p W z hd hloop
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
