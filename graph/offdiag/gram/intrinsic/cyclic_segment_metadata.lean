import graph.offdiag.gram.sample.bridge
import graph.offdiag.gram.intrinsic.core
import graph.offdiag.gram.intrinsic.far
import graph.graph.marked_edge_segments_iso
import graph.offdiag.gram.physical_edge_segment_relation
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.core.path_segment_status
import graph.offdiag.gram.tagged.short_core_mass
import graph.offdiag.gram.normalization_mark_maps

/-!
# Cyclic segment metadata

This module collects the following parts, each in its own section:

- `full_far_tree`: The whole deleted-bridge component outside the core is an actual tree
- `full_far_euler`: Exact whole-component Euler identity at an offcore sample
- `cyclic_segments`: True physical segments under actual cyclic normalization
- `cyclic_segment_metadata`: Actual cyclic normalization preserves computed strip data
-/

/-! ## `full_far_tree` -/

section

/-! # The whole deleted-bridge component outside the core is an actual tree -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
noncomputable local instance fullFarTreeQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramIntrinsicFarVertices {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) : Finset (GramIntrinsicDamagedVertex p) :=
  Finset.univ.filter (GramIntrinsicFarComponent p x y)

abbrev GramIntrinsicFarVertex {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) := {v // v∈gramIntrinsicFarVertices p x y}

noncomputable def gramIntrinsicFarGraph {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) : SimpleGraph (GramIntrinsicFarVertex p x y) :=
  (gramIntrinsicDamagedGraph p).induce {v | v∈gramIntrinsicFarVertices p x y}

 theorem mem_gramIntrinsicFarVertices {k : ℕ} (p : GramWickPattern k)
    (x y v : GramIntrinsicDamagedVertex p) :
    v∈gramIntrinsicFarVertices p x y ↔ GramIntrinsicFarComponent p x y v := by
  simp only [gramIntrinsicFarVertices,Finset.mem_filter,Finset.mem_univ,true_and]

 theorem gramIntrinsicFarGraph_connected {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) : (gramIntrinsicFarGraph p x y).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let r : GramIntrinsicFarVertex p x y :=
    ⟨y,(mem_gramIntrinsicFarVertices p x y y).mpr (.refl _)⟩
  refine ⟨r,?_⟩
  intro v
  obtain ⟨q⟩ := (mem_gramIntrinsicFarVertices p x y v.val).mp v.property
  let qG := q.mapLe ((gramIntrinsicDamagedGraph p).deleteEdges_le {s(x,y)})
  have hc : ∀z∈qG.support,z∈gramIntrinsicFarVertices p x y := by
    intro z hz
    apply (mem_gramIntrinsicFarVertices p x y z).mpr
    have hzq : z∈q.support := by
      simpa only [qG,SimpleGraph.Walk.support_mapLe_eq_support] using hz
    exact ⟨q.takeUntil z hzq⟩
  exact ⟨qG.induce {z | z∈gramIntrinsicFarVertices p x y} hc⟩

 theorem gramIntrinsicFarGraph_isTree {k : ℕ} (p : GramWickPattern k) (hk : 0< k)
    (x y : GramIntrinsicDamagedVertex p)
    (hfree : ∀v,GramIntrinsicFarComponent p x y v → ¬GramIntrinsicBridgeCore p v) :
    (gramIntrinsicFarGraph p x y).IsTree := by
  obtain ⟨T,hT,htree⟩ := (gramIntrinsicDamagedGraph_connected p hk).exists_isTree_le
  have hsub : gramIntrinsicFarGraph p x y≤ T.induce {v | v∈gramIntrinsicFarVertices p x y} := by
    intro u v huv
    have hG : (gramIntrinsicDamagedGraph p).Adj u.val v.val := huv
    have hu := (mem_gramIntrinsicFarVertices p x y u.val).mp u.property
    have hbr : (gramIntrinsicDamagedGraph p).IsBridge s(u.val,v.val) := by
      by_contra hn
      exact hfree u.val hu (gramIntrinsic_nonbridge_end_mem_core p u.val v.val hG hn)
    exact gramIntrinsic_bridge_mem_connected_subgraph p T hT htree.connected u.val v.val hbr
  exact ⟨gramIntrinsicFarGraph_connected p x y,(htree.isAcyclic.induce _).anti hsub⟩

 theorem gramIntrinsicFarVertex_card {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) :
    Nat.card (GramIntrinsicFarVertex p x y)=
      (gramIntrinsicFarSampleClasses p x y).card+(gramIntrinsicFarBlocks p x y).card := by
  change Nat.card (gramIntrinsicFarVertices p x y)=_
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simp only [gramIntrinsicFarVertices,gramIntrinsicFarSampleClasses,gramIntrinsicFarBlocks,
    Finset.card_filter,Fintype.sum_sum_type]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `full_far_euler` -/

section

/-! # Exact whole-component Euler identity at an offcore sample -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
noncomputable local instance fullFarEulerQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance fullFarEulerEdgeFintype {A : Type*} [Finite A]
    (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

abbrev GramIntrinsicBlockRootFarIncidence {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicDamagedBlock p) (S : Quotient p.sample) :=
  Σ b : gramIntrinsicFarBlocks p (Sum.inr B) (Sum.inl S),gramIntrinsicDamagedBlockSamples p b.val

noncomputable def gramIntrinsicBlockRootFarIncidenceEdgeEquiv {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (B : GramIntrinsicDamagedBlock p) (S : Quotient p.sample)
    (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr B) (.inl S))
    (hB : GramIntrinsicBridgeCore p (.inr B)) (hS : ¬GramIntrinsicBridgeCore p (.inl S)) :
    GramIntrinsicBlockRootFarIncidence p B S ≃ (gramIntrinsicFarGraph p (.inr B) (.inl S)).edgeSet := by
  let f : GramIntrinsicBlockRootFarIncidence p B S →
      (gramIntrinsicFarGraph p (.inr B) (.inl S)).edgeSet := fun i => by
    have hb := (mem_gramIntrinsicFarBlocks p (.inr B) (.inl S) i.1.val).mp i.1.property
    have hG : (gramIntrinsicDamagedGraph p).Adj (.inr i.1.val) (.inl i.2.val) := i.2.property
    have hs := gramIntrinsicFar_full_neighbor p hk (.inr B) (.inl S) hBS hB hS _ _ hb hG
    have hsf : GramIntrinsicFarComponent p (.inr B) (.inl S) (.inl i.2.val) := by
      rcases hs with h|h
      · exact h
      · cases h
    let b : GramIntrinsicFarVertex p (.inr B) (.inl S) :=
      ⟨.inr i.1.val,(mem_gramIntrinsicFarVertices p _ _ _).mpr hb⟩
    let r : GramIntrinsicFarVertex p (.inr B) (.inl S) :=
      ⟨.inl i.2.val,(mem_gramIntrinsicFarVertices p _ _ _).mpr hsf⟩
    exact ⟨s(r,b),hG.symm⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨b,⟨R,hR⟩⟩ ⟨c,⟨T,hT⟩⟩ h
    have he := congrArg (fun e : (gramIntrinsicFarGraph p (.inr B) (.inl S)).edgeSet =>
      Sym2.map Subtype.val e.val) h
    change s(Sum.inl R,Sum.inr b.val)=s(Sum.inl T,Sum.inr c.val) at he
    rcases Sym2.eq_iff.mp he with ⟨hRT,hbc⟩|⟨hbad,_⟩
    · have hb : b=c := Subtype.ext (Sum.inr.inj hbc)
      have hr : R=T := Sum.inl.inj hRT
      subst c
      subst T
      rfl
    · cases hbad
  · rintro ⟨⟨⟨u,hu⟩,⟨v,hv⟩⟩,h⟩
    have hG : (gramIntrinsicDamagedGraph p).Adj u v := h
    rcases u with R|b <;> rcases v with T|c
    · contradiction
    · have hcf := (mem_gramIntrinsicFarVertices p (.inr B) (.inl S) (.inr c)).mp hv
      let cb : gramIntrinsicFarBlocks p (.inr B) (.inl S) :=
        ⟨c,(mem_gramIntrinsicFarBlocks p _ _ c).mpr hcf⟩
      exact ⟨⟨cb,⟨R,hG⟩⟩,Subtype.ext rfl⟩
    · have hbf := (mem_gramIntrinsicFarVertices p (.inr B) (.inl S) (.inr b)).mp hu
      let bb : gramIntrinsicFarBlocks p (.inr B) (.inl S) :=
        ⟨b,(mem_gramIntrinsicFarBlocks p _ _ b).mpr hbf⟩
      refine ⟨⟨bb,⟨T,hG⟩⟩,?_⟩
      apply Subtype.ext
      exact Sym2.eq_swap
    · contradiction

/-- The whole S-side component contains S already, so its tree Euler
identity has an explicit +1 on the original-edge side. -/
 theorem gramIntrinsicBlockRootFar_euler {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (B : GramIntrinsicDamagedBlock p) (S : Quotient p.sample)
    (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr B) (.inl S))
    (hB : GramIntrinsicBridgeCore p (.inr B)) (hS : ¬GramIntrinsicBridgeCore p (.inl S)) :
    (gramIntrinsicFarEdges p (.inr B) (.inl S)).card+1=
      (gramIntrinsicFarSampleClasses p (.inr B) (.inl S)).card+
        (gramIntrinsicFarBlocks p (.inr B) (.inl S)).card := by
  have hfree := gramIntrinsicFar_not_core p hk (.inr B) (.inl S) hBS hB hS
  have he := (gramIntrinsicFarGraph_isTree p hk (.inr B) (.inl S) hfree).card_edgeFinset
  have hv := gramIntrinsicFarVertex_card p (.inr B) (.inl S)
  have hi := Nat.card_congr (gramIntrinsicBlockRootFarIncidenceEdgeEquiv p hk B S hBS hB hS)
  have hsum : Nat.card (GramIntrinsicBlockRootFarIncidence p B S)=
      ∑ b∈gramIntrinsicFarBlocks p (.inr B) (.inl S),(gramIntrinsicDamagedBlockSamples p b).card := by
    simp only [GramIntrinsicBlockRootFarIncidence,Nat.card_eq_fintype_card,Fintype.card_sigma,
      Fintype.card_coe]
    exact Finset.sum_coe_sort (gramIntrinsicFarBlocks p (.inr B) (.inl S))
      (fun b : GramIntrinsicDamagedBlock p => (gramIntrinsicDamagedBlockSamples p b).card)
  have hblock : (∑ b∈gramIntrinsicFarBlocks p (.inr B) (.inl S),
      (gramIntrinsicDamagedBlockSamples p b).card)=(gramIntrinsicFarEdges p (.inr B) (.inl S)).card := by
    rw [gramIntrinsicFarEdges_card_sum p W]
    apply Finset.sum_congr rfl
    intro b hb
    obtain ⟨C,rfl⟩ := gramIntrinsicFar_block_clean p hk (.inr B) (.inl S) hBS hB hS b
      ((mem_gramIntrinsicFarBlocks p _ _ b).mp hb)
    exact gramIntrinsicCleanBlock_active_card p W C
  have hE : (gramIntrinsicFarGraph p (.inr B) (.inl S)).edgeFinset.card=
      Nat.card (gramIntrinsicFarGraph p (.inr B) (.inl S)).edgeSet := by
    rw [SimpleGraph.edgeFinset_card,Nat.card_eq_fintype_card]
  have hV : Fintype.card (GramIntrinsicFarVertex p (.inr B) (.inl S))=
      Nat.card (GramIntrinsicFarVertex p (.inr B) (.inl S)) := (Nat.card_eq_fintype_card).symm
  rw [hsum,hblock] at hi
  rw [hE,hV,hv] at he
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cyclic_segments` -/

section

/-! # True physical segments under actual cyclic normalization

The exact cyclic core graph and actual attachment iff induce an
isomorphism of original physical segments. All fiber lengths and original
attachment tags are preserved, including coincident sample/block tags.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (e : Equiv.Perm (Fin k))
variable (he : ∀ i,e (nextIndex i)=nextIndex (e i))
local notation "new" => p.cyclicReindex e
local notation "f" => gramIntrinsicCoreGraphCyclicIso p e he
local notation "Mn" => (fun x : GramIntrinsicCoreVertex new=>x∈gramIntrinsicCoreAttachments new)
local notation "Mo" => (fun x : GramIntrinsicCoreVertex p=>x∈gramIntrinsicCoreAttachments p)

noncomputable def gramIntrinsicCoreSegmentCyclicEquiv :
    GramIntrinsicCoreSegmentClass new ≃ GramIntrinsicCoreSegmentClass p:=
  (gramIntrinsicCorePhysicalSegmentEquiv new).symm.trans
    ((graphMarkedEdgeSegmentIso f Mn Mo (gramIntrinsicCoreAttachments_cyclic_mem p e he)).trans
      (gramIntrinsicCorePhysicalSegmentEquiv p))

theorem gramIntrinsicCoreSegmentCyclicEquiv_at_edge (a : GramIntrinsicCorePhysicalEdge new) :
    gramIntrinsicCoreSegmentCyclicEquiv p e he (gramIntrinsicCorePhysicalEdgeSegment new a)=
      gramIntrinsicCorePhysicalEdgeSegment p ((f).mapEdgeSet a) := by
  have hx : (gramIntrinsicCorePhysicalSegmentEquiv new).symm
      (gramIntrinsicCorePhysicalEdgeSegment new a)=Quotient.mk _ a := by
    apply (gramIntrinsicCorePhysicalSegmentEquiv new).injective
    rw [Equiv.apply_symm_apply,gramIntrinsicCorePhysicalSegmentEquiv_mk]
  change (gramIntrinsicCorePhysicalSegmentEquiv p)
    (graphMarkedEdgeSegmentIso f Mn Mo (gramIntrinsicCoreAttachments_cyclic_mem p e he)
      ((gramIntrinsicCorePhysicalSegmentEquiv new).symm
        (gramIntrinsicCorePhysicalEdgeSegment new a)))=_
  rw [hx]
  rfl

noncomputable def gramIntrinsicSegmentPhysicalEdgeCyclicEquiv (C : GramIntrinsicCoreSegmentClass new) :
    GramIntrinsicSegmentPhysicalEdge new C ≃
      GramIntrinsicSegmentPhysicalEdge p (gramIntrinsicCoreSegmentCyclicEquiv p e he C):=
  Equiv.subtypeEquiv (f).mapEdgeSet (fun a=>by
    rw [←gramIntrinsicCoreSegmentCyclicEquiv_at_edge p e he a]
    exact (gramIntrinsicCoreSegmentCyclicEquiv p e he).injective.eq_iff.symm)

theorem gramIntrinsicSegmentPhysicalEdge_card_cyclic (C : GramIntrinsicCoreSegmentClass new) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge new C)=
      Nat.card (GramIntrinsicSegmentPhysicalEdge p (gramIntrinsicCoreSegmentCyclicEquiv p e he C)):=
  Nat.card_congr (gramIntrinsicSegmentPhysicalEdgeCyclicEquiv p e he C)

variable (W : GramPatternPairing p)
local notation "T" => gramIntrinsicTaggedCorePortCyclicEquiv p W e he

theorem gramIntrinsicTaggedCorePortPhysicalEdge_cyclic (z : GramIntrinsicTaggedCorePort new) :
    (f).mapEdgeSet (gramIntrinsicTaggedCorePortPhysicalEdge new z)=
      gramIntrinsicTaggedCorePortPhysicalEdge p (T z) := by
  apply Subtype.ext
  apply Sym2.map.injective (Subtype.val_injective :
    Function.Injective (Subtype.val : GramIntrinsicCoreVertex p→ GramIntrinsicDamagedVertex p))
  change Sym2.map (fun x : GramIntrinsicCoreVertex new=>
      (gramIntrinsicCoreVertexCyclicEquiv p e he x).val)
      (gramIntrinsicTaggedCorePortPhysicalEdge new z).val=
    Sym2.map Subtype.val (gramIntrinsicTaggedCorePortPhysicalEdge p (T z)).val
  rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient,gramIntrinsicTaggedCorePortCyclicEquiv_original]
  have h:=congrArg (Sym2.map (gramIntrinsicDamagedVertexCyclicEquiv p e he))
    (gramIntrinsicTaggedCorePortPhysicalEdge_ambient new z)
  rw [Sym2.map_map,gramIntrinsicEndpointEdge_cyclic p W e he] at h
  exact h

/-- The actual tag projection commutes with actual cyclic segments. -/
theorem gramIntrinsicTaggedCorePort_segment_cyclic (z : GramIntrinsicTaggedCorePort new) :
    gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p (T z))=
      gramIntrinsicCoreSegmentCyclicEquiv p e he
        (gramIntrinsicCoreBoundarySegmentProjection new (gramIntrinsicTaggedCorePortBoundary new z)) := by
  rw [←gramIntrinsicTaggedCorePortPhysicalEdge_segment,
    ←gramIntrinsicTaggedCorePortPhysicalEdge_segment,
    gramIntrinsicCoreSegmentCyclicEquiv_at_edge,gramIntrinsicTaggedCorePortPhysicalEdge_cyclic p e he W]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cyclic_segment_metadata` -/

section

/-! # Actual cyclic normalization preserves computed strip data

Both the segment kind and the terminal base/extension count are read
from the original physical core. Their invariance is a consequence of
the actual tag map and exact physical fiber equivalence.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))

theorem gramIntrinsicTaggedCorePort_dirty_cyclic_iff
    (z : GramIntrinsicTaggedCorePort (p.cyclicReindex e)) :
    (gramIntrinsicTaggedCorePort_original (gramIntrinsicTaggedCorePortCyclicEquiv p W e he z)).1∈
        gramIntrinsicDirtyOriginalEdges p ↔
      (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges (p.cyclicReindex e) := by
  rw [gramIntrinsicTaggedCorePortCyclicEquiv_original]
  exact (gramIntrinsicDirtyOriginalEdges_cyclic_mem p e he
    (gramIntrinsicTaggedCorePort_original z).1).symm

 theorem gramIntrinsicSegmentIsDirty_cyclic_iff (hk : 0 < k)
    (hA : (gramIntrinsicCoreAttachments (p.cyclicReindex e)).Nonempty)
    (C : GramIntrinsicCoreSegmentClass (p.cyclicReindex e)) :
    gramIntrinsicSegmentIsDirty p W (gramIntrinsicCoreSegmentCyclicEquiv p e he C) ↔
      gramIntrinsicSegmentIsDirty (p.cyclicReindex e) (gramPatternPairingReindex W e he) C := by
  exact gramIntrinsicSegmentKind_transport_of_tagged (p.cyclicReindex e) p
    (gramPatternPairingReindex W e he) W hk hA
    (gramIntrinsicTaggedCorePortCyclicEquiv p W e he)
    (gramIntrinsicCoreSegmentCyclicEquiv p e he)
    (fun z=>gramIntrinsicTaggedCorePort_segment_cyclic p e he W z)
    (fun z=>gramIntrinsicTaggedCorePort_dirty_cyclic_iff p W e he z) C

 theorem gramIntrinsicSegmentStripLength_cyclic
    (C : GramIntrinsicCoreSegmentClass (p.cyclicReindex e)) :
    gramIntrinsicSegmentStripLength p (gramIntrinsicCoreSegmentCyclicEquiv p e he C)=
      gramIntrinsicSegmentStripLength (p.cyclicReindex e) C := by
  apply GramCanonicalStripLength.decode_injective
  rw [gramIntrinsicSegmentStripLength_decode,gramIntrinsicSegmentStripLength_decode]
  exact (gramIntrinsicSegmentPhysicalEdge_card_cyclic p e he C).symm

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
