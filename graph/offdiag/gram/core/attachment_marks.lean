import graph.offdiag.gram.intrinsic.far
import graph.offdiag.gram.attachment.degree_budget

/-!
# Attachment marks

This module collects the following parts, each in its own section:

- `excursion_confinement`: Actual offcore excursions return to the same core vertex
- `attachment_marks`: Canonical bounded core-port marks retain original cyclic chronology
-/

/-! ## `excursion_confinement` -/

section

/-! # Actual offcore excursions return to the same core vertex

A whole original offcore component has only one possible core attachment.
The proof uses the literal boundary bridge and the original offcore graph,
without a chosen tree, phase classification, or reconstruction premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramIntrinsicOffcoreGraph_le_delete_core_edge {k : ℕ}
    (p : GramWickPattern k) (u y : GramIntrinsicDamagedVertex p)
    (hu : GramIntrinsicBridgeCore p u) :
    gramIntrinsicOffcoreGraph p≤(gramIntrinsicDamagedGraph p).deleteEdges {s(u,y)} := by
  intro a b hab
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨hab.1,?_⟩
  simp only [Set.mem_singleton_iff]
  intro he
  rcases Sym2.eq_iff.mp he with ⟨ha,_⟩|⟨_,hb⟩
  · exact hab.2.1 (ha.symm ▸ hu)
  · exact hab.2.2 (hb.symm ▸ hu)

 theorem gramIntrinsicOffcoreReachable_far {k : ℕ}
    (p : GramWickPattern k) (u y z : GramIntrinsicDamagedVertex p)
    (hu : GramIntrinsicBridgeCore p u)
    (hr : (gramIntrinsicOffcoreGraph p).Reachable y z) :
    GramIntrinsicFarComponent p u y z :=
  SimpleGraph.Reachable.mono (gramIntrinsicOffcoreGraph_le_delete_core_edge p u y hu) hr

/-- Even an arbitrarily long actual offcore excursion cannot connect two
different core vertices. The original offcore connectivity is retained. -/
 theorem gramIntrinsicOffcore_component_core_neighbor_unique {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k)
    (u y z v : GramIntrinsicDamagedVertex p)
    (hu : GramIntrinsicBridgeCore p u) (hy : ¬GramIntrinsicBridgeCore p y)
    (huy : (gramIntrinsicDamagedGraph p).Adj u y)
    (hr : (gramIntrinsicOffcoreGraph p).Reachable y z)
    (hzv : (gramIntrinsicDamagedGraph p).Adj z v)
    (hv : GramIntrinsicBridgeCore p v) : v=u := by
  have hfar := gramIntrinsicOffcoreReachable_far p u y z hu hr
  rcases gramIntrinsicFar_full_neighbor p hk u y huy hu hy z v hfar hzv with h|h
  · exact False.elim (gramIntrinsicFar_not_core p hk u y huy hu hy v h hv)
  · exact h

 theorem gramIntrinsicOffcore_core_neighbors_unique {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k)
    (u y v : GramIntrinsicDamagedVertex p)
    (hu : GramIntrinsicBridgeCore p u) (hy : ¬GramIntrinsicBridgeCore p y)
    (huy : (gramIntrinsicDamagedGraph p).Adj u y)
    (hyv : (gramIntrinsicDamagedGraph p).Adj y v)
    (hv : GramIntrinsicBridgeCore p v) : v=u :=
  gramIntrinsicOffcore_component_core_neighbor_unique p hk u y y v hu hy huy
    (SimpleGraph.Reachable.refl y) hyv hv

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `attachment_marks` -/

section

/-! # Canonical bounded core-port marks retain original cyclic chronology

Only actual retained CORE incidences at literal attachments are marked.
Unbounded full-graph hanging returns remain in the original corner data.
Dirty local decorations and distinguished original cyclic position zero
are included explicitly. This is a true finite metadata budget, not yet a
uniform varying-pattern reconstruction theorem.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
noncomputable local instance coreMarkQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance coreMarkVertexFintype {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Fintype (GramBoundaryCoreVertex p hk (gramEnrichedBoundaryClasses p hk)) := Fintype.ofFinite _

noncomputable def gramCorePortFiber {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (u v : GramBoundaryCoreVertex p hk (gramEnrichedBoundaryClasses p hk)) :
    Finset (GramSampleEndpoint k) :=
  Finset.univ.filter (fun a => gramDamagedEndpointEdge p a=s(u.val,v.val))

noncomputable def gramCoreAttachmentPortsAt {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (u : GramBoundaryCoreVertex p hk (gramEnrichedBoundaryClasses p hk)) :
    Finset (GramSampleEndpoint k) :=
  ((gramBoundaryCoreGraph p hk (gramEnrichedBoundaryClasses p hk)).neighborFinset u).biUnion
    (gramCorePortFiber p hk u)

noncomputable def gramCoreAttachmentPorts {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Finset (GramSampleEndpoint k) :=
  (gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk)).biUnion
    (gramCoreAttachmentPortsAt p hk)

/-- This membership uses actual original endpoint ports and actual
retained-core adjacency, including both sample and block attachments. -/
theorem mem_gramCoreAttachmentPorts {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (a : GramSampleEndpoint k) : a∈gramCoreAttachmentPorts p hk ↔
    ∃ u∈gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk),
      ∃ v : GramBoundaryCoreVertex p hk (gramEnrichedBoundaryClasses p hk),
        (gramBoundaryCoreGraph p hk (gramEnrichedBoundaryClasses p hk)).Adj u v ∧
        gramDamagedEndpointEdge p a=s(u.val,v.val) := by
  simp only [gramCoreAttachmentPorts,gramCoreAttachmentPortsAt,gramCorePortFiber,
    Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,SimpleGraph.mem_neighborFinset]

theorem gramCorePortFiber_card_le_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k)
    (u v : GramBoundaryCoreVertex p hk (gramEnrichedBoundaryClasses p hk))
    (huv : (gramBoundaryCoreGraph p hk (gramEnrichedBoundaryClasses p hk)).Adj u v) :
    (gramCorePortFiber p hk u v).card≤2 := by
  have hT : (gramDamagedSpanningTree p hk).Adj u.val v.val := huv
  have hG : s(u.val,v.val)∈(gramDamagedGraph p).edgeSet := (gramDamagedSpanningTree_le p hk) hT
  let i := (gramDamagedIncidenceEdgeEquiv p).symm ⟨s(u.val,v.val),hG⟩
  have hi := congrArg Subtype.val ((gramDamagedIncidenceEdgeEquiv p).apply_symm_apply ⟨s(u.val,v.val),hG⟩)
  change s(Sum.inl i.2.val,Sum.inr i.1)=s(u.val,v.val) at hi
  have h := gramDamaged_global_endpoint_traversals_le_two p W i
  rw [hi] at h
  exact h

theorem gramCoreAttachmentPortsAt_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k)
    (u : GramBoundaryCoreVertex p hk (gramEnrichedBoundaryClasses p hk)) :
    (gramCoreAttachmentPortsAt p hk u).card≤
      2*(gramBoundaryCoreGraph p hk (gramEnrichedBoundaryClasses p hk)).degree u := by
  calc
    _≤∑ v∈(gramBoundaryCoreGraph p hk (gramEnrichedBoundaryClasses p hk)).neighborFinset u,
      (gramCorePortFiber p hk u v).card := Finset.card_biUnion_le
    _≤∑ _v∈(gramBoundaryCoreGraph p hk (gramEnrichedBoundaryClasses p hk)).neighborFinset u,2 := by
      apply Finset.sum_le_sum
      intro v hv
      apply gramCorePortFiber_card_le_two p W hk u v
      simpa only [SimpleGraph.mem_neighborFinset] using hv
    _=_ := by simp [Nat.mul_comm]

/-- The original global port fiber budget is spent once across the core.
It is not restarted independently for each chronological clean piece. -/
theorem gramCoreAttachmentPorts_card_le_degree_sum {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramCoreAttachmentPorts p hk).card≤
      2*∑ u∈gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk),
        (gramBoundaryCoreGraph p hk (gramEnrichedBoundaryClasses p hk)).degree u := by
  calc
    _≤∑ u∈gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk),
      (gramCoreAttachmentPortsAt p hk u).card := Finset.card_biUnion_le
    _≤∑ u∈gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk),
      2*(gramBoundaryCoreGraph p hk (gramEnrichedBoundaryClasses p hk)).degree u :=
      Finset.sum_le_sum (fun u _ => gramCoreAttachmentPortsAt_card_le p W hk u)
    _=_ := by rw [Finset.mul_sum]

theorem gramCoreAttachmentPorts_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramCoreAttachmentPorts p hk).card≤192*(gramDimensionDeficit p).toNat+12 := by
  have h := gramCoreAttachmentPorts_card_le_degree_sum p W hk
  have hd := gramEnrichedCore_attachment_degree_sum_le p W hk
  omega

noncomputable def gramCoreAttachmentPositions {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Finset (Fin k) := (gramCoreAttachmentPorts p hk).image Prod.fst

/-- Retain the distinguished original cyclic root and dirty decorations;
no rotation quotient or guessed k/s factor is built into the record. -/
noncomputable def gramRootedCoreMarks {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Finset (Fin k) := insert ⟨0,hk⟩ (gramCoreAttachmentPositions p hk∪gramDirtyBlockDecorations p hk)

theorem gramRootedCoreMarks_root_mem {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    (⟨0,hk⟩ : Fin k)∈gramRootedCoreMarks p hk := Finset.mem_insert_self _ _

theorem gramRootedCoreMarks_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramRootedCoreMarks p hk).card≤196*(gramDimensionDeficit p).toNat+13 := by
  have hi := Finset.card_insert_le (⟨0,hk⟩ : Fin k)
    (gramCoreAttachmentPositions p hk∪gramDirtyBlockDecorations p hk)
  have hu := Finset.card_union_le (gramCoreAttachmentPositions p hk) (gramDirtyBlockDecorations p hk)
  have him : (gramCoreAttachmentPositions p hk).card≤(gramCoreAttachmentPorts p hk).card := Finset.card_image_le
  have hp := gramCoreAttachmentPorts_card_le p W hk
  have hd := gramDirtyBlockDecorations_card_le_four_deficit p W hk
  exact hi.trans (by omega)

end EllipsoidFitting.Graph.CompressedLiftGram

end
