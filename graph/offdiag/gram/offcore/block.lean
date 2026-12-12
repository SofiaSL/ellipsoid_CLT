import graph.offdiag.gram.general
import graph.offdiag.gram.clean.block_restriction

/-!
# Block

This module collects the following parts, each in its own section:

- `block_closure`: Genuine whole clean blocks in an actual far component
- `block_slots`: Exact aggregate ORIGINAL-slot closure of a genuine far component
- `block_tree`: The literal sample-rooted far component is an actual finite tree
- `block_euler`: Exact sample-rooted component Euler identity
-/

/-! ## `block_closure` -/

section

/-! # Genuine whole clean blocks in an actual far component

A component containing a sample has only genuine clean blocks. Every
original endpoint of every edge in each WHOLE such block stays in the
component or is the one literal core-side sample. All assertions use the
same original edge and coordinate classes, with no supplied closure map.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance offcoreBlockQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

/-- Every actual block incidence has an original source or target port. -/
theorem gramDamagedBlock_sample_original_port {k : ℕ} (p : GramWickPattern k)
    (b : GramDamagedBlock p) (S : Quotient p.sample)
    (hS : (gramDamagedGraph p).Adj (.inl S) (.inr b)) :
    ∃ a : GramSampleEndpoint k,a.1∈gramDamagedBlockEdges p b ∧ gramSampleEndpointClass p a=S := by
  classical
  have hpos := (mem_gramActiveSamples p (gramDamagedBlockEdges p b) S).mp hS
  have hc : 0<(Finset.univ.filter (fun a : GramSampleEndpoint k =>
      a.1∈gramDamagedBlockEdges p b ∧ gramSampleEndpointClass p a=S)).card := by
    rw [gramSampleEndpointFiber_card]
    exact hpos
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hc
  exact ⟨a,(Finset.mem_filter.mp ha).2⟩

theorem gramDamagedBlock_originalEndpoint_adj {k : ℕ} (p : GramWickPattern k)
    (b : GramDamagedBlock p) (e : Fin k) (he : e∈gramDamagedBlockEdges p b) (u : Fin 2) :
    (gramDamagedGraph p).Adj (.inr b) (.inl (gramSampleEndpointClass p (e,u))) := by
  fin_cases u
  · change Quotient.mk p.sample e∈gramActiveSamples p (gramDamagedBlockEdges p b)
    exact (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e he)
  · change Quotient.mk p.sample (OriginalEstimatesProof.nextIndex e)∈gramActiveSamples p (gramDamagedBlockEdges p b)
    exact (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_target_pos p _ e he)

theorem gramGeneralFar_incident_original_edge_clean {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (x y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (e : Fin k) (u : Fin 2)
    (hu : GramGeneralFarComponent p hk x y (.inl (gramSampleEndpointClass p (e,u)))) :
    e∈gramCleanCoveredEdges p := by
  apply gramOriginalEdge_clean_of_endpoint_offcore p W hk e u
  intro h
  exact gramGeneralFar_not_core p hk x y hxy hx hy _ hu
    (gramGeneralBoundaryCore_of_enrichedCore p hk h)

/-- A far component containing a sample cannot contain a dirty block,
including the isolated dirty-loop leaf case excluded by that premise. -/
theorem gramGeneralFar_block_clean {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (x y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,GramGeneralFarComponent p hk x y (.inl S))
    (b : GramDamagedBlock p) (hb : GramGeneralFarComponent p hk x y (.inr b)) :
    ∃ a : gramCleanAnchorEdges p,b=Sum.inl a := by
  obtain ⟨S,hSf,hG⟩ := gramGeneralFar_block_has_sample_neighbor p hk x y hS b hb
  obtain ⟨a,ha,hclass⟩ := gramDamagedBlock_sample_original_port p b S hG
  have hclean : a.1∈gramCleanCoveredEdges p :=
    gramGeneralFar_incident_original_edge_clean p W hk x y hxy hx hy a.1 a.2
      (hclass.symm ▸ hSf)
  rcases b with c|c
  · exact ⟨c,rfl⟩
  · have he : a.1=c.val := Finset.mem_singleton.mp ha
    exact False.elim ((Finset.mem_sdiff.mp c.property).2 (he ▸ hclean))

/-- All original ports of a whole far block stay far or touch the single
core endpoint x. In particular this controls removed CLEAN-block endpoints. -/
theorem gramGeneralFar_block_endpoint_coverage {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (x y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (b : GramDamagedBlock p) (hb : GramGeneralFarComponent p hk x y (.inr b))
    (e : Fin k) (he : e∈gramDamagedBlockEdges p b) (u : Fin 2) :
    GramGeneralFarComponent p hk x y (.inl (gramSampleEndpointClass p (e,u))) ∨
      Sum.inl (gramSampleEndpointClass p (e,u))=x :=
  gramGeneralFar_full_neighbor p hk x y hxy hx hy _ _ hb
    (gramDamagedBlock_originalEndpoint_adj p b e he u)

/-- Conversely an original edge touching a far sample belongs to a far
whole block or to the one core-side block. These alternatives retain the
literal source/target port and original block address. -/
theorem gramGeneralFar_original_block {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p) (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (e : Fin k) (u : Fin 2)
    (hu : GramGeneralFarComponent p hk x y (.inl (gramSampleEndpointClass p (e,u)))) :
    GramGeneralFarComponent p hk x y (.inr (gramDamagedBlockOfEdge p e)) ∨
      Sum.inr (gramDamagedBlockOfEdge p e)=x :=
  gramGeneralFar_full_neighbor p hk x y hxy hx hy _ _ hu
    (gramDamagedBlock_originalEndpoint_adj p
      (gramDamagedBlockOfEdge p e) e (gramDamagedBlockOfEdge_mem p e) u).symm

/-- A single exact interface for whole-support restriction. No original
edge or shared sample class has been replaced by an independent choice. -/
theorem gramGeneralFar_whole_clean_block {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (x y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,GramGeneralFarComponent p hk x y (.inl S))
    (b : GramDamagedBlock p) (hb : GramGeneralFarComponent p hk x y (.inr b)) :
    ∃ a : gramCleanAnchorEdges p,b=Sum.inl a ∧
      ∀ e∈gramCleanSupport p a.val,∀ u : Fin 2,
        GramGeneralFarComponent p hk x y (.inl (gramSampleEndpointClass p (e,u))) ∨
          Sum.inl (gramSampleEndpointClass p (e,u))=x := by
  obtain ⟨a,ha⟩ := gramGeneralFar_block_clean p W hk x y hxy hx hy hS b hb
  refine ⟨a,ha,?_⟩
  intro e he u
  apply gramGeneralFar_block_endpoint_coverage p hk x y hxy hx hy b hb e _ u
  simpa only [ha,gramDamagedBlockEdges] using he

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `block_slots` -/

section

/-! # Exact aggregate ORIGINAL-slot closure of a genuine far component

The far edge set is the union of WHOLE actual blocks. A sample-containing
component consists of clean blocks, so original coordinate preservation
keeps its original mates in that same union. No independent local Wick
pairing is substituted for the restricted original involution.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance farSlotsQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramGeneralFarBlocks {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p) : Finset (GramDamagedBlock p) :=
  Finset.univ.filter (fun b => GramGeneralFarComponent p hk x y (.inr b))

noncomputable def gramGeneralFarSampleClasses {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p) : Finset (Quotient p.sample) :=
  Finset.univ.filter (fun S => GramGeneralFarComponent p hk x y (.inl S))

noncomputable def gramGeneralFarEdges {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p) : Finset (Fin k) :=
  (gramGeneralFarBlocks p hk x y).biUnion (gramDamagedBlockEdges p)

theorem mem_gramGeneralFarBlocks {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p) (b : GramDamagedBlock p) :
    b∈gramGeneralFarBlocks p hk x y ↔ GramGeneralFarComponent p hk x y (.inr b) := by
  simp only [gramGeneralFarBlocks,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mem_gramGeneralFarSampleClasses {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p) (S : Quotient p.sample) :
    S∈gramGeneralFarSampleClasses p hk x y ↔ GramGeneralFarComponent p hk x y (.inl S) := by
  simp only [gramGeneralFarSampleClasses,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mem_gramGeneralFarEdges {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p) (e : Fin k) : e∈gramGeneralFarEdges p hk x y ↔
    ∃ b : GramDamagedBlock p,GramGeneralFarComponent p hk x y (.inr b) ∧
      e∈gramDamagedBlockEdges p b := by
  simp only [gramGeneralFarEdges,Finset.mem_biUnion,mem_gramGeneralFarBlocks]

/-- The union of whole supports is exactly the actual block address
predicate, so an original chronological interval can be identified without
assuming its coverage of the component. -/
theorem mem_gramGeneralFarEdges_iff_blockOfEdge {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (x y : GramDamagedVertex p) (e : Fin k) :
    e∈gramGeneralFarEdges p hk x y ↔
      GramGeneralFarComponent p hk x y (Sum.inr (gramDamagedBlockOfEdge p e)) := by
  constructor
  · intro he
    obtain ⟨b,hb,hem⟩ := (mem_gramGeneralFarEdges p hk x y e).mp he
    have h := gramDamagedBlock_mem_unique p W e b (gramDamagedBlockOfEdge p e)
      hem (gramDamagedBlockOfEdge_mem p e)
    exact h ▸ hb
  · intro he
    exact (mem_gramGeneralFarEdges p hk x y e).mpr
      ⟨gramDamagedBlockOfEdge p e,he,gramDamagedBlockOfEdge_mem p e⟩

theorem gramGeneralFarEdges_mate_mem {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (x y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,GramGeneralFarComponent p hk x y (.inl S))
    (u : GramWickSlot k) (hu : u.1.1∈gramGeneralFarEdges p hk x y) :
    (W.val.val u).1.1∈gramGeneralFarEdges p hk x y := by
  obtain ⟨b,hb,he⟩ := (mem_gramGeneralFarEdges p hk x y _).mp hu
  obtain ⟨a,ha⟩ := gramGeneralFar_block_clean p W hk x y hxy hx hy hS b hb
  have hclean : u.1.1∈gramCleanSupport p a.val := by
    simpa only [ha,gramDamagedBlockEdges] using he
  have hm := gramCleanSupport_mate_mem p W a.val a.property u hclean
  apply (mem_gramGeneralFarEdges p hk x y _).mpr
  refine ⟨b,hb,?_⟩
  simpa only [ha,gramDamagedBlockEdges] using hm

theorem gramGeneralFarEdges_mate_mem_iff {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (x y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,GramGeneralFarComponent p hk x y (.inl S))
    (u : GramWickSlot k) : (W.val.val u).1.1∈gramGeneralFarEdges p hk x y ↔
      u.1.1∈gramGeneralFarEdges p hk x y := by
  constructor
  · intro hu
    have h := gramGeneralFarEdges_mate_mem p W hk x y hxy hx hy hS (W.val.val u) hu
    rw [W.val.property.1 u] at h
    exact h
  · exact gramGeneralFarEdges_mate_mem p W hk x y hxy hx hy hS u

noncomputable def gramGeneralFarSlotPartition {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p) (u : GramWickSlot k) : Bool :=
  decide (u.1.1∈gramGeneralFarEdges p hk x y)

theorem gramGeneralFarSlotPartition_preserves {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (x y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,GramGeneralFarComponent p hk x y (.inl S)) :
    Wick.PreservesPartition (gramGeneralFarSlotPartition p hk x y) W.val := by
  intro u
  have hi := gramGeneralFarEdges_mate_mem_iff p W hk x y hxy hx hy hS u
  by_cases hu : u.1.1∈gramGeneralFarEdges p hk x y
  · have hm := hi.mpr hu
    simp only [gramGeneralFarSlotPartition,hu,hm,decide_true]
  · have hm : (W.val.val u).1.1∉gramGeneralFarEdges p hk x y := fun h => hu (hi.mp h)
    simp only [gramGeneralFarSlotPartition,hu,hm,decide_false]

noncomputable def gramGeneralFarRestrictedPairings {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (x y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,GramGeneralFarComponent p hk x y (.inl S)) :
    ∀ j : Bool,Wick.Pairing (fun a : Wick.PartitionFiber
      (gramGeneralFarSlotPartition p hk x y) j => a.val.1) :=
  Wick.restrictPartition (gramGeneralFarSlotPartition p hk x y) W.val
    (gramGeneralFarSlotPartition_preserves p W hk x y hxy hx hy hS)

@[simp] theorem gramGeneralFarRestrictedPairings_mate {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (x y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,GramGeneralFarComponent p hk x y (.inl S))
    (j : Bool) (u : Wick.PartitionFiber (gramGeneralFarSlotPartition p hk x y) j) :
    ((gramGeneralFarRestrictedPairings p W hk x y hxy hx hy hS j).val u).val=W.val.val u.val := rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `block_tree` -/

section

/-! # The literal sample-rooted far component is an actual finite tree

Add the single core-side sample to the far component. This retains every
whole original block incidence, and the induced retained graph is a tree.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance farTreeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramSampleRootFarVertices {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (S : Quotient p.sample) (y : GramDamagedVertex p) : Finset (GramDamagedVertex p) :=
  insert (Sum.inl S) (Finset.univ.filter (GramGeneralFarComponent p hk (Sum.inl S) y))

abbrev GramSampleRootFarVertex {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (S : Quotient p.sample) (y : GramDamagedVertex p) :=
  {v : GramDamagedVertex p // v∈gramSampleRootFarVertices p hk S y}

noncomputable def gramSampleRootFarGraph {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (S : Quotient p.sample) (y : GramDamagedVertex p) :
    SimpleGraph (GramSampleRootFarVertex p hk S y) :=
  (gramDamagedSpanningTree p hk).induce {v | v∈gramSampleRootFarVertices p hk S y}

theorem mem_gramSampleRootFarVertices {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (S : Quotient p.sample) (y v : GramDamagedVertex p) :
    v∈gramSampleRootFarVertices p hk S y ↔ v=Sum.inl S ∨ GramGeneralFarComponent p hk (Sum.inl S) y v := by
  simp only [gramSampleRootFarVertices,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]

theorem gramSampleRootFarGraph_isTree {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (S : Quotient p.sample) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (Sum.inl S) y) :
    (gramSampleRootFarGraph p hk S y).IsTree := by
  classical
  refine ⟨?_,(gramDamagedSpanningTree_isTree p hk).isAcyclic.induce _⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let r : GramSampleRootFarVertex p hk S y :=
    ⟨Sum.inl S,Finset.mem_insert_self _ _⟩
  refine ⟨r,?_⟩
  intro v
  rcases (mem_gramSampleRootFarVertices p hk S y v.val).mp v.property with hv|hv
  · have he : v=r := Subtype.ext hv
    subst v
    exact SimpleGraph.Reachable.refl _
  · obtain ⟨q⟩ := hv
    let qT := q.mapLe ((gramDamagedSpanningTree p hk).deleteEdges_le {s(Sum.inl S,y)})
    let w := SimpleGraph.Walk.cons hxy qT
    have hc : ∀ z∈w.support,z∈gramSampleRootFarVertices p hk S y := by
      intro z hz
      change z∈Sum.inl S::qT.support at hz
      rcases List.mem_cons.mp hz with hz|hz
      · exact (mem_gramSampleRootFarVertices p hk S y z).mpr (Or.inl hz)
      · apply (mem_gramSampleRootFarVertices p hk S y z).mpr
        apply Or.inr
        have hzq : z∈q.support := by simpa only [qT,SimpleGraph.Walk.support_mapLe_eq_support] using hz
        exact ⟨q.takeUntil z hzq⟩
    exact ⟨w.induce {z | z∈gramSampleRootFarVertices p hk S y} hc⟩

theorem gramSampleRootFarVertex_card {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (S : Quotient p.sample) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (Sum.inl S) y)
    (hx : GramGeneralBoundaryCore p hk (Sum.inl S)) (hy : ¬GramGeneralBoundaryCore p hk y) :
    Nat.card (GramSampleRootFarVertex p hk S y)=
      (gramGeneralFarSampleClasses p hk (Sum.inl S) y).card+
        (gramGeneralFarBlocks p hk (Sum.inl S) y).card+1 := by
  classical
  have hn : Sum.inl S∉(Finset.univ.filter (GramGeneralFarComponent p hk (Sum.inl S) y)) := by
    intro h
    exact gramGeneralFar_not_core p hk (Sum.inl S) y hxy hx hy _
      (Finset.mem_filter.mp h).2 hx
  have hc : (Finset.univ.filter (GramGeneralFarComponent p hk (Sum.inl S) y)).card=
      (gramGeneralFarSampleClasses p hk (Sum.inl S) y).card+
        (gramGeneralFarBlocks p hk (Sum.inl S) y).card := by
    simp only [gramGeneralFarSampleClasses,gramGeneralFarBlocks,Finset.card_filter,
      Fintype.sum_sum_type]
  change Nat.card (gramSampleRootFarVertices p hk S y)=_
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,gramSampleRootFarVertices,
    Finset.card_insert_of_notMem hn,hc]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `block_euler` -/

section

/-! # Exact sample-rooted component Euler identity

The incidence equivalence keeps the original WHOLE blocks. This geometric
identity is what permits a closed local object to have genuine zero deficit;
no supplied local deficit or arbitrary class gluing is used.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance farEulerQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance farEulerEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

abbrev GramSampleRootFarIncidence {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (S : Quotient p.sample) (y : GramDamagedVertex p) :=
  Σ b : gramGeneralFarBlocks p hk (Sum.inl S) y,gramDamagedBlockSamples p b.val

/-- Every full incidence of a far block occurs in the rooted component,
and conversely every component edge is such an original incidence. -/
noncomputable def gramSampleRootFarIncidenceEdgeEquiv {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (S : Quotient p.sample) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (Sum.inl S) y)
    (hx : GramGeneralBoundaryCore p hk (Sum.inl S)) (hy : ¬GramGeneralBoundaryCore p hk y) :
    GramSampleRootFarIncidence p hk S y≃(gramSampleRootFarGraph p hk S y).edgeSet := by
  classical
  let f : GramSampleRootFarIncidence p hk S y → (gramSampleRootFarGraph p hk S y).edgeSet :=
    fun i => by
      have hb := (mem_gramGeneralFarBlocks p hk (Sum.inl S) y i.1.val).mp i.1.property
      have hG : (gramDamagedGraph p).Adj (Sum.inr i.1.val) (Sum.inl i.2.val) := i.2.property
      have hs := gramGeneralFar_full_neighbor p hk (Sum.inl S) y hxy hx hy _ _ hb hG
      let b : GramSampleRootFarVertex p hk S y :=
        ⟨Sum.inr i.1.val,(mem_gramSampleRootFarVertices p hk S y _).mpr (Or.inr hb)⟩
      let r : GramSampleRootFarVertex p hk S y :=
        ⟨Sum.inl i.2.val,(mem_gramSampleRootFarVertices p hk S y _).mpr hs.symm⟩
      exact ⟨s(r,b),(gramGeneralFar_full_adj_retained p hk
        (Sum.inl S) y hxy hx hy _ _ hb hG).symm⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨b,⟨R,hR⟩⟩ ⟨c,⟨T,hT⟩⟩ h
    have he := congrArg (fun e : (gramSampleRootFarGraph p hk S y).edgeSet =>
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
    have hG := gramDamagedSpanningTree_le p hk h
    rcases u with R|b <;> rcases v with T|c
    · contradiction
    · have hcf : GramGeneralFarComponent p hk (Sum.inl S) y (Sum.inr c) := by
        rcases (mem_gramSampleRootFarVertices p hk S y _).mp hv with he|hf
        · cases he
        · exact hf
      let cb : gramGeneralFarBlocks p hk (Sum.inl S) y :=
        ⟨c,(mem_gramGeneralFarBlocks p hk (Sum.inl S) y c).mpr hcf⟩
      exact ⟨⟨cb,⟨R,hG⟩⟩,Subtype.ext rfl⟩
    · have hbf : GramGeneralFarComponent p hk (Sum.inl S) y (Sum.inr b) := by
        rcases (mem_gramSampleRootFarVertices p hk S y _).mp hu with he|hf
        · cases he
        · exact hf
      let bb : gramGeneralFarBlocks p hk (Sum.inl S) y :=
        ⟨b,(mem_gramGeneralFarBlocks p hk (Sum.inl S) y b).mpr hbf⟩
      refine ⟨⟨bb,⟨T,hG⟩⟩,?_⟩
      apply Subtype.ext
      exact Sym2.eq_swap
    · contradiction

theorem gramGeneralFarEdges_card_sum {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (x y : GramDamagedVertex p) :
    (gramGeneralFarEdges p hk x y).card=
      ∑ b∈gramGeneralFarBlocks p hk x y,(gramDamagedBlockEdges p b).card := by
  apply Finset.card_biUnion
  intro b hb c hc hbc
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact hbc (gramDamagedBlock_mem_unique p W e b c he hf)

/-- The structural clean-block premise is separated so the genuine
isolated CLEAN loop leaf can also use this identity. A sample-containing
far component discharges the premise in the following theorem. -/
theorem gramSampleRootFar_euler_of_clean {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (S : Quotient p.sample) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (Sum.inl S) y)
    (hx : GramGeneralBoundaryCore p hk (Sum.inl S)) (hy : ¬GramGeneralBoundaryCore p hk y)
    (hclean : ∀ b : GramDamagedBlock p,GramGeneralFarComponent p hk (Sum.inl S) y (Sum.inr b) →
      ∃ a : gramCleanAnchorEdges p,b=Sum.inl a) :
    (gramGeneralFarEdges p hk (Sum.inl S) y).card=
      (gramGeneralFarSampleClasses p hk (Sum.inl S) y).card+
        (gramGeneralFarBlocks p hk (Sum.inl S) y).card := by
  have he := (gramSampleRootFarGraph_isTree p hk S y hxy).card_edgeFinset
  have hv := gramSampleRootFarVertex_card p hk S y hxy hx hy
  have hi := Nat.card_congr (gramSampleRootFarIncidenceEdgeEquiv p hk S y hxy hx hy)
  have hsum : Nat.card (GramSampleRootFarIncidence p hk S y)=
      ∑ b∈gramGeneralFarBlocks p hk (Sum.inl S) y,(gramDamagedBlockSamples p b).card := by
    simp only [GramSampleRootFarIncidence,Nat.card_eq_fintype_card,Fintype.card_sigma,
      Fintype.card_coe]
    exact Finset.sum_coe_sort (gramGeneralFarBlocks p hk (Sum.inl S) y)
      (fun b : GramDamagedBlock p => (gramDamagedBlockSamples p b).card)
  have hblock : (∑ b∈gramGeneralFarBlocks p hk (Sum.inl S) y,(gramDamagedBlockSamples p b).card)=
      (gramGeneralFarEdges p hk (Sum.inl S) y).card := by
    rw [gramGeneralFarEdges_card_sum p W hk]
    apply Finset.sum_congr rfl
    intro b hb
    obtain ⟨a,ha⟩ := hclean b ((mem_gramGeneralFarBlocks p hk (Sum.inl S) y b).mp hb)
    subst b
    exact gramCleanSupport_active_card_eq_edges p W a.val a.property
  have hE : (gramSampleRootFarGraph p hk S y).edgeFinset.card=
      Nat.card (gramSampleRootFarGraph p hk S y).edgeSet := by
    rw [SimpleGraph.edgeFinset_card,Nat.card_eq_fintype_card]
  have hV : Fintype.card (GramSampleRootFarVertex p hk S y)=
      Nat.card (GramSampleRootFarVertex p hk S y) := (Nat.card_eq_fintype_card).symm
  rw [hsum,hblock] at hi
  rw [hE,hV,hv] at he
  omega

/-- The actual sample-containing case requires no supplied clean-block
hypothesis: it follows from the literal far-component geometry. -/
theorem gramSampleRootFar_euler {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (S : Quotient p.sample) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (Sum.inl S) y)
    (hx : GramGeneralBoundaryCore p hk (Sum.inl S)) (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ R : Quotient p.sample,GramGeneralFarComponent p hk (Sum.inl S) y (Sum.inl R)) :
    (gramGeneralFarEdges p hk (Sum.inl S) y).card=
      (gramGeneralFarSampleClasses p hk (Sum.inl S) y).card+
        (gramGeneralFarBlocks p hk (Sum.inl S) y).card :=
  gramSampleRootFar_euler_of_clean p W hk S y hxy hx hy
    (fun b hb => gramGeneralFar_block_clean p W hk (Sum.inl S) y hxy hx hy hS b hb)

end EllipsoidFitting.Graph.CompressedLiftGram

end
