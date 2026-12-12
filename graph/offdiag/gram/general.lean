import graph.offdiag.gram.core.attachment_marks
import graph.offdiag.gram.core.source
import graph.offdiag.gram.intrinsic.cyclic_ports

/-!
# General

This module collects the following parts, each in its own section:

- `boundary`: A literal vertex boundary retains both sides of every removed incidence
- `boundary_components`: The actual far component is pendant in the FULL damaged graph
- `core_boundary`: Genuine erasure boundaries for arbitrary marked positive-deficit words
-/

/-! ## `boundary` -/

section

/-! # A literal vertex boundary retains both sides of every removed incidence

The old sample boundary is enlarged by both endpoints of each actual
removed damaged incidence. In particular, a removed CLEAN-block endpoint
is retained. No whole-block closure is inferred from sample cleanliness.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance generalBoundaryQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

/-- The same cut-core construction with an arbitrary literal vertex boundary. -/
def GramVertexBoundaryCutCore {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (Q : Finset (GramDamagedVertex p)) (v : GramDamagedVertex p) : Prop :=
  ∀ x y : GramDamagedVertex p,(gramDamagedSpanningTree p hk).Adj x y →
    ∃ q∈Q,((gramDamagedSpanningTree p hk).deleteEdges {s(x,y)}).Reachable v q

noncomputable def gramRemovedIncidenceVertices {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Finset (GramDamagedVertex p) :=
  (gramDamagedExtraIncidences p hk).biUnion (fun i => {Sum.inl i.2.val,Sum.inr i.1})

noncomputable def gramGeneralBoundaryVertices {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Finset (GramDamagedVertex p) :=
  (gramEnrichedBoundaryClasses p hk).image Sum.inl∪gramRemovedIncidenceVertices p hk

abbrev GramGeneralBoundaryCore {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (v : GramDamagedVertex p) : Prop :=
  GramVertexBoundaryCutCore p hk (gramGeneralBoundaryVertices p hk) v

theorem gramVertexBoundaryCutCore_boundary_mem {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (Q : Finset (GramDamagedVertex p)) (q : GramDamagedVertex p) (hq : q∈Q) :
    GramVertexBoundaryCutCore p hk Q q := by
  intro x y _
  exact ⟨q,hq,SimpleGraph.Reachable.refl _⟩

theorem gramVertexBoundaryCutCore_mono {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    {Q R : Finset (GramDamagedVertex p)} (hQR : Q⊆R) {v : GramDamagedVertex p}
    (hv : GramVertexBoundaryCutCore p hk Q v) : GramVertexBoundaryCutCore p hk R v := by
  intro x y hxy
  obtain ⟨q,hq,hr⟩ := hv x y hxy
  exact ⟨q,hQR hq,hr⟩

theorem gramGeneralBoundaryVertices_sample_mem {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (S : Quotient p.sample) (hS : S∈gramEnrichedBoundaryClasses p hk) :
    Sum.inl S∈gramGeneralBoundaryVertices p hk :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨S,hS,rfl⟩)

theorem gramGeneralBoundaryVertices_extra_endpoints {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (i : GramDamagedIncidence p) (hi : i∈gramDamagedExtraIncidences p hk) :
    Sum.inl i.2.val∈gramGeneralBoundaryVertices p hk ∧
      Sum.inr i.1∈gramGeneralBoundaryVertices p hk := by
  constructor
  · apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_insert_self _ _⟩
  · apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

theorem gramRemovedIncidenceVertices_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramRemovedIncidenceVertices p hk).card≤4*(gramDimensionDeficit p).toNat := by
  have hlocal (i : GramDamagedIncidence p) :
      ({Sum.inl i.2.val,Sum.inr i.1} : Finset (GramDamagedVertex p)).card≤2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le
      (Sum.inl i.2.val : GramDamagedVertex p) ({Sum.inr i.1} : Finset (GramDamagedVertex p))
  have hsum : (∑ i∈gramDamagedExtraIncidences p hk,
      ({Sum.inl i.2.val,Sum.inr i.1} : Finset (GramDamagedVertex p)).card)≤
        2*(gramDamagedExtraIncidences p hk).card := by
    calc
      _≤∑ _i∈gramDamagedExtraIncidences p hk,2 := Finset.sum_le_sum (fun i _ => hlocal i)
      _=_ := by simp [Nat.mul_comm]
  have h := Finset.card_biUnion_le (s := gramDamagedExtraIncidences p hk)
    (t := fun i : GramDamagedIncidence p => ({Sum.inl i.2.val,Sum.inr i.1} : Finset (GramDamagedVertex p)))
  have he := gramDamagedExtraIncidences_card_le_two_deficit p W hk
  exact h.trans (hsum.trans (by omega))

theorem gramGeneralBoundaryVertices_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramGeneralBoundaryVertices p hk).card≤20*(gramDimensionDeficit p).toNat+2 := by
  have h := Finset.card_union_le ((gramEnrichedBoundaryClasses p hk).image
      (Sum.inl : Quotient p.sample → GramDamagedVertex p)) (gramRemovedIncidenceVertices p hk)
  have hi : ((gramEnrichedBoundaryClasses p hk).image
      (Sum.inl : Quotient p.sample → GramDamagedVertex p)).card≤
        (gramEnrichedBoundaryClasses p hk).card := Finset.card_image_le
  have hb := gramEnrichedBoundaryClasses_card_le p W hk
  have hr := gramRemovedIncidenceVertices_card_le p W hk
  change (gramGeneralBoundaryVertices p hk).card≤_ at h
  omega

theorem gramGeneralBoundaryCore_of_enrichedCore {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) {v : GramDamagedVertex p}
    (hv : GramBoundaryCutCore p hk (gramEnrichedBoundaryClasses p hk) v) :
    GramGeneralBoundaryCore p hk v := by
  intro x y hxy
  obtain ⟨S,hS,hr⟩ := hv x y hxy
  exact ⟨Sum.inl S,gramGeneralBoundaryVertices_sample_mem p hk S hS,hr⟩

theorem gramGeneralBoundaryVertices_nonempty {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    (gramGeneralBoundaryVertices p hk).Nonempty := by
  obtain ⟨S,hS⟩ := gramEnrichedBoundaryClasses_nonempty p hk
  exact ⟨Sum.inl S,gramGeneralBoundaryVertices_sample_mem p hk S hS⟩

/-- Every original simple path between two core vertices stays in the core. -/
theorem gramVertexBoundaryCutCore_path_convex {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (Q : Finset (GramDamagedVertex p)) {u v z : GramDamagedVertex p}
    (hu : GramVertexBoundaryCutCore p hk Q u) (hv : GramVertexBoundaryCutCore p hk Q v)
    (w : (gramDamagedSpanningTree p hk).Walk u v) (hw : w.IsPath) (hz : z∈w.support) :
    GramVertexBoundaryCutCore p hk Q z := by
  intro x y hxy
  by_contra hn
  push Not at hn
  obtain ⟨q,hq,hqu⟩ := hu x y hxy
  obtain ⟨r,hr,hrv⟩ := hv x y hxy
  have huN : ¬((gramDamagedSpanningTree p hk).deleteEdges {s(x,y)}).Reachable u z :=
    fun h => hn q hq (h.symm.trans hqu)
  have hvN : ¬((gramDamagedSpanningTree p hk).deleteEdges {s(x,y)}).Reachable v z :=
    fun h => hn r hr (h.symm.trans hrv)
  have htwo := graphHull_walk_cut_count_ge_two _ w hz huN hvN
  have hone := hw.isTrail.count_edges_le_one s(x,y)
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `boundary_components` -/

section

/-! # The actual far component is pendant in the FULL damaged graph

Both removed endpoints lie in the boundary, so no full-graph extra edge
can touch the far component. The only full-graph exit is the chosen literal
tree bridge. These are derived geometric facts, not supplied closure data.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance generalFarQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance generalFarEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

def GramGeneralFarComponent {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y v : GramDamagedVertex p) : Prop :=
  ((gramDamagedSpanningTree p hk).deleteEdges {s(x,y)}).Reachable y v

theorem gramGeneralFar_not_core {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p) (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (v : GramDamagedVertex p) (hv : GramGeneralFarComponent p hk x y v) :
    ¬GramGeneralBoundaryCore p hk v := by
  classical
  intro hvc
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
    (gramDamagedSpanningTree_isTree p hk).isAcyclic hxy
  have hsep := SimpleGraph.isBridge_iff.mp hbr
  have hnv : ¬((gramDamagedSpanningTree p hk).deleteEdges {s(x,y)}).Reachable x v :=
    fun h => hsep (h.trans hv.symm)
  obtain ⟨w,hw⟩ := (gramDamagedSpanningTree_isTree p hk).connected.exists_isPath x v
  have he := w.mem_edges_of_not_reachable_deleteEdges hnv
  exact hy (gramVertexBoundaryCutCore_path_convex p hk (gramGeneralBoundaryVertices p hk)
    hx hvc w hw (w.snd_mem_support_of_mem_edges he))

theorem gramGeneralFar_not_boundary {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p) (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (v : GramDamagedVertex p) (hv : GramGeneralFarComponent p hk x y v) :
    v∉gramGeneralBoundaryVertices p hk := by
  intro hq
  exact gramGeneralFar_not_core p hk x y hxy hx hy v hv
    (gramVertexBoundaryCutCore_boundary_mem p hk _ v hq)

/-- Both actual endpoints of ANY extra graph edge belong to the boundary. -/
theorem gramGeneralBoundaryVertices_of_extra_adj {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (u v : GramDamagedVertex p) (huv : (gramDamagedGraph p).Adj u v)
    (hn : ¬(gramDamagedSpanningTree p hk).Adj u v) :
    u∈gramGeneralBoundaryVertices p hk ∧ v∈gramGeneralBoundaryVertices p hk := by
  classical
  rcases u with S|b <;> rcases v with R|c
  · contradiction
  · let i : GramDamagedIncidence p := ⟨c,⟨S,huv⟩⟩
    have hi : i∈gramDamagedExtraIncidences p hk := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩
      · exact SimpleGraph.mem_edgeFinset.mpr huv
      · exact fun h => hn (SimpleGraph.mem_edgeFinset.mp h)
    exact gramGeneralBoundaryVertices_extra_endpoints p hk i hi
  · let i : GramDamagedIncidence p := ⟨b,⟨R,huv⟩⟩
    have hi : i∈gramDamagedExtraIncidences p hk := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩
      · exact SimpleGraph.mem_edgeFinset.mpr huv.symm
      · exact fun h => hn (SimpleGraph.mem_edgeFinset.mp h).symm
    exact (gramGeneralBoundaryVertices_extra_endpoints p hk i hi).symm
  · contradiction

theorem gramGeneralFar_full_adj_retained {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p) (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (u v : GramDamagedVertex p) (hu : GramGeneralFarComponent p hk x y u)
    (huv : (gramDamagedGraph p).Adj u v) : (gramDamagedSpanningTree p hk).Adj u v := by
  by_contra hn
  exact gramGeneralFar_not_boundary p hk x y hxy hx hy u hu
    (gramGeneralBoundaryVertices_of_extra_adj p hk u v huv hn).1

/-- Every full-graph neighbor stays far or is the ONE core endpoint x. -/
theorem gramGeneralFar_full_neighbor {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p) (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (u v : GramDamagedVertex p) (hu : GramGeneralFarComponent p hk x y u)
    (huv : (gramDamagedGraph p).Adj u v) : GramGeneralFarComponent p hk x y v ∨ v=x := by
  classical
  have hT := gramGeneralFar_full_adj_retained p hk x y hxy hx hy u v hu huv
  by_cases he : s(u,v)=s(x,y)
  · rcases Sym2.eq_iff.mp he with ⟨hux,_⟩|⟨_,hvx⟩
    · exact False.elim (gramGeneralFar_not_core p hk x y hxy hx hy u hu (hux.symm ▸ hx))
    · exact Or.inr hvx
  · apply Or.inl
    exact hu.trans (SimpleGraph.deleteEdges_adj.mpr ⟨hT,by simpa only [Set.mem_singleton_iff] using he⟩).reachable

/-- Cutting the same original bridge in the FULL graph leaves the far
component closed; no removed incidence can provide an alternative exit. -/
theorem gramGeneralFar_full_cut_neighbor {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p) (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (u v : GramDamagedVertex p) (hu : GramGeneralFarComponent p hk x y u)
    (huv : ((gramDamagedGraph p).deleteEdges {s(x,y)}).Adj u v) :
    GramGeneralFarComponent p hk x y v := by
  have ht := gramGeneralFar_full_adj_retained p hk x y hxy hx hy u v hu
    (SimpleGraph.deleteEdges_adj.mp huv).1
  exact hu.trans (SimpleGraph.deleteEdges_adj.mpr
    ⟨ht,(SimpleGraph.deleteEdges_adj.mp huv).2⟩).reachable

/-- The actual retained-tree far component is EXACTLY the full-graph far
component after deleting the literal same bridge. This licenses a full
original cyclic trace, rather than an assumed selected-piece coverage. -/
theorem gramGeneralFar_iff_full_cut_reachable {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p) (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (v : GramDamagedVertex p) : GramGeneralFarComponent p hk x y v ↔
      ((gramDamagedGraph p).deleteEdges {s(x,y)}).Reachable y v := by
  constructor
  · intro h
    apply h.mono
    intro u v huv
    exact SimpleGraph.deleteEdges_adj.mpr
      ⟨gramDamagedSpanningTree_le p hk (SimpleGraph.deleteEdges_adj.mp huv).1,
        (SimpleGraph.deleteEdges_adj.mp huv).2⟩
  · rintro ⟨w⟩
    have hprop : ∀ (u v : GramDamagedVertex p)
        (q : ((gramDamagedGraph p).deleteEdges {s(x,y)}).Walk u v),
        GramGeneralFarComponent p hk x y u → GramGeneralFarComponent p hk x y v := by
      intro u v q
      induction q with
      | nil => exact id
      | @cons u a v hua q ih =>
        intro hu
        exact ih (gramGeneralFar_full_cut_neighbor p hk x y hxy hx hy u a hu hua)
    exact hprop y v w (SimpleGraph.Reachable.refl _)

/-- If the far component contains any sample, each of its blocks has a
sample neighbor in that same component. Isolated dirty loop leaves are
therefore excluded without assuming that such decorations do not exist. -/
theorem gramGeneralFar_block_has_sample_neighbor {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p)
    (hS : ∃ S : Quotient p.sample,GramGeneralFarComponent p hk x y (.inl S))
    (b : GramDamagedBlock p) (hb : GramGeneralFarComponent p hk x y (.inr b)) :
    ∃ S : Quotient p.sample,GramGeneralFarComponent p hk x y (.inl S) ∧
      (gramDamagedGraph p).Adj (.inl S) (.inr b) := by
  obtain ⟨S,hS⟩ := hS
  have hr := hb.symm.trans hS
  obtain ⟨w,hw⟩ := hr.exists_isPath
  have hne : (Sum.inr b : GramDamagedVertex p)≠Sum.inl S := by intro h;cases h
  obtain ⟨v,hbv,w',hew⟩ := w.exists_eq_cons_of_ne hne
  have hG := gramDamagedSpanningTree_le p hk (SimpleGraph.deleteEdges_adj.mp hbv).1
  have hv := hb.trans hbv.reachable
  rcases v with R|c
  · exact ⟨R,hv,hG.symm⟩
  · contradiction

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_boundary` -/

section

/-! # Genuine erasure boundaries for arbitrary marked positive-deficit words

Enriched attachments need not be empty. A positive actual deficit supplies
a core vertex; dirty block incidences have both endpoints in the core.
Consequently every core-block/offcore-sample boundary is truly clean.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance allCoreBoundaryQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance allCoreBoundaryCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- The attachment-free argument is only needed when there is no actual
attachment already witnessing a core vertex. -/
theorem gramIntrinsicCore_nonempty_of_positive_deficit_general {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0< k)
    (hδ : 0< gramDimensionDeficit p) : Nonempty (GramIntrinsicCoreVertex p) := by
  classical
  by_cases hA : gramIntrinsicCoreAttachments p=∅
  · exact gramIntrinsicCore_nonempty_of_positive_deficit p W hcoord hk hA hδ
  · obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    exact ⟨v⟩

/-- Even at a genuine dirty loop, its only sample neighbor belongs to the
canonical protected core. No empty-attachment premise is used. -/
theorem gramIntrinsicDirtyBlock_sample_neighbor_mem_core {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0< k)
    (d : gramIntrinsicDirtyOriginalEdges p) (S : Quotient p.sample)
    (hS : (gramIntrinsicDamagedGraph p).Adj (.inr (.inr d)) (.inl S)) :
    GramIntrinsicBridgeCore p (.inl S) := by
  classical
  change S∈gramActiveSamples p {d.val} at hS
  rw [gramIntrinsic_single_edge_active] at hS
  simp only [Finset.mem_insert,Finset.mem_singleton] at hS
  by_cases hloop : Quotient.mk p.sample d.val=
      Quotient.mk p.sample (nextIndex d.val)
  · have hc := gramIntrinsicDirtyLoop_sample_mem_core p W hcoord hk d hloop
    rcases hS with rfl|rfl
    · exact hc
    · exact hloop ▸ hc
  · have hc := gramIntrinsicDirty_nonloop_endpoints_mem_core p W d hloop
    rcases hS with rfl|rfl
    · exact hc.1
    · exact hc.2

/-- An actual boundary with an offcore sample can never be a dirty block.
This supplies the genuine clean block required by whole-unit erasure. -/
theorem gramIntrinsicCore_block_offsample_is_clean {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0< k)
    (b : GramIntrinsicDamagedBlock p) (S : Quotient p.sample)
    (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr b) (.inl S))
    (hS : ¬GramIntrinsicBridgeCore p (.inl S)) :
    ∃ B : GramIntrinsicCleanBlocks p,b=.inl B := by
  cases b with
  | inl B => exact ⟨B,rfl⟩
  | inr d =>
    exact False.elim (hS (gramIntrinsicDirtyBlock_sample_neighbor_mem_core p W hcoord hk d S hBS))

end EllipsoidFitting.Graph.CompressedLiftGram

end
