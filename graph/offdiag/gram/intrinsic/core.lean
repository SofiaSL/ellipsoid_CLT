import graph.offdiag.gram.intrinsic.bridge_core
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Core

This module collects the following parts, each in its own section:

- `core_geometry`: Actual intrinsic core connectivity and protected low-degree vertices
- `core_excess`: Intrinsic core excess inherits the actual global deficit budget
- `core_spanning_tree`: Any actual spanning tree restricts to the intrinsic core
-/

/-! ## `core_geometry` -/

section

/-! # Actual intrinsic core connectivity and protected low-degree vertices

The induced core need not be a tree. All original simple paths between its
vertices remain in it, so it is connected whenever nonempty. Nonbridge
endpoints have two actual core neighbors; no tree unique-path assertion is
made for this cyclic core.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance intrinsicGeometryQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev GramIntrinsicCoreVertex {k : ℕ} (p : GramWickPattern k) :=
  {v : GramIntrinsicDamagedVertex p // GramIntrinsicBridgeCore p v}

noncomputable def gramIntrinsicCoreGraph {k : ℕ} (p : GramWickPattern k) :
    SimpleGraph (GramIntrinsicCoreVertex p) :=
  (gramIntrinsicDamagedGraph p).induce {v | GramIntrinsicBridgeCore p v}

noncomputable local instance intrinsicGeometryCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- The actual positive-length network has an original incidence. Hence
any core vertex can find a protected vertex, even when its definition has
no preselected root or mark. -/
theorem gramIntrinsicCore_exists_protected {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (v : GramIntrinsicDamagedVertex p) (hv : GramIntrinsicBridgeCore p v) :
    ∃ q : GramIntrinsicDamagedVertex p,GramIntrinsicProtectedVertex p q := by
  let e : Fin k := ⟨0,hk⟩
  let b := gramIntrinsicDamagedBlockOfEdge p e
  have he : e∈gramIntrinsicDamagedBlockEdges p b := gramIntrinsicDamagedBlockOfEdge_mem p e
  have hG : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample e)) (.inr b) :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e he)
  by_cases hb : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample e),Sum.inr b)
  · obtain ⟨q,hq,_⟩ := hv _ _ hG hb
    exact ⟨q,hq⟩
  · exact ⟨_,Or.inr ⟨_,hG,hb⟩⟩

theorem gramIntrinsicCoreGraph_connected {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (hC : ∃ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v) :
    (gramIntrinsicCoreGraph p).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨r,hr⟩ := hC
  let u : GramIntrinsicCoreVertex p := ⟨r,hr⟩
  refine ⟨u,?_⟩
  intro v
  obtain ⟨w,hw⟩ := (gramIntrinsicDamagedGraph_connected p hk).exists_isPath u.val v.val
  have hc : ∀ z∈w.support,GramIntrinsicBridgeCore p z :=
    fun z hz => gramIntrinsicBridgeCore_path_convex p u.property v.property w hw hz
  exact ⟨w.induce {z | GramIntrinsicBridgeCore p z} hc⟩

/-- A core vertex which is not itself protected has two different actual
core neighbors. Positive original length excludes the vacuous edgeless case. -/
theorem gramIntrinsicCoreGraph_degree_ge_two_of_not_protected {k : ℕ}
    (p : GramWickPattern k) (hk : 0 < k) (v : GramIntrinsicCoreVertex p)
    (hv : ¬GramIntrinsicProtectedVertex p v.val) :
    2≤(gramIntrinsicCoreGraph p).degree v := by
  classical
  let G := gramIntrinsicDamagedGraph p
  let H := gramIntrinsicCoreGraph p
  obtain ⟨R,hR⟩ := gramIntrinsicCore_exists_protected p hk v.val v.property
  let b : GramIntrinsicCoreVertex p := ⟨R,gramIntrinsicProtected_mem_core p R hR⟩
  have hvb : v≠b := by
    intro h
    have he : v.val=R := congrArg Subtype.val h
    exact hv (he.symm ▸ hR)
  obtain ⟨w,hw⟩ := (gramIntrinsicCoreGraph_connected p hk ⟨v.val,v.property⟩).exists_isPath v b
  obtain ⟨c,hvc,w',hew⟩ := w.exists_eq_cons_of_ne hvb
  have hvcG : G.Adj v.val c.val := hvc
  have hbr : G.IsBridge s(v.val,c.val) := by
    by_contra hn
    exact hv (Or.inr ⟨c.val,hvcG,hn⟩)
  obtain ⟨Q,hQ,hr⟩ := v.property v.val c.val hvcG hbr
  have hvQ : v.val≠Q := by
    intro h
    exact hv (h.symm ▸ hQ)
  obtain ⟨q,hq⟩ := hr.exists_isPath
  obtain ⟨d,hvd,q',heq⟩ := q.exists_eq_cons_of_ne hvQ
  have hdcore : GramIntrinsicBridgeCore p d := by
    apply gramIntrinsicBridgeCore_path_convex p v.property
      (gramIntrinsicProtected_mem_core p Q hQ)
      (q.mapLe (G.deleteEdges_le {s(v.val,c.val)}))
      (hq.mapLe (G.deleteEdges_le {s(v.val,c.val)}))
    rw [SimpleGraph.Walk.support_mapLe_eq_support,heq]
    simp
  let d' : GramIntrinsicCoreVertex p := ⟨d,hdcore⟩
  have hvdH : H.Adj v d' := (SimpleGraph.deleteEdges_adj.mp hvd).1
  have hdc : d'≠c := by
    intro h
    have hdv : d=c.val := congrArg Subtype.val h
    exact (SimpleGraph.deleteEdges_adj.mp hvd).2 (by simp [hdv])
  have hsub : ({c,d'} : Finset (GramIntrinsicCoreVertex p))⊆H.neighborFinset v := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hz|hz
    · subst z
      simpa only [SimpleGraph.mem_neighborFinset] using hvc
    · have he : z=d' := Finset.mem_singleton.mp hz
      subst z
      simpa only [SimpleGraph.mem_neighborFinset] using hvdH
  have hc := Finset.card_le_card hsub
  simpa [H,hdc.symm] using hc

/-- An original nonbridge endpoint retains two actual core neighbors:
its neighbor along that edge and the first neighbor of an alternative path. -/
theorem gramIntrinsicCoreGraph_degree_ge_two_of_nonbridge {k : ℕ}
    (p : GramWickPattern k) (v : GramIntrinsicCoreVertex p) (u : GramIntrinsicDamagedVertex p)
    (huv : (gramIntrinsicDamagedGraph p).Adj v.val u)
    (hbr : ¬(gramIntrinsicDamagedGraph p).IsBridge s(v.val,u)) :
    2≤(gramIntrinsicCoreGraph p).degree v := by
  classical
  let G := gramIntrinsicDamagedGraph p
  let H := gramIntrinsicCoreGraph p
  have huc : GramIntrinsicBridgeCore p u := gramIntrinsic_nonbridge_end_mem_core p u v.val huv.symm
    (by simpa only [Sym2.eq_swap] using hbr)
  let c : GramIntrinsicCoreVertex p := ⟨u,huc⟩
  have hvc : H.Adj v c := huv
  have hr : (G.deleteEdges {s(v.val,u)}).Reachable v.val u := by
    change ¬¬(G.deleteEdges {s(v.val,u)}).Reachable v.val u at hbr
    exact not_not.mp hbr
  obtain ⟨q,hq⟩ := hr.exists_isPath
  obtain ⟨d,hvd,q',heq⟩ := q.exists_eq_cons_of_ne huv.ne
  have hdcore : GramIntrinsicBridgeCore p d := by
    apply gramIntrinsicBridgeCore_path_convex p v.property huc
      (q.mapLe (G.deleteEdges_le {s(v.val,u)}))
      (hq.mapLe (G.deleteEdges_le {s(v.val,u)}))
    rw [SimpleGraph.Walk.support_mapLe_eq_support,heq]
    simp
  let d' : GramIntrinsicCoreVertex p := ⟨d,hdcore⟩
  have hvdH : H.Adj v d' := (SimpleGraph.deleteEdges_adj.mp hvd).1
  have hdc : d'≠c := by
    intro h
    have hdu : d=u := congrArg Subtype.val h
    exact (SimpleGraph.deleteEdges_adj.mp hvd).2 (by simp [hdu])
  have hsub : ({c,d'} : Finset (GramIntrinsicCoreVertex p))⊆H.neighborFinset v := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hz|hz
    · subst z
      simpa only [SimpleGraph.mem_neighborFinset] using hvc
    · have he : z=d' := Finset.mem_singleton.mp hz
      subst z
      simpa only [SimpleGraph.mem_neighborFinset] using hvdH
  have hc := Finset.card_le_card hsub
  simpa [H,hdc.symm] using hc

theorem gramIntrinsicCoreGraph_low_protected {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (v : GramIntrinsicCoreVertex p) (hv : (gramIntrinsicCoreGraph p).degree v≤1) :
    GramIntrinsicProtectedVertex p v.val := by
  by_contra hn
  have h := gramIntrinsicCoreGraph_degree_ge_two_of_not_protected p hk v hn
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_excess` -/

section

/-! # Intrinsic core excess inherits the actual global deficit budget

Any full spanning tree suffices. Its induced core is a forest, with at most
one edge per core vertex. Every remaining original core edge injects into
the literal omitted edges of that SAME full tree. No tree naturality or
canonical scheme reconstruction is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance intrinsicExcessQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance intrinsicExcessEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _
noncomputable local instance intrinsicExcessCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- A finite forest has at most one edge per vertex, including the empty
case. This conservative form avoids inserting a nonempty hypothesis. -/
private theorem forest_edges_le_vertices {A : Type*} [Fintype A]
    (G : SimpleGraph A) (hG : G.IsAcyclic) : G.edgeFinset.card≤ Fintype.card A := by
  classical
  rcases isEmpty_or_nonempty A with hA|hA
  · let : IsEmpty A := hA
    have he : G.edgeFinset.card=0 := by
      rw [SimpleGraph.edgeFinset_card]
      exact Fintype.card_eq_zero
    omega
  · let : Nonempty A := hA
    obtain ⟨T,hGT,_,htree⟩ := (SimpleGraph.connected_top (V := A)).exists_isTree_le_of_le_of_isAcyclic
      (show G≤(⊤ : SimpleGraph A) from le_top) hG
    have h := Finset.card_le_card (SimpleGraph.edgeFinset_mono hGT)
    have ht := htree.card_edgeFinset
    omega

/-- Restricting vertices cannot invent an original edge outside T. -/
private theorem induced_extra_edges_card_le {A : Type*} [Fintype A]
    (G T : SimpleGraph A) (Q : Set A) [Fintype Q] :
    ((G.induce Q).edgeFinset\(T.induce Q).edgeFinset).card≤
      (G.edgeFinset\T.edgeFinset).card := by
  classical
  let f := (Function.Embedding.subtype (fun v => v∈Q)).sym2Map
  have hs : (((G.induce Q).edgeFinset\(T.induce Q).edgeFinset).map f)⊆
      G.edgeFinset\T.edgeFinset := by
    intro e he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp he
    rcases q with ⟨u,v⟩
    obtain ⟨hG,hT⟩ := Finset.mem_sdiff.mp hq
    change s(u.val,v.val)∈G.edgeFinset\T.edgeFinset
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    · have hG' : G.Adj u.val v.val := (SimpleGraph.mem_edgeFinset (G := G.induce Q)).mp hG
      exact (SimpleGraph.mem_edgeFinset (G := G)).mpr hG'
    · intro h
      have hT' : T.Adj u.val v.val := (SimpleGraph.mem_edgeFinset (G := T)).mp h
      exact hT ((SimpleGraph.mem_edgeFinset (G := T.induce Q)).mpr hT')
  have hc := Finset.card_le_card hs
  rw [Finset.card_map] at hc
  exact hc

/-- This actual core excess bound also covers an empty core. The coordinate
kernel premise is the existing exact generated-minimum condition, rather
than a spectral or counting estimate. -/
theorem gramIntrinsicCoreGraph_edges_le_vertices_add_twice_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k) :
    (gramIntrinsicCoreGraph p).edgeFinset.card≤ Fintype.card (GramIntrinsicCoreVertex p)+
      2*(gramDimensionDeficit p).toNat := by
  classical
  let G := gramIntrinsicDamagedGraph p
  let Q : Set (GramIntrinsicDamagedVertex p) := {v | GramIntrinsicBridgeCore p v}
  let : Fintype Q := intrinsicExcessCoreFintype p
  obtain ⟨T,hTG,hT⟩ := (gramIntrinsicDamagedGraph_connected p hk).exists_isTree_le
  have hledger := gramIntrinsicDamaged_tree_extra_add_loops_le p W hcoord hk T hTG hT
  have he := induced_extra_edges_card_le G T Q
  have hf := forest_edges_le_vertices (T.induce Q) (hT.isAcyclic.induce Q)
  have hle : T.induce Q≤ G.induce Q := by
    intro u v h
    exact hTG h
  have hc := Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono hle)
  change ((G.induce Q).edgeFinset\(T.induce Q).edgeFinset).card+
    (T.induce Q).edgeFinset.card=(gramIntrinsicCoreGraph p).edgeFinset.card at hc
  change (T.induce Q).edgeFinset.card≤ Fintype.card (GramIntrinsicCoreVertex p) at hf
  have he' : ((G.induce Q).edgeFinset\(T.induce Q).edgeFinset).card≤
      (G.edgeFinset\T.edgeFinset).card := by
    convert he using 1 <;> congr 1 <;> ext e <;> simp only [Finset.mem_sdiff]
  change (G.edgeFinset\T.edgeFinset).card+(gramIntrinsicDirtyLoopEdges p).card≤
    2*(gramDimensionDeficit p).toNat at hledger
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_spanning_tree` -/

section

/-! # Any actual spanning tree restricts to the intrinsic core

All omitted original incidences have both endpoints in the canonical core:
every original bridge belongs to every connected spanning subgraph. Core
path convexity also makes the induced part of any spanning tree a tree.
Thus pruning pendants preserves the exact number of omitted incidences.
No canonical spanning-tree selection or insertion naturality is asserted.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance coreTreeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance coreTreeVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- Original bridges cannot be omitted by an actual connected spanning
subgraph. This statement uses the original graph and its actual endpoints. -/
theorem gramIntrinsic_bridge_mem_connected_subgraph {k : ℕ} (p : GramWickPattern k)
    (T : SimpleGraph (GramIntrinsicDamagedVertex p))
    (hT : T≤ gramIntrinsicDamagedGraph p) (hconn : T.Connected)
    (u v : GramIntrinsicDamagedVertex p)
    (hbr : (gramIntrinsicDamagedGraph p).IsBridge s(u,v)) : T.Adj u v :=
  (hbr.anti hT).reachable_iff_adj.mp (hconn u v)

/-- Every actual full spanning tree induces a tree on a nonempty core. -/
theorem gramIntrinsicCore_induced_spanning_tree {k : ℕ} (p : GramWickPattern k)
    (T : SimpleGraph (GramIntrinsicDamagedVertex p))
    (hT : T≤ gramIntrinsicDamagedGraph p) (htree : T.IsTree)
    (v0 : GramIntrinsicCoreVertex p) :
    (T.induce {v | GramIntrinsicBridgeCore p v}).IsTree := by
  refine ⟨?_,htree.isAcyclic.induce _⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨v0,?_⟩
  intro v
  obtain ⟨w,hw⟩ := htree.connected.exists_isPath v0.val v.val
  have hc : ∀ z∈w.support,GramIntrinsicBridgeCore p z := by
    intro z hz
    apply gramIntrinsicBridgeCore_path_convex p v0.property v.property (w.mapLe hT)
      (hw.mapLe hT)
    simpa only [SimpleGraph.Walk.support_mapLe_eq_support] using hz
  exact ⟨w.induce {z | GramIntrinsicBridgeCore p z} hc⟩

/-- The literal omitted-edge count is unchanged by pruning all offcore
vertices. This also retains bridges joining core vertices when present. -/
theorem gramIntrinsicCore_omitted_edges_card {k : ℕ} (p : GramWickPattern k)
    (T : SimpleGraph (GramIntrinsicDamagedVertex p))
    (hT : T≤ gramIntrinsicDamagedGraph p) (hconn : T.Connected) :
    ((gramIntrinsicDamagedGraph p).edgeFinset\T.edgeFinset).card=
      ((gramIntrinsicCoreGraph p).edgeFinset\
        (T.induce {v | GramIntrinsicBridgeCore p v}).edgeFinset).card := by
  classical
  let G := gramIntrinsicDamagedGraph p
  let Q := {v | GramIntrinsicBridgeCore p v}
  have hsupp : (G\T).support⊆Q := by
    intro u hu
    obtain ⟨v,hG,hnotT⟩ := (SimpleGraph.mem_support (G := G\T)).mp hu
    apply gramIntrinsic_nonbridge_end_mem_core p u v hG
    intro hbr
    exact hnotT (gramIntrinsic_bridge_mem_connected_subgraph p T hT hconn u v hbr)
  have hi : (G\T).induce Q=(G.induce Q)\(T.induce Q) := by
    ext a b
    rfl
  have hc := SimpleGraph.card_edgeFinset_induce_of_support_subset hsupp
  have hcN : Nat.card ((G\T).induce Q).edgeSet=Nat.card (G\T).edgeSet := by
    simpa only [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card] using hc
  rw [hi] at hcN
  have hc' : ((G.induce Q)\(T.induce Q)).edgeFinset.card=(G\T).edgeFinset.card := by
    simpa only [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card] using hcN
  simp only [SimpleGraph.edgeFinset_sdiff,G,Q] at hc'
  convert hc'.symm using 1 <;> congr 1 <;> ext e <;>
    simp only [Finset.mem_sdiff,gramIntrinsicCoreGraph,SimpleGraph.edgeFinset,Set.mem_toFinset]; 
    exact and_congr (@Set.mem_toFinset _ _ _ _) Iff.rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
