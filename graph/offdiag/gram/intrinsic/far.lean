import graph.offdiag.gram.intrinsic.core

/-!
# Far

This module collects the following parts, each in its own section:

- `far_components`: Literal bridge components outside the canonical intrinsic core
- `far_slots`: Actual original-slot closure of a canonical intrinsic branch
- `far_tree`: A sample-rooted intrinsic far component is an actual finite tree
- `far_euler`: Exact Euler identity for an actual intrinsic sample-rooted branch
-/

/-! ## `far_components` -/

section

/-! # Literal bridge components outside the canonical intrinsic core

A boundary incidence is an actual bridge. Its entire far component is
outside the canonical core and has only intrinsic clean blocks. No chosen
spanning tree or supplied stability/closure data is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance intrinsicFarQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

def GramIntrinsicFarComponent {k : ℕ} (p : GramWickPattern k)
    (x y v : GramIntrinsicDamagedVertex p) : Prop :=
  ((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Reachable y v

theorem gramIntrinsicCore_boundary_isBridge {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) (hxy : (gramIntrinsicDamagedGraph p).Adj x y)
    (hy : ¬GramIntrinsicBridgeCore p y) : (gramIntrinsicDamagedGraph p).IsBridge s(x,y) := by
  by_contra hn
  apply hy
  exact gramIntrinsic_nonbridge_end_mem_core p y x hxy.symm (by simpa only [Sym2.eq_swap] using hn)

theorem gramIntrinsicFar_not_core {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramIntrinsicDamagedVertex p) (hxy : (gramIntrinsicDamagedGraph p).Adj x y)
    (hx : GramIntrinsicBridgeCore p x) (hy : ¬GramIntrinsicBridgeCore p y)
    (v : GramIntrinsicDamagedVertex p) (hv : GramIntrinsicFarComponent p x y v) :
    ¬GramIntrinsicBridgeCore p v := by
  intro hvc
  have hbr := gramIntrinsicCore_boundary_isBridge p x y hxy hy
  have hsep := SimpleGraph.isBridge_iff.mp hbr
  have hnv : ¬((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Reachable x v :=
    fun h => hsep (h.trans hv.symm)
  obtain ⟨w,hw⟩ := (gramIntrinsicDamagedGraph_connected p hk).exists_isPath x v
  have he := w.mem_edges_of_not_reachable_deleteEdges hnv
  exact hy (gramIntrinsicBridgeCore_path_convex p hx hvc w hw (w.snd_mem_support_of_mem_edges he))

theorem gramIntrinsicFar_not_protected {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramIntrinsicDamagedVertex p) (hxy : (gramIntrinsicDamagedGraph p).Adj x y)
    (hx : GramIntrinsicBridgeCore p x) (hy : ¬GramIntrinsicBridgeCore p y)
    (v : GramIntrinsicDamagedVertex p) (hv : GramIntrinsicFarComponent p x y v) :
    ¬GramIntrinsicProtectedVertex p v := by
  intro h
  exact gramIntrinsicFar_not_core p hk x y hxy hx hy v hv (gramIntrinsicProtected_mem_core p v h)

theorem gramIntrinsicFar_block_clean {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramIntrinsicDamagedVertex p) (hxy : (gramIntrinsicDamagedGraph p).Adj x y)
    (hx : GramIntrinsicBridgeCore p x) (hy : ¬GramIntrinsicBridgeCore p y)
    (b : GramIntrinsicDamagedBlock p) (hb : GramIntrinsicFarComponent p x y (.inr b)) :
    ∃ B : GramIntrinsicCleanBlocks p,b=Sum.inl B := by
  cases b with
  | inl B => exact ⟨B,rfl⟩
  | inr d =>
    exact False.elim (gramIntrinsicFar_not_core p hk x y hxy hx hy _ hb
      (gramIntrinsicDirtyBlock_mem_core p d))

theorem gramIntrinsicFar_full_neighbor {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramIntrinsicDamagedVertex p) (hxy : (gramIntrinsicDamagedGraph p).Adj x y)
    (hx : GramIntrinsicBridgeCore p x) (hy : ¬GramIntrinsicBridgeCore p y)
    (u v : GramIntrinsicDamagedVertex p) (hu : GramIntrinsicFarComponent p x y u)
    (huv : (gramIntrinsicDamagedGraph p).Adj u v) : GramIntrinsicFarComponent p x y v ∨ v=x := by
  by_cases he : s(u,v)=s(x,y)
  · rcases Sym2.eq_iff.mp he with ⟨hux,_⟩|⟨_,hvx⟩
    · exact False.elim (gramIntrinsicFar_not_core p hk x y hxy hx hy u hu (hux.symm ▸ hx))
    · exact Or.inr hvx
  · exact Or.inl (hu.trans (SimpleGraph.deleteEdges_adj.mpr
      ⟨huv,by simpa only [Set.mem_singleton_iff] using he⟩).reachable)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `far_slots` -/

section

/-! # Actual original-slot closure of a canonical intrinsic branch

The full far-block union consists of genuine intrinsic clean twin blocks.
Original coordinate preservation keeps its original Wick mates in precisely
that same union, without adding local independent matchings.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance intrinsicFarSlotQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramIntrinsicCleanBlock_edge_port_mem {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (e : Fin k)
    (he : e∈gramIntrinsicCleanBlockEdges p B) (u : Fin 2) :
    Quotient.mk p.coordinate (e,u)∈B.val := by
  rw [←gramIntrinsicCleanBlock_edge_pair p B e he]
  fin_cases u
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem gramIntrinsicCleanBlockEdges_mate_mem {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (u : GramWickSlot k) (hu : u.1.1∈gramIntrinsicCleanBlockEdges p B) :
    (W.val.val u).1.1∈gramIntrinsicCleanBlockEdges p B := by
  have hC := gramIntrinsicCleanBlock_edge_port_mem p B u.1.1 hu (gramFactorCoordinate u.1).2
  have hmate := congrArg Prod.snd (W.property u)
  change Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val u).1)=
    Quotient.mk p.coordinate (gramFactorCoordinate u.1) at hmate
  have hCm : Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val u).1)∈B.val := by
    rw [hmate]
    exact hC
  rw [gramIntrinsicCleanBlockEdges_eq_support p B _ hCm]
  exact (mem_coordinateEdgeSupport_iff_exists p _ _).mpr ⟨(gramFactorCoordinate (W.val.val u).1).2,rfl⟩

noncomputable def gramIntrinsicFarBlocks {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) : Finset (GramIntrinsicDamagedBlock p) :=
  Finset.univ.filter (fun b => GramIntrinsicFarComponent p x y (.inr b))

noncomputable def gramIntrinsicFarSampleClasses {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) : Finset (Quotient p.sample) :=
  Finset.univ.filter (fun S => GramIntrinsicFarComponent p x y (.inl S))

noncomputable def gramIntrinsicFarEdges {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) : Finset (Fin k) :=
  (gramIntrinsicFarBlocks p x y).biUnion (gramIntrinsicDamagedBlockEdges p)

theorem mem_gramIntrinsicFarBlocks {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) (b : GramIntrinsicDamagedBlock p) :
    b∈gramIntrinsicFarBlocks p x y ↔ GramIntrinsicFarComponent p x y (.inr b) := by
  simp only [gramIntrinsicFarBlocks,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mem_gramIntrinsicFarSampleClasses {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) (S : Quotient p.sample) :
    S∈gramIntrinsicFarSampleClasses p x y ↔ GramIntrinsicFarComponent p x y (.inl S) := by
  simp only [gramIntrinsicFarSampleClasses,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mem_gramIntrinsicFarEdges {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) (e : Fin k) : e∈gramIntrinsicFarEdges p x y ↔
    ∃ b : GramIntrinsicDamagedBlock p,GramIntrinsicFarComponent p x y (.inr b) ∧
      e∈gramIntrinsicDamagedBlockEdges p b := by
  simp only [gramIntrinsicFarEdges,Finset.mem_biUnion,mem_gramIntrinsicFarBlocks]

/-- The union of whole supports is exactly the actual block address
predicate, so an original chronological interval can be identified without
assuming its coverage of the component. -/
theorem mem_gramIntrinsicFarEdges_iff_blockOfEdge {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (x y : GramIntrinsicDamagedVertex p) (e : Fin k) :
    e∈gramIntrinsicFarEdges p x y ↔
      GramIntrinsicFarComponent p x y (Sum.inr (gramIntrinsicDamagedBlockOfEdge p e)) := by
  constructor
  · intro he
    obtain ⟨b,hb,hem⟩ := (mem_gramIntrinsicFarEdges p x y e).mp he
    have h := gramIntrinsicDamagedBlock_mem_unique p W e b (gramIntrinsicDamagedBlockOfEdge p e)
      hem (gramIntrinsicDamagedBlockOfEdge_mem p e)
    exact h ▸ hb
  · intro he
    exact (mem_gramIntrinsicFarEdges p x y e).mpr
      ⟨gramIntrinsicDamagedBlockOfEdge p e,he,gramIntrinsicDamagedBlockOfEdge_mem p e⟩

theorem gramIntrinsicFarEdges_mate_mem {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (x y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj x y)
    (hx : GramIntrinsicBridgeCore p x) (hy : ¬GramIntrinsicBridgeCore p y)
    (u : GramWickSlot k) (hu : u.1.1∈gramIntrinsicFarEdges p x y) :
    (W.val.val u).1.1∈gramIntrinsicFarEdges p x y := by
  obtain ⟨b,hb,he⟩ := (mem_gramIntrinsicFarEdges p x y _).mp hu
  obtain ⟨B,rfl⟩ := gramIntrinsicFar_block_clean p hk x y hxy hx hy b hb
  exact (mem_gramIntrinsicFarEdges p x y _).mpr
    ⟨.inl B,hb,gramIntrinsicCleanBlockEdges_mate_mem p W B u he⟩

theorem gramIntrinsicFarEdges_mate_mem_iff {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (x y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj x y)
    (hx : GramIntrinsicBridgeCore p x) (hy : ¬GramIntrinsicBridgeCore p y)
    (u : GramWickSlot k) : (W.val.val u).1.1∈gramIntrinsicFarEdges p x y ↔
      u.1.1∈gramIntrinsicFarEdges p x y := by
  constructor
  · intro hu
    have h := gramIntrinsicFarEdges_mate_mem p W hk x y hxy hx hy (W.val.val u) hu
    rw [W.val.property.1 u] at h
    exact h
  · exact gramIntrinsicFarEdges_mate_mem p W hk x y hxy hx hy u

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `far_tree` -/

section

/-! # A sample-rooted intrinsic far component is an actual finite tree

The vertex set is the actual deleted-bridge component together with its
single core-side sample. The graph is induced from the FULL intrinsic
graph, so every whole intrinsic clean block keeps all original incidences.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance intrinsicFarTreeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramIntrinsicSampleRootFarVertices {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (y : GramIntrinsicDamagedVertex p) :
    Finset (GramIntrinsicDamagedVertex p) :=
  insert (Sum.inl S) (Finset.univ.filter (GramIntrinsicFarComponent p (Sum.inl S) y))

abbrev GramIntrinsicSampleRootFarVertex {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (y : GramIntrinsicDamagedVertex p) :=
  {v : GramIntrinsicDamagedVertex p // v∈gramIntrinsicSampleRootFarVertices p S y}

noncomputable def gramIntrinsicSampleRootFarGraph {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (y : GramIntrinsicDamagedVertex p) :
    SimpleGraph (GramIntrinsicSampleRootFarVertex p S y) :=
  (gramIntrinsicDamagedGraph p).induce {v | v∈gramIntrinsicSampleRootFarVertices p S y}

theorem mem_gramIntrinsicSampleRootFarVertices {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (y v : GramIntrinsicDamagedVertex p) :
    v∈gramIntrinsicSampleRootFarVertices p S y ↔
      v=Sum.inl S ∨ GramIntrinsicFarComponent p (Sum.inl S) y v := by
  simp only [gramIntrinsicSampleRootFarVertices,Finset.mem_insert,Finset.mem_filter,
    Finset.mem_univ,true_and]

/-- The retained original graph is connected before any tree is chosen. -/
theorem gramIntrinsicSampleRootFarGraph_connected {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (Sum.inl S) y) :
    (gramIntrinsicSampleRootFarGraph p S y).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let r : GramIntrinsicSampleRootFarVertex p S y :=
    ⟨Sum.inl S,Finset.mem_insert_self _ _⟩
  refine ⟨r,?_⟩
  intro v
  rcases (mem_gramIntrinsicSampleRootFarVertices p S y v.val).mp v.property with hv|hv
  · have he : v=r := Subtype.ext hv
    subst v
    exact SimpleGraph.Reachable.refl _
  · obtain ⟨q⟩ := hv
    let qG := q.mapLe ((gramIntrinsicDamagedGraph p).deleteEdges_le {s(Sum.inl S,y)})
    let w := SimpleGraph.Walk.cons hxy qG
    have hc : ∀ z∈w.support,z∈gramIntrinsicSampleRootFarVertices p S y := by
      intro z hz
      change z∈Sum.inl S::qG.support at hz
      rcases List.mem_cons.mp hz with hz|hz
      · exact (mem_gramIntrinsicSampleRootFarVertices p S y z).mpr (Or.inl hz)
      · apply (mem_gramIntrinsicSampleRootFarVertices p S y z).mpr
        apply Or.inr
        have hzq : z∈q.support := by
          simpa only [qG,SimpleGraph.Walk.support_mapLe_eq_support] using hz
        exact ⟨q.takeUntil z hzq⟩
    exact ⟨w.induce {z | z∈gramIntrinsicSampleRootFarVertices p S y} hc⟩

/-- Every retained incidence has a far endpoint and hence is an original
bridge. It therefore lies in any full spanning tree; no discarded cycle
or supplied local acyclicity premise is used. -/
theorem gramIntrinsicSampleRootFarGraph_isTree {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (S : Quotient p.sample) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (Sum.inl S) y)
    (hx : GramIntrinsicBridgeCore p (Sum.inl S)) (hy : ¬GramIntrinsicBridgeCore p y) :
    (gramIntrinsicSampleRootFarGraph p S y).IsTree := by
  classical
  obtain ⟨T,hT,htree⟩ := (gramIntrinsicDamagedGraph_connected p hk).exists_isTree_le
  have hsub : gramIntrinsicSampleRootFarGraph p S y≤
      T.induce {v | v∈gramIntrinsicSampleRootFarVertices p S y} := by
    intro u v huv
    have hG : (gramIntrinsicDamagedGraph p).Adj u.val v.val := huv
    have hfar : GramIntrinsicFarComponent p (Sum.inl S) y u.val ∨
        GramIntrinsicFarComponent p (Sum.inl S) y v.val := by
      rcases (mem_gramIntrinsicSampleRootFarVertices p S y u.val).mp u.property with hu|hu
      · rcases (mem_gramIntrinsicSampleRootFarVertices p S y v.val).mp v.property with hv|hv
        · exact False.elim (huv.ne (Subtype.ext (hu.trans hv.symm)))
        · exact Or.inr hv
      · exact Or.inl hu
    have hbr : (gramIntrinsicDamagedGraph p).IsBridge s(u.val,v.val) := by
      by_contra hn
      rcases hfar with hu|hv
      · exact gramIntrinsicFar_not_core p hk (Sum.inl S) y hxy hx hy u.val hu
          (gramIntrinsic_nonbridge_end_mem_core p u.val v.val hG hn)
      · exact gramIntrinsicFar_not_core p hk (Sum.inl S) y hxy hx hy v.val hv
          (gramIntrinsic_nonbridge_end_mem_core p v.val u.val hG.symm
            (by simpa only [Sym2.eq_swap] using hn))
    exact gramIntrinsic_bridge_mem_connected_subgraph p T hT htree.connected u.val v.val hbr
  exact ⟨gramIntrinsicSampleRootFarGraph_connected p S y hxy,
    (htree.isAcyclic.induce _).anti hsub⟩

theorem gramIntrinsicSampleRootFarVertex_card {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (S : Quotient p.sample) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (Sum.inl S) y)
    (hx : GramIntrinsicBridgeCore p (Sum.inl S)) (hy : ¬GramIntrinsicBridgeCore p y) :
    Nat.card (GramIntrinsicSampleRootFarVertex p S y)=
      (gramIntrinsicFarSampleClasses p (Sum.inl S) y).card+
        (gramIntrinsicFarBlocks p (Sum.inl S) y).card+1 := by
  classical
  have hn : Sum.inl S∉(Finset.univ.filter (GramIntrinsicFarComponent p (Sum.inl S) y)) := by
    intro h
    exact gramIntrinsicFar_not_core p hk (Sum.inl S) y hxy hx hy _
      (Finset.mem_filter.mp h).2 hx
  have hc : (Finset.univ.filter (GramIntrinsicFarComponent p (Sum.inl S) y)).card=
      (gramIntrinsicFarSampleClasses p (Sum.inl S) y).card+
        (gramIntrinsicFarBlocks p (Sum.inl S) y).card := by
    simp only [gramIntrinsicFarSampleClasses,gramIntrinsicFarBlocks,Finset.card_filter,
      Fintype.sum_sum_type]
  change Nat.card (gramIntrinsicSampleRootFarVertices p S y)=_
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,gramIntrinsicSampleRootFarVertices,
    Finset.card_insert_of_notMem hn,hc]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `far_euler` -/

section

/-! # Exact Euler identity for an actual intrinsic sample-rooted branch

Every full incidence of every far block is retained. The actual graph is
a tree, and each whole intrinsic clean block has as many active samples as
original edges. This includes a single clean loop leaf; no sample-containing
far-component premise or supplied vertex/edge count is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance intrinsicFarEulerQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance intrinsicFarEulerEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

abbrev GramIntrinsicSampleRootFarIncidence {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (y : GramIntrinsicDamagedVertex p) :=
  Σ b : gramIntrinsicFarBlocks p (Sum.inl S) y,gramIntrinsicDamagedBlockSamples p b.val

/-- Literal original block/sample incidence bijection onto the rooted
component's edges. All full clean-block incidences occur in this graph. -/
noncomputable def gramIntrinsicSampleRootFarIncidenceEdgeEquiv {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (S : Quotient p.sample) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (Sum.inl S) y)
    (hx : GramIntrinsicBridgeCore p (Sum.inl S)) (hy : ¬GramIntrinsicBridgeCore p y) :
    GramIntrinsicSampleRootFarIncidence p S y≃(gramIntrinsicSampleRootFarGraph p S y).edgeSet := by
  classical
  let f : GramIntrinsicSampleRootFarIncidence p S y →
      (gramIntrinsicSampleRootFarGraph p S y).edgeSet := fun i => by
    have hb := (mem_gramIntrinsicFarBlocks p (Sum.inl S) y i.1.val).mp i.1.property
    have hG : (gramIntrinsicDamagedGraph p).Adj (Sum.inr i.1.val) (Sum.inl i.2.val) := i.2.property
    have hs := gramIntrinsicFar_full_neighbor p hk (Sum.inl S) y hxy hx hy _ _ hb hG
    let b : GramIntrinsicSampleRootFarVertex p S y :=
      ⟨Sum.inr i.1.val,(mem_gramIntrinsicSampleRootFarVertices p S y _).mpr (Or.inr hb)⟩
    let r : GramIntrinsicSampleRootFarVertex p S y :=
      ⟨Sum.inl i.2.val,(mem_gramIntrinsicSampleRootFarVertices p S y _).mpr hs.symm⟩
    exact ⟨s(r,b),hG.symm⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨b,⟨R,hR⟩⟩ ⟨c,⟨T,hT⟩⟩ h
    have he := congrArg (fun e : (gramIntrinsicSampleRootFarGraph p S y).edgeSet =>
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
    · have hcf : GramIntrinsicFarComponent p (Sum.inl S) y (Sum.inr c) := by
        rcases (mem_gramIntrinsicSampleRootFarVertices p S y _).mp hv with he|hf
        · cases he
        · exact hf
      let cb : gramIntrinsicFarBlocks p (Sum.inl S) y :=
        ⟨c,(mem_gramIntrinsicFarBlocks p (Sum.inl S) y c).mpr hcf⟩
      exact ⟨⟨cb,⟨R,hG⟩⟩,Subtype.ext rfl⟩
    · have hbf : GramIntrinsicFarComponent p (Sum.inl S) y (Sum.inr b) := by
        rcases (mem_gramIntrinsicSampleRootFarVertices p S y _).mp hu with he|hf
        · cases he
        · exact hf
      let bb : gramIntrinsicFarBlocks p (Sum.inl S) y :=
        ⟨b,(mem_gramIntrinsicFarBlocks p (Sum.inl S) y b).mpr hbf⟩
      refine ⟨⟨bb,⟨T,hG⟩⟩,?_⟩
      apply Subtype.ext
      exact Sym2.eq_swap
    · contradiction

theorem gramIntrinsicFarEdges_card_sum {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (x y : GramIntrinsicDamagedVertex p) :
    (gramIntrinsicFarEdges p x y).card=
      ∑ b∈gramIntrinsicFarBlocks p x y,(gramIntrinsicDamagedBlockEdges p b).card := by
  apply Finset.card_biUnion
  intro b hb c hc hbc
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact hbc (gramIntrinsicDamagedBlock_mem_unique p W e b c he hf)

/-- The actual sample-root branch has zero incidence excess, even when it
is a single clean block leaf. All terms retain original physical blocks. -/
theorem gramIntrinsicSampleRootFar_euler {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (S : Quotient p.sample)
    (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (Sum.inl S) y)
    (hx : GramIntrinsicBridgeCore p (Sum.inl S)) (hy : ¬GramIntrinsicBridgeCore p y) :
    (gramIntrinsicFarEdges p (Sum.inl S) y).card=
      (gramIntrinsicFarSampleClasses p (Sum.inl S) y).card+
        (gramIntrinsicFarBlocks p (Sum.inl S) y).card := by
  have he := (gramIntrinsicSampleRootFarGraph_isTree p hk S y hxy hx hy).card_edgeFinset
  have hv := gramIntrinsicSampleRootFarVertex_card p hk S y hxy hx hy
  have hi := Nat.card_congr (gramIntrinsicSampleRootFarIncidenceEdgeEquiv p hk S y hxy hx hy)
  have hsum : Nat.card (GramIntrinsicSampleRootFarIncidence p S y)=
      ∑ b∈gramIntrinsicFarBlocks p (Sum.inl S) y,(gramIntrinsicDamagedBlockSamples p b).card := by
    simp only [GramIntrinsicSampleRootFarIncidence,Nat.card_eq_fintype_card,Fintype.card_sigma,
      Fintype.card_coe]
    exact Finset.sum_coe_sort (gramIntrinsicFarBlocks p (Sum.inl S) y)
      (fun b : GramIntrinsicDamagedBlock p => (gramIntrinsicDamagedBlockSamples p b).card)
  have hblock : (∑ b∈gramIntrinsicFarBlocks p (Sum.inl S) y,
      (gramIntrinsicDamagedBlockSamples p b).card)=(gramIntrinsicFarEdges p (Sum.inl S) y).card := by
    rw [gramIntrinsicFarEdges_card_sum p W]
    apply Finset.sum_congr rfl
    intro b hb
    obtain ⟨B,rfl⟩ := gramIntrinsicFar_block_clean p hk (Sum.inl S) y hxy hx hy b
      ((mem_gramIntrinsicFarBlocks p (Sum.inl S) y b).mp hb)
    exact gramIntrinsicCleanBlock_active_card p W B
  have hE : (gramIntrinsicSampleRootFarGraph p S y).edgeFinset.card=
      Nat.card (gramIntrinsicSampleRootFarGraph p S y).edgeSet := by
    rw [SimpleGraph.edgeFinset_card,Nat.card_eq_fintype_card]
  have hV : Fintype.card (GramIntrinsicSampleRootFarVertex p S y)=
      Nat.card (GramIntrinsicSampleRootFarVertex p S y) := (Nat.card_eq_fintype_card).symm
  rw [hsum,hblock] at hi
  rw [hE,hV,hv] at he
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
