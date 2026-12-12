import graph.offdiag.gram.intrinsic.damaged_incidence
import graph.offdiag.gram.zero.deficit_minimal
import graph.offdiag.gram.intrinsic.core_ports
import graph.offdiag.gram.cyclic.support_transport
import graph.finite.allocation_composition_count
import graph.offdiag.gram.intrinsic.core
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-!
# Cyclic ports

This module collects the following parts, each in its own section:

- `clean_pair_criterion`: Literal twin-pair criterion for actual generated clean classes
- `core_no_isolated`: Actual intrinsic cores have no isolated vertices
- `cyclic_blocks`: Intrinsic twin blocks commute with literal cyclic reindexing
- `cyclic_graph`: Literal cyclic covariance of the intrinsic damaged graph
- `cyclic_core`: Literal cyclic covariance of the canonical intrinsic core
- `cyclic_attachments`: Cyclic covariance of actual intrinsic attachments
- `cyclic_ports`: Cyclic covariance of actual attachment-tagged original ports
-/

/-! ## `clean_pair_criterion` -/

section

/-! # Literal twin-pair criterion for actual generated clean classes

Generated coordinate supports are already nonempty and connected. Thus a
literal original edge is intrinsically clean exactly when its two actual
coordinate supports coincide and have sample degrees zero or two. This is
a structural criterion, without an assumed cleanliness or moment bound.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanPairCriterionQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramIntrinsicCleanBlock_pair_iff {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate)
    (e : Fin k) :
    GramIntrinsicCleanBlock p
      {Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} ↔
      (coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0))=
        coordinateEdgeSupport p (Quotient.mk p.coordinate (e,1)) ∧
      ∀ S : Quotient p.sample,
        gramSampleDegree p (coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0))) S=0 ∨
        gramSampleDegree p (coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0))) S=2) := by
  let C0 := Quotient.mk p.coordinate (e,0)
  let C1 := Quotient.mk p.coordinate (e,1)
  have hne : C0≠C1 := fun h => p.coordinate_distinct e (Quotient.exact h)
  have hm0 : C0∈({C0,C1} : Finset _) := Finset.mem_insert_self _ _
  have hm1 : C1∈({C0,C1} : Finset _) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  constructor
  · intro h
    exact ⟨((h.2 C0 hm0).2.2.2 C1 hm1).symm,(h.2 C0 hm0).2.2.1⟩
  · rintro ⟨hs,hd⟩
    refine ⟨Finset.card_pair hne,?_⟩
    have hsupport (C : Quotient p.coordinate) (hC : C∈({C0,C1} : Finset _)) :
        coordinateEdgeSupport p C=coordinateEdgeSupport p C0 := by
      have hc : C=C0 ∨ C=C1 := by
        simpa only [Finset.mem_insert,Finset.mem_singleton] using hC
      rcases hc with rfl|rfl
      · rfl
      · exact hs.symm
    intro C hC
    refine ⟨gramCoordinateSupport_nonempty p C,
      gramCoordinateSupport_connected_of_generated_coordinate p W hcoord C,?_,?_⟩
    · intro S
      rw [hsupport C hC]
      exact hd S
    · intro D hD
      exact (hsupport D hD).trans (hsupport C hC).symm

/-- At any occurrence of a class, its intrinsic cleanliness is exactly
cleanliness of the literal two-class edge pair. No twin is chosen. -/
theorem gramIntrinsicCleanCoordinateClass_at_edge_iff {k : ℕ} (p : GramWickPattern k)
    (e : Fin k) (u : Fin 2) :
    Quotient.mk p.coordinate (e,u)∈gramIntrinsicCleanCoordinateClasses p ↔
      GramIntrinsicCleanBlock p
        {Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := (mem_gramIntrinsicCleanCoordinateClasses p _).mp h
    have he : e∈gramIntrinsicCleanBlockEdges p B := by
      rw [gramIntrinsicCleanBlockEdges_eq_support p B _ hB]
      exact (mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨u,rfl⟩
    rw [gramIntrinsicCleanBlock_edge_pair p B e he]
    exact B.property
  · intro h
    refine (mem_gramIntrinsicCleanCoordinateClasses p _).mpr ⟨⟨_,h⟩,?_⟩
    fin_cases u
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- Every coordinate class of an actual leading word is intrinsically
clean; this follows from the already proved literal dirty-domain bound. -/
theorem gramIntrinsicCleanCoordinateClasses_eq_univ_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (hδ : gramDimensionDeficit p=0) : gramIntrinsicCleanCoordinateClasses p=Finset.univ := by
  have hmin := gramMinimalPattern_eq_of_zero_deficit p W hk hδ
  have hd := gramIntrinsicDirtyCoordinateClasses_card_le_three_deficit_of_minimal p W hmin hk
  rw [hδ] at hd
  have hz : gramIntrinsicDirtyCoordinateClasses p=∅ := Finset.card_eq_zero.mp (by simpa using hd)
  apply Finset.eq_univ_of_forall
  intro C
  by_contra hn
  have hm := (mem_gramIntrinsicDirtyCoordinateClasses p C).mpr hn
  rw [hz] at hm
  simp at hm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_no_isolated` -/

section

/-! # Actual intrinsic cores have no isolated vertices

A dirty loop cannot be the sole protected block. If both of its distinct
coordinate supports were that single loop, their unordered pair would be
intrinsic clean. A continuing coordinate reaches another dirty block;
path convexity then pulls the loop's sole sample neighbor into the core.
No desired core-incidence or reconstruction premise is supplied.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance noIsolatedQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance noIsolatedCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- Every edge sharing an actual dirty coordinate remains dirty. -/
private theorem dirty_edge_support_dirty {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) (u : Fin 2) (f : Fin k)
    (hf : f∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e.val,u))) :
    f∈gramIntrinsicDirtyOriginalEdges p := by
  classical
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hcovered
  obtain ⟨B,_,hfB⟩ := Finset.mem_biUnion.mp hcovered
  obtain ⟨v,hv⟩ := (mem_coordinateEdgeSupport_iff_exists p _ f).mp hf
  have hC : Quotient.mk p.coordinate (e.val,u)∈B.val := by
    rw [←gramIntrinsicCleanBlock_edge_pair p B f hfB,←hv]
    fin_cases v
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have heB : e.val∈gramIntrinsicCleanBlockEdges p B := by
    rw [gramIntrinsicCleanBlockEdges_eq_support p B _ hC]
    exact (mem_coordinateEdgeSupport_iff_exists p _ e.val).mpr ⟨u,rfl⟩
  exact (Finset.mem_sdiff.mp e.property).2
    (Finset.mem_biUnion.mpr ⟨B,Finset.mem_univ _,heB⟩)

/-- The other protected block is a literal different original dirty edge;
no root or sample-class address is chosen independently. -/
theorem gramIntrinsicDirtyLoop_exists_other_dirty_edge {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate)
    (e : gramIntrinsicDirtyOriginalEdges p) (hloop : GramIntrinsicDirtyLoop p e) :
    ∃ f : gramIntrinsicDirtyOriginalEdges p,f≠e := by
  classical
  by_contra hn
  have hsame (f : gramIntrinsicDirtyOriginalEdges p) : f=e := by
    by_contra hfe
    exact hn ⟨f,hfe⟩
  have hs (u : Fin 2) : coordinateEdgeSupport p (Quotient.mk p.coordinate (e.val,u))={e.val} := by
    apply Finset.Subset.antisymm
    · intro f hf
      have hfd := dirty_edge_support_dirty p e u f hf
      have heq : f=e.val := congrArg Subtype.val (hsame ⟨f,hfd⟩)
      exact Finset.mem_singleton.mpr heq
    · intro f hf
      have heq : f=e.val := Finset.mem_singleton.mp hf
      subst f
      exact (mem_coordinateEdgeSupport_iff_exists p _ e.val).mpr ⟨u,rfl⟩
  have hloop' : Quotient.mk p.sample e.val=Quotient.mk p.sample (nextIndex e.val) := hloop
  have hdeg (S : Quotient p.sample) :
      gramSampleDegree p (coordinateEdgeSupport p (Quotient.mk p.coordinate (e.val,0))) S=0 ∨
      gramSampleDegree p (coordinateEdgeSupport p (Quotient.mk p.coordinate (e.val,0))) S=2 := by
    rw [hs 0]
    have hd : gramSampleDegree p {e.val} S=
        (if Quotient.mk p.sample e.val=S then 1 else 0)+
          (if Quotient.mk p.sample (nextIndex e.val)=S then 1 else 0) := by
      simp [gramSampleDegree]
    rw [hd,←hloop']
    by_cases he : Quotient.mk p.sample e.val=S <;> simp [he]
  have hpair : GramIntrinsicCleanBlock p
      {Quotient.mk p.coordinate (e.val,0),Quotient.mk p.coordinate (e.val,1)} :=
    (gramIntrinsicCleanBlock_pair_iff p W hcoord e.val).mpr
      ⟨(hs 0).trans (hs 1).symm,hdeg⟩
  let B : GramIntrinsicCleanBlocks p := ⟨_,hpair⟩
  have heB : e.val∈gramIntrinsicCleanBlockEdges p B := by
    rw [gramIntrinsicCleanBlockEdges_eq_support p B (Quotient.mk p.coordinate (e.val,0))
      (show Quotient.mk p.coordinate (e.val,0)∈B.val from Finset.mem_insert_self _ _),hs 0]
    exact Finset.mem_singleton_self _
  exact (Finset.mem_sdiff.mp e.property).2
    (Finset.mem_biUnion.mpr ⟨B,Finset.mem_univ _,heB⟩)

/-- The only physical sample neighbor of a dirty loop is itself a core
vertex, because an actual path joins this loop to another protected block. -/
theorem gramIntrinsicDirtyLoop_sample_mem_core {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (e : gramIntrinsicDirtyOriginalEdges p) (hloop : GramIntrinsicDirtyLoop p e) :
    GramIntrinsicBridgeCore p (Sum.inl (Quotient.mk p.sample e.val)) := by
  obtain ⟨f,hfe⟩ := gramIntrinsicDirtyLoop_exists_other_dirty_edge p W hcoord e hloop
  let r : GramIntrinsicDamagedVertex p := Sum.inr (Sum.inr e)
  let t : GramIntrinsicDamagedVertex p := Sum.inr (Sum.inr f)
  have hrt : r≠t := by
    intro h
    exact hfe (Sum.inr.inj (Sum.inr.inj h)).symm
  obtain ⟨q,hq⟩ := (gramIntrinsicDamagedGraph_connected p hk).exists_isPath r t
  obtain ⟨u,hru,q',heq⟩ := q.exists_eq_cons_of_ne hrt
  have hu : u=Sum.inl (Quotient.mk p.sample e.val) := by
    rcases u with S|b
    · change S∈gramActiveSamples p {e.val} at hru
      have hl : Quotient.mk p.sample e.val=Quotient.mk p.sample (nextIndex e.val) := hloop
      have hS : S=Quotient.mk p.sample e.val := by
        simpa [gramIntrinsic_single_edge_active,←hl] using hru
      exact congrArg Sum.inl hS
    · contradiction
  have hc := gramIntrinsicBridgeCore_path_convex p (z := u)
    (gramIntrinsicDirtyBlock_mem_core p e) (gramIntrinsicDirtyBlock_mem_core p f) q hq
      (by rw [heq];simp)
  exact hu ▸ hc

/-- Every actual core vertex has at least one literal retained neighbor. -/
theorem gramIntrinsicCoreGraph_degree_pos {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (v : GramIntrinsicCoreVertex p) : 0 < (gramIntrinsicCoreGraph p).degree v := by
  classical
  by_contra hn
  have hz : (gramIntrinsicCoreGraph p).degree v=0 := by omega
  obtain ⟨e,he,hv⟩ := gramIntrinsicCoreGraph_low_is_dirty_loop p W hk v (by omega)
  have hloop : GramIntrinsicDirtyLoop p e := (Finset.mem_filter.mp he).2
  have hs := gramIntrinsicDirtyLoop_sample_mem_core p W hcoord hk e hloop
  let u : GramIntrinsicCoreVertex p := ⟨Sum.inl (Quotient.mk p.sample e.val),hs⟩
  have hadj : (gramIntrinsicCoreGraph p).Adj v u := by
    change (gramIntrinsicDamagedGraph p).Adj v.val u.val
    rw [hv]
    exact (mem_gramActiveSamples p _ _).mpr
      (gramSampleDegree_source_pos p {e.val} e.val (Finset.mem_singleton_self _))
  have hu : u∈(gramIntrinsicCoreGraph p).neighborFinset v := by
    simpa only [SimpleGraph.mem_neighborFinset] using hadj
  have hp := Finset.card_pos.mpr (show ((gramIntrinsicCoreGraph p).neighborFinset v).Nonempty from ⟨u,hu⟩)
  change 0 < (gramIntrinsicCoreGraph p).degree v at hp
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cyclic_blocks` -/

section

/-! # Intrinsic twin blocks commute with literal cyclic reindexing

Only the actual quotient equivalences, support membership, sample degree
and connected support paths are transported. No discovery-tree marks or
chosen spanning tree enter this block equivalence.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance intrinsicCyclicQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramSupportConnected_cyclic_pushforward {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (F G : Finset (Fin k)) (hF : ∀ i,i∈F ↔ e i∈G)
    (hconn : GramSupportConnected (p.cyclicReindex e) F) : GramSupportConnected p G := by
  intro S hS T hT
  let S' := (p.cyclicSampleEquiv e).symm S
  let T' := (p.cyclicSampleEquiv e).symm T
  have hs : S'∈gramActiveSamples (p.cyclicReindex e) F := by
    apply (mem_gramActiveSamples _ _ _).mpr
    rw [gramSampleDegree_cyclicReindex p e he F G hF]
    simpa only [S',Equiv.apply_symm_apply] using (mem_gramActiveSamples p G S).mp hS
  have ht : T'∈gramActiveSamples (p.cyclicReindex e) F := by
    apply (mem_gramActiveSamples _ _ _).mpr
    rw [gramSampleDegree_cyclicReindex p e he F G hF]
    simpa only [T',Equiv.apply_symm_apply] using (mem_gramActiveSamples p G T).mp hT
  have hh := gramSupportSampleSetoid_cyclic_forward p e he F G hF (hconn _ hs _ ht)
  change (gramSupportSampleSetoid p G).r
    (p.cyclicSampleEquiv e S') (p.cyclicSampleEquiv e T') at hh
  simpa only [S',T',Equiv.apply_symm_apply] using hh

noncomputable def gramIntrinsicCleanBlock_cyclicPullback {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (B : GramIntrinsicCleanBlocks p) : GramIntrinsicCleanBlocks (p.cyclicReindex e) := by
  refine ⟨B.val.map (p.cyclicCoordinateEquiv e).symm.toEmbedding,?_,?_⟩
  · simpa only [Finset.card_map] using B.property.1
  intro C hC
  obtain ⟨D,hD,hDC⟩ := Finset.mem_map.mp hC
  subst C
  have hs : ∀ i,i∈coordinateEdgeSupport (p.cyclicReindex e) ((p.cyclicCoordinateEquiv e).symm D) ↔
      e i∈coordinateEdgeSupport p D := by
    intro i
    simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using
      gramCyclicCoordinateSupport_mem p e ((p.cyclicCoordinateEquiv e).symm D) i
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := (B.property.2 D hD).1
    refine ⟨e.symm i,(hs _).mpr ?_⟩
    simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using hi
  · exact gramSupportConnected_cyclicReindex p e he _ _ hs (B.property.2 D hD).2.1
  · intro S
    rw [gramCoordinateSampleDegree_cyclicReindex p e he]
    simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using (B.property.2 D hD).2.2.1 (p.cyclicSampleEquiv e S)
  · intro C hC
    obtain ⟨E,hE,hEC⟩ := Finset.mem_map.mp hC
    subst C
    apply Finset.ext
    intro i
    rw [gramCyclicCoordinateSupport_mem,gramCyclicCoordinateSupport_mem]
    simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using
      Finset.ext_iff.mp ((B.property.2 D hD).2.2.2 E hE) (e i)

noncomputable def gramIntrinsicCleanBlock_cyclicImage {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (B : GramIntrinsicCleanBlocks (p.cyclicReindex e)) : GramIntrinsicCleanBlocks p := by
  refine ⟨B.val.map (p.cyclicCoordinateEquiv e).toEmbedding,?_,?_⟩
  · simpa only [Finset.card_map] using B.property.1
  intro C hC
  obtain ⟨D,hD,hDC⟩ := Finset.mem_map.mp hC
  subst C
  have hs := gramCyclicCoordinateSupport_mem p e D
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := (B.property.2 D hD).1
    exact ⟨e i,(hs i).mp hi⟩
  · exact gramSupportConnected_cyclic_pushforward p e he _ _ hs (B.property.2 D hD).2.1
  · intro S
    have hh := (B.property.2 D hD).2.2.1 ((p.cyclicSampleEquiv e).symm S)
    rw [gramCoordinateSampleDegree_cyclicReindex p e he] at hh
    simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using hh
  · intro C hC
    obtain ⟨E,hE,hEC⟩ := Finset.mem_map.mp hC
    subst C
    apply Finset.ext
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [Equiv.toEmbedding_apply]
    rw [←gramCyclicCoordinateSupport_mem,←gramCyclicCoordinateSupport_mem]
    exact Finset.ext_iff.mp ((B.property.2 D hD).2.2.2 E hE) j

/-- A literal coordinate-class pair, independent of the chosen orientation
or minimum representative, is transported bijectively. -/
noncomputable def gramIntrinsicCleanBlockCyclicEquiv {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i)) :
    GramIntrinsicCleanBlocks (p.cyclicReindex e)≃GramIntrinsicCleanBlocks p where
  toFun := gramIntrinsicCleanBlock_cyclicImage p e he
  invFun := gramIntrinsicCleanBlock_cyclicPullback p e he
  left_inv B := by
    apply Subtype.ext
    change (B.val.map (p.cyclicCoordinateEquiv e).toEmbedding).map
      (p.cyclicCoordinateEquiv e).symm.toEmbedding=B.val
    ext C
    simp
  right_inv B := by
    apply Subtype.ext
    change (B.val.map (p.cyclicCoordinateEquiv e).symm.toEmbedding).map
      (p.cyclicCoordinateEquiv e).toEmbedding=B.val
    ext C
    simp

theorem gramIntrinsicCleanBlockCyclicEquiv_mem {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (B : GramIntrinsicCleanBlocks (p.cyclicReindex e)) (C : Quotient (p.cyclicReindex e).coordinate) :
    C∈B.val ↔ p.cyclicCoordinateEquiv e C∈(gramIntrinsicCleanBlockCyclicEquiv p e he B).val := by
  change C∈B.val ↔ p.cyclicCoordinateEquiv e C∈B.val.map (p.cyclicCoordinateEquiv e).toEmbedding
  simp

theorem gramIntrinsicCleanBlockCyclicEquiv_edge_mem {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (B : GramIntrinsicCleanBlocks (p.cyclicReindex e)) (i : Fin k) :
    i∈gramIntrinsicCleanBlockEdges (p.cyclicReindex e) B ↔
      e i∈gramIntrinsicCleanBlockEdges p (gramIntrinsicCleanBlockCyclicEquiv p e he B) := by
  let C := gramIntrinsicCleanBlockClass (p.cyclicReindex e) B
  have hC := gramIntrinsicCleanBlockClass_mem (p.cyclicReindex e) B
  rw [gramIntrinsicCleanBlockEdges_eq_support (p.cyclicReindex e) B C hC,
    gramIntrinsicCleanBlockEdges_eq_support p (gramIntrinsicCleanBlockCyclicEquiv p e he B)
      (p.cyclicCoordinateEquiv e C) ((gramIntrinsicCleanBlockCyclicEquiv_mem p e he B C).mp hC)]
  exact gramCyclicCoordinateSupport_mem p e C i

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cyclic_graph` -/

section

/-! # Literal cyclic covariance of the intrinsic damaged graph

The vertex bijection transports actual sample classes, unordered clean
twin blocks and uncovered original dirty edges. The graph isomorphism
retains every literal incidence and requires no discovery-tree choices.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance intrinsicGraphCyclicQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramIntrinsicCoveredEdges_cyclic_mem {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i)) (i : Fin k) :
    i∈gramIntrinsicCoveredEdges (p.cyclicReindex e) ↔ e i∈gramIntrinsicCoveredEdges p := by
  constructor
  · intro hi
    obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨gramIntrinsicCleanBlockCyclicEquiv p e he B,
      Finset.mem_univ _,(gramIntrinsicCleanBlockCyclicEquiv_edge_mem p e he B i).mp hB⟩
  · intro hi
    obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp hi
    let A := (gramIntrinsicCleanBlockCyclicEquiv p e he).symm B
    have hA : i∈gramIntrinsicCleanBlockEdges (p.cyclicReindex e) A := by
      apply (gramIntrinsicCleanBlockCyclicEquiv_edge_mem p e he A i).mpr
      simpa only [A,Equiv.apply_symm_apply] using hB
    exact Finset.mem_biUnion.mpr ⟨A,Finset.mem_univ _,hA⟩

theorem gramIntrinsicDirtyOriginalEdges_cyclic_mem {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i)) (i : Fin k) :
    i∈gramIntrinsicDirtyOriginalEdges (p.cyclicReindex e) ↔ e i∈gramIntrinsicDirtyOriginalEdges p := by
  simp only [gramIntrinsicDirtyOriginalEdges,Finset.mem_sdiff,Finset.mem_univ,true_and,
    gramIntrinsicCoveredEdges_cyclic_mem p e he i]

noncomputable def gramIntrinsicDirtyEdgeCyclicEquiv {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i)) :
    gramIntrinsicDirtyOriginalEdges (p.cyclicReindex e) ≃ gramIntrinsicDirtyOriginalEdges p where
  toFun a := ⟨e a.val,(gramIntrinsicDirtyOriginalEdges_cyclic_mem p e he a.val).mp a.property⟩
  invFun a := ⟨e.symm a.val,(gramIntrinsicDirtyOriginalEdges_cyclic_mem p e he _).mpr
    (by simpa only [Equiv.apply_symm_apply] using a.property)⟩
  left_inv a := by apply Subtype.ext;exact e.symm_apply_apply a.val
  right_inv a := by apply Subtype.ext;exact e.apply_symm_apply a.val

noncomputable def gramIntrinsicDamagedBlockCyclicEquiv {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i)) :
    GramIntrinsicDamagedBlock (p.cyclicReindex e) ≃ GramIntrinsicDamagedBlock p :=
  Equiv.sumCongr (gramIntrinsicCleanBlockCyclicEquiv p e he) (gramIntrinsicDirtyEdgeCyclicEquiv p e he)

theorem gramIntrinsicDamagedBlockCyclicEquiv_edge_mem {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (b : GramIntrinsicDamagedBlock (p.cyclicReindex e)) (i : Fin k) :
    i∈gramIntrinsicDamagedBlockEdges (p.cyclicReindex e) b ↔
      e i∈gramIntrinsicDamagedBlockEdges p (gramIntrinsicDamagedBlockCyclicEquiv p e he b) := by
  rcases b with B|a
  · exact gramIntrinsicCleanBlockCyclicEquiv_edge_mem p e he B i
  · change i∈({a.val} : Finset (Fin k)) ↔ e i∈({e a.val} : Finset (Fin k))
    simp only [Finset.mem_singleton]
    constructor
    · exact congrArg e
    · intro h
      exact e.injective h

theorem gramIntrinsicDamagedBlockCyclicEquiv_sample_mem {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (b : GramIntrinsicDamagedBlock (p.cyclicReindex e)) (S : Quotient (p.cyclicReindex e).sample) :
    S∈gramIntrinsicDamagedBlockSamples (p.cyclicReindex e) b ↔
      p.cyclicSampleEquiv e S∈gramIntrinsicDamagedBlockSamples p
        (gramIntrinsicDamagedBlockCyclicEquiv p e he b) := by
  change S∈gramActiveSamples (p.cyclicReindex e) _ ↔ p.cyclicSampleEquiv e S∈gramActiveSamples p _
  rw [mem_gramActiveSamples,mem_gramActiveSamples]
  rw [gramSampleDegree_cyclicReindex p e he _ _
    (gramIntrinsicDamagedBlockCyclicEquiv_edge_mem p e he b)]

noncomputable def gramIntrinsicDamagedVertexCyclicEquiv {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i)) :
    GramIntrinsicDamagedVertex (p.cyclicReindex e) ≃ GramIntrinsicDamagedVertex p :=
  Equiv.sumCongr (p.cyclicSampleEquiv e) (gramIntrinsicDamagedBlockCyclicEquiv p e he)

noncomputable def gramIntrinsicDamagedGraphCyclicIso {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i)) :
    gramIntrinsicDamagedGraph (p.cyclicReindex e) ≃g gramIntrinsicDamagedGraph p where
  toEquiv := gramIntrinsicDamagedVertexCyclicEquiv p e he
  map_rel_iff' := by
    intro u v
    rcases u with S|b <;> rcases v with T|c
    · rfl
    · exact (gramIntrinsicDamagedBlockCyclicEquiv_sample_mem p e he c S).symm
    · exact (gramIntrinsicDamagedBlockCyclicEquiv_sample_mem p e he b T).symm
    · rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cyclic_core` -/

section

/-! # Literal cyclic covariance of the canonical intrinsic core

Dirty blocks, nonbridge endpoints and the original bridge-cut hull all
transport along the actual cyclic graph isomorphism.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramIntrinsicProtectedVertex_cyclic_iff {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (v : GramIntrinsicDamagedVertex (p.cyclicReindex e)) :
    GramIntrinsicProtectedVertex (p.cyclicReindex e) v ↔
      GramIntrinsicProtectedVertex p (gramIntrinsicDamagedVertexCyclicEquiv p e he v) := by
  let f := gramIntrinsicDamagedGraphCyclicIso p e he
  change GramIntrinsicProtectedVertex (p.cyclicReindex e) v ↔ GramIntrinsicProtectedVertex p (f v)
  constructor
  · intro hv
    rcases hv with ⟨d,rfl⟩|⟨u,hu,hbr⟩
    · exact Or.inl ⟨gramIntrinsicDirtyEdgeCyclicEquiv p e he d,rfl⟩
    · exact Or.inr ⟨f u,f.map_rel_iff.mpr hu,
        fun h => hbr ((graphIso_isBridge_iff f v u).mp h)⟩
  · intro hv
    rcases hv with ⟨d,hd⟩|⟨u,hu,hbr⟩
    · let d0 := (gramIntrinsicDirtyEdgeCyclicEquiv p e he).symm d
      refine Or.inl ⟨d0,f.injective ?_⟩
      have hh : f (Sum.inr (Sum.inr d0))=Sum.inr (Sum.inr d) := by
        change Sum.inr (Sum.inr (gramIntrinsicDirtyEdgeCyclicEquiv p e he
          ((gramIntrinsicDirtyEdgeCyclicEquiv p e he).symm d)))=Sum.inr (Sum.inr d)
        rw [Equiv.apply_symm_apply]
      exact hd.trans hh.symm
    · obtain ⟨u,rfl⟩ := f.surjective u
      exact Or.inr ⟨u,f.map_rel_iff.mp hu,
        fun h => hbr ((graphIso_isBridge_iff f v u).mpr h)⟩

theorem gramIntrinsicBridgeCore_cyclic_iff {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (v : GramIntrinsicDamagedVertex (p.cyclicReindex e)) :
    GramIntrinsicBridgeCore (p.cyclicReindex e) v ↔
      GramIntrinsicBridgeCore p (gramIntrinsicDamagedVertexCyclicEquiv p e he v) :=
  graphBridgeCutHull_iso_iff (gramIntrinsicDamagedGraphCyclicIso p e he)
    (GramIntrinsicProtectedVertex (p.cyclicReindex e)) (GramIntrinsicProtectedVertex p)
    (gramIntrinsicProtectedVertex_cyclic_iff p e he) v

noncomputable def gramIntrinsicCoreVertexCyclicEquiv {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i)) :
    GramIntrinsicCoreVertex (p.cyclicReindex e) ≃ GramIntrinsicCoreVertex p where
  toFun v := ⟨gramIntrinsicDamagedVertexCyclicEquiv p e he v.val,
    (gramIntrinsicBridgeCore_cyclic_iff p e he v.val).mp v.property⟩
  invFun v := ⟨(gramIntrinsicDamagedVertexCyclicEquiv p e he).symm v.val,
    (gramIntrinsicBridgeCore_cyclic_iff p e he _).mpr
      (by simpa only [Equiv.apply_symm_apply] using v.property)⟩
  left_inv v := by
    apply Subtype.ext
    exact (gramIntrinsicDamagedVertexCyclicEquiv p e he).symm_apply_apply v.val
  right_inv v := by
    apply Subtype.ext
    exact (gramIntrinsicDamagedVertexCyclicEquiv p e he).apply_symm_apply v.val

noncomputable def gramIntrinsicCoreGraphCyclicIso {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i)) :
    gramIntrinsicCoreGraph (p.cyclicReindex e) ≃g gramIntrinsicCoreGraph p where
  toEquiv := gramIntrinsicCoreVertexCyclicEquiv p e he
  map_rel_iff' := by
    intro u v
    exact (gramIntrinsicDamagedGraphCyclicIso p e he).map_rel_iff

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cyclic_attachments` -/

section

/-! # Cyclic covariance of actual intrinsic attachments

The degree exceptions and the core sample neighbors of dirty loops are
canonical under original cyclic relabeling.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance cyclicAttachmentQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cyclicAttachmentCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

theorem gramIntrinsicDirtyLoopEdges_cyclic_mem {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (d : gramIntrinsicDirtyOriginalEdges (p.cyclicReindex e)) :
    d∈gramIntrinsicDirtyLoopEdges (p.cyclicReindex e) ↔
      gramIntrinsicDirtyEdgeCyclicEquiv p e he d∈gramIntrinsicDirtyLoopEdges p := by
  simp only [gramIntrinsicDirtyLoopEdges,Finset.mem_filter,Finset.mem_univ,true_and,
    GramIntrinsicDirtyLoop,Quotient.eq]
  change p.sample.r (e d.val) (e (nextIndex d.val)) ↔
    p.sample.r (e d.val) (nextIndex (e d.val))
  rw [he]

theorem gramIntrinsicCoreBasicAttachments_cyclic_mem {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (v : GramIntrinsicCoreVertex (p.cyclicReindex e)) :
    v∈gramIntrinsicCoreBasicAttachments (p.cyclicReindex e) ↔
      gramIntrinsicCoreVertexCyclicEquiv p e he v∈gramIntrinsicCoreBasicAttachments p := by
  simp only [gramIntrinsicCoreBasicAttachments,Finset.mem_filter,Finset.mem_univ,true_and]
  change ((gramIntrinsicCoreGraph (p.cyclicReindex e)).degree v≤1 ∨
      3≤(gramIntrinsicCoreGraph (p.cyclicReindex e)).degree v) ↔
    ((gramIntrinsicCoreGraph p).degree (gramIntrinsicCoreGraphCyclicIso p e he v)≤1 ∨
      3≤(gramIntrinsicCoreGraph p).degree (gramIntrinsicCoreGraphCyclicIso p e he v))
  rw [(gramIntrinsicCoreGraphCyclicIso p e he).degree_eq v]

theorem gramIntrinsicCoreLoopNeighborAttachments_cyclic_mem {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (v : GramIntrinsicCoreVertex (p.cyclicReindex e)) :
    v∈gramIntrinsicCoreLoopNeighborAttachments (p.cyclicReindex e) ↔
      gramIntrinsicCoreVertexCyclicEquiv p e he v∈gramIntrinsicCoreLoopNeighborAttachments p := by
  simp only [gramIntrinsicCoreLoopNeighborAttachments,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨d,hd,hv⟩
    refine ⟨gramIntrinsicDirtyEdgeCyclicEquiv p e he d,
      (gramIntrinsicDirtyLoopEdges_cyclic_mem p e he d).mp hd,?_⟩
    exact congrArg (gramIntrinsicDamagedVertexCyclicEquiv p e he) hv
  · rintro ⟨d,hd,hv⟩
    let d0 := (gramIntrinsicDirtyEdgeCyclicEquiv p e he).symm d
    have hd0 : d0∈gramIntrinsicDirtyLoopEdges (p.cyclicReindex e) := by
      apply (gramIntrinsicDirtyLoopEdges_cyclic_mem p e he d0).mpr
      simpa only [d0,Equiv.apply_symm_apply] using hd
    refine ⟨d0,hd0,(gramIntrinsicDamagedVertexCyclicEquiv p e he).injective ?_⟩
    change gramIntrinsicDamagedVertexCyclicEquiv p e he v.val=
      Sum.inl (Quotient.mk p.sample (e d0.val))
    have he0 : e d0.val=d.val :=
      congrArg Subtype.val ((gramIntrinsicDirtyEdgeCyclicEquiv p e he).apply_symm_apply d)
    rw [he0]
    exact hv

theorem gramIntrinsicCoreAttachments_cyclic_mem {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (v : GramIntrinsicCoreVertex (p.cyclicReindex e)) :
    v∈gramIntrinsicCoreAttachments (p.cyclicReindex e) ↔
      gramIntrinsicCoreVertexCyclicEquiv p e he v∈gramIntrinsicCoreAttachments p := by
  simp only [gramIntrinsicCoreAttachments,Finset.mem_union,
    gramIntrinsicCoreBasicAttachments_cyclic_mem p e he v,
    gramIntrinsicCoreLoopNeighborAttachments_cyclic_mem p e he v]

noncomputable def gramIntrinsicCoreAttachmentCyclicEquiv {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i)) :
    gramIntrinsicCoreAttachments (p.cyclicReindex e) ≃ gramIntrinsicCoreAttachments p where
  toFun v := ⟨gramIntrinsicCoreVertexCyclicEquiv p e he v.val,
    (gramIntrinsicCoreAttachments_cyclic_mem p e he v.val).mp v.property⟩
  invFun v := ⟨(gramIntrinsicCoreVertexCyclicEquiv p e he).symm v.val,
    (gramIntrinsicCoreAttachments_cyclic_mem p e he _).mpr
      (by simpa only [Equiv.apply_symm_apply] using v.property)⟩
  left_inv v := by
    apply Subtype.ext
    exact (gramIntrinsicCoreVertexCyclicEquiv p e he).symm_apply_apply v.val
  right_inv v := by
    apply Subtype.ext
    exact (gramIntrinsicCoreVertexCyclicEquiv p e he).apply_symm_apply v.val

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cyclic_ports` -/

section

/-! # Cyclic covariance of actual attachment-tagged original ports -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance cyclicCorePortQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cyclicCorePortVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

def gramSampleEndpointCyclicEquiv {k : ℕ} (e : Equiv.Perm (Fin k)) :
    Equiv.Perm (GramSampleEndpoint k) := Equiv.prodCongr e (Equiv.refl (Fin 2))

theorem gramSampleEndpointClass_cyclic {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (a : GramSampleEndpoint k) :
    p.cyclicSampleEquiv e (gramSampleEndpointClass (p.cyclicReindex e) a)=
      gramSampleEndpointClass p (gramSampleEndpointCyclicEquiv e a) := by
  rcases a with ⟨i,u⟩
  fin_cases u
  · rfl
  · change Quotient.mk p.sample (e (nextIndex i))=Quotient.mk p.sample (nextIndex (e i))
    rw [he]

theorem gramIntrinsicDamagedBlockOfEdge_cyclic {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀ i,e (nextIndex i)=nextIndex (e i)) (i : Fin k) :
    gramIntrinsicDamagedBlockCyclicEquiv p e he
      (gramIntrinsicDamagedBlockOfEdge (p.cyclicReindex e) i)=
      gramIntrinsicDamagedBlockOfEdge p (e i) := by
  apply gramIntrinsicDamagedBlock_mem_unique p W (e i)
  · exact (gramIntrinsicDamagedBlockCyclicEquiv_edge_mem p e he _ i).mp
      (gramIntrinsicDamagedBlockOfEdge_mem (p.cyclicReindex e) i)
  · exact gramIntrinsicDamagedBlockOfEdge_mem p (e i)

theorem gramIntrinsicEndpointEdge_cyclic {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀ i,e (nextIndex i)=nextIndex (e i)) (a : GramSampleEndpoint k) :
    Sym2.map (gramIntrinsicDamagedVertexCyclicEquiv p e he)
      (gramIntrinsicEndpointEdge (p.cyclicReindex e) a)=
      gramIntrinsicEndpointEdge p (gramSampleEndpointCyclicEquiv e a) := by
  change s(Sum.inl (p.cyclicSampleEquiv e (gramSampleEndpointClass (p.cyclicReindex e) a)),
    Sum.inr (gramIntrinsicDamagedBlockCyclicEquiv p e he
      (gramIntrinsicDamagedBlockOfEdge (p.cyclicReindex e) a.1)))=_
  rw [gramSampleEndpointClass_cyclic p e he a,gramIntrinsicDamagedBlockOfEdge_cyclic p W e he]
  rfl

theorem mem_gramIntrinsicCoreAttachmentPortsAt {k : ℕ} (p : GramWickPattern k)
    (u : GramIntrinsicCoreVertex p) (a : GramSampleEndpoint k) :
    a∈gramIntrinsicCoreAttachmentPortsAt p u ↔
      ∃ v : GramIntrinsicCoreVertex p,(gramIntrinsicCoreGraph p).Adj u v ∧
        gramIntrinsicEndpointEdge p a=s(u.val,v.val) := by
  simp only [gramIntrinsicCoreAttachmentPortsAt,gramIntrinsicCorePortFiber,
    Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,
    SimpleGraph.mem_neighborFinset]

theorem gramIntrinsicCoreAttachmentPortsAt_cyclic_mem {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (u : GramIntrinsicCoreVertex (p.cyclicReindex e)) (a : GramSampleEndpoint k) :
    a∈gramIntrinsicCoreAttachmentPortsAt (p.cyclicReindex e) u ↔
      gramSampleEndpointCyclicEquiv e a∈gramIntrinsicCoreAttachmentPortsAt p
        (gramIntrinsicCoreVertexCyclicEquiv p e he u) := by
  rw [mem_gramIntrinsicCoreAttachmentPortsAt,mem_gramIntrinsicCoreAttachmentPortsAt]
  constructor
  · rintro ⟨v,huv,ha⟩
    refine ⟨gramIntrinsicCoreVertexCyclicEquiv p e he v,
      (gramIntrinsicCoreGraphCyclicIso p e he).map_rel_iff.mpr huv,?_⟩
    have hh := congrArg (Sym2.map (gramIntrinsicDamagedVertexCyclicEquiv p e he)) ha
    rw [gramIntrinsicEndpointEdge_cyclic p W e he,Sym2.map_mk] at hh
    exact hh
  · rintro ⟨v,huv,ha⟩
    obtain ⟨v,rfl⟩ := (gramIntrinsicCoreVertexCyclicEquiv p e he).surjective v
    refine ⟨v,(gramIntrinsicCoreGraphCyclicIso p e he).map_rel_iff.mp huv,?_⟩
    apply Sym2.map.injective (gramIntrinsicDamagedVertexCyclicEquiv p e he).injective
    rw [gramIntrinsicEndpointEdge_cyclic p W e he,Sym2.map_mk]
    exact ha

noncomputable def gramIntrinsicCorePortFiberCyclicEquiv {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (u : GramIntrinsicCoreVertex (p.cyclicReindex e)) :
    {a : GramSampleEndpoint k // a∈gramIntrinsicCoreAttachmentPortsAt (p.cyclicReindex e) u} ≃
      {a : GramSampleEndpoint k // a∈gramIntrinsicCoreAttachmentPortsAt p
        (gramIntrinsicCoreVertexCyclicEquiv p e he u)} where
  toFun a := ⟨gramSampleEndpointCyclicEquiv e a.val,
    (gramIntrinsicCoreAttachmentPortsAt_cyclic_mem p W e he u a.val).mp a.property⟩
  invFun a := ⟨(gramSampleEndpointCyclicEquiv e).symm a.val,
    (gramIntrinsicCoreAttachmentPortsAt_cyclic_mem p W e he u _).mpr
      (by simpa only [Equiv.apply_symm_apply] using a.property)⟩
  left_inv a := by apply Subtype.ext;exact (gramSampleEndpointCyclicEquiv e).symm_apply_apply a.val
  right_inv a := by apply Subtype.ext;exact (gramSampleEndpointCyclicEquiv e).apply_symm_apply a.val

noncomputable def gramIntrinsicTaggedCorePortCyclicEquiv {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀ i,e (nextIndex i)=nextIndex (e i)) :
    GramIntrinsicTaggedCorePort (p.cyclicReindex e) ≃ GramIntrinsicTaggedCorePort p :=
  Equiv.sigmaCongr (gramIntrinsicCoreAttachmentCyclicEquiv p e he)
    (fun u => gramIntrinsicCorePortFiberCyclicEquiv p W e he u.val)

@[simp] theorem gramIntrinsicTaggedCorePortCyclicEquiv_original {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀ i,e (nextIndex i)=nextIndex (e i))
    (z : GramIntrinsicTaggedCorePort (p.cyclicReindex e)) :
    gramIntrinsicTaggedCorePort_original (gramIntrinsicTaggedCorePortCyclicEquiv p W e he z)=
      gramSampleEndpointCyclicEquiv e (gramIntrinsicTaggedCorePort_original z) := rfl

theorem gramIntrinsicTaggedCorePort_card_cyclic {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀ i,e (nextIndex i)=nextIndex (e i)) :
    Nat.card (GramIntrinsicTaggedCorePort (p.cyclicReindex e))=
      Nat.card (GramIntrinsicTaggedCorePort p) :=
  Nat.card_congr (gramIntrinsicTaggedCorePortCyclicEquiv p W e he)

end EllipsoidFitting.Graph.CompressedLiftGram

end
