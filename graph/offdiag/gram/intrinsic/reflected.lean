import graph.offdiag.gram.intrinsic.damaged_incidence
import graph.offdiag.gram.physical_edge_segment_relation
import graph.finite.allocation_composition_count
import graph.offdiag.gram.intrinsic.core
import graph.offdiag.gram.intrinsic.core_ports

/-!
# Reflected

This module collects the following parts, each in its own section:

- `reflected_blocks`: Intrinsic twin blocks under whole-trace reflection
- `reflected_graph`: Whole-trace reflection of the intrinsic damaged graph
- `reflected_core`: Whole-trace reflection of the canonical intrinsic core
- `reflected_attachments`: Actual attachments under whole-trace reflection
-/

/-! ## `reflected_blocks` -/

section

/-! # Intrinsic twin blocks under whole-trace reflection

The edge reversal swaps its source/target incidences. The actual unordered
coordinate pairs and all their connected two-regular supports transport.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance intrinsicReflectionQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramIntrinsicCleanBlock_reflectedPullback {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) : GramIntrinsicCleanBlocks p.reflected := by
  refine ⟨B.val.map p.reflectionCoordinateEquiv.symm.toEmbedding,?_,?_⟩
  · simpa only [Finset.card_map] using B.property.1
  intro C hC
  obtain ⟨D,hD,hDC⟩ := Finset.mem_map.mp hC
  subst C
  have hs : ∀ i,i∈coordinateEdgeSupport p.reflected (p.reflectionCoordinateEquiv.symm D) ↔
      Fin.rev i∈coordinateEdgeSupport p D := by
    intro i
    simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using
      gramReflectedCoordinateSupport_mem p (p.reflectionCoordinateEquiv.symm D) i
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := (B.property.2 D hD).1
    refine ⟨Fin.rev i,(hs _).mpr ?_⟩
    simpa only [Equiv.toEmbedding_apply,Fin.rev_rev] using hi
  · exact gramSupportConnected_reflected p _ _ hs (B.property.2 D hD).2.1
  · intro S
    rw [gramCoordinateSampleDegree_reflected p]
    simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using (B.property.2 D hD).2.2.1 (p.reflectionSampleEquiv S)
  · intro C hC
    obtain ⟨E,hE,hEC⟩ := Finset.mem_map.mp hC
    subst C
    apply Finset.ext
    intro i
    rw [gramReflectedCoordinateSupport_mem,gramReflectedCoordinateSupport_mem]
    simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using
      Finset.ext_iff.mp ((B.property.2 D hD).2.2.2 E hE) (Fin.rev i)

noncomputable def gramIntrinsicCleanBlock_reflectedImage {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p.reflected) : GramIntrinsicCleanBlocks p := by
  refine ⟨B.val.map p.reflectionCoordinateEquiv.toEmbedding,?_,?_⟩
  · simpa only [Finset.card_map] using B.property.1
  intro C hC
  obtain ⟨D,hD,hDC⟩ := Finset.mem_map.mp hC
  subst C
  have hs := gramReflectedCoordinateSupport_mem p D
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := (B.property.2 D hD).1
    exact ⟨Fin.rev i,(hs i).mp hi⟩
  · exact gramSupportConnected_reflected_pushforward p _ _ hs (B.property.2 D hD).2.1
  · intro S
    have hh := (B.property.2 D hD).2.2.1 (p.reflectionSampleEquiv.symm S)
    rw [gramCoordinateSampleDegree_reflected p] at hh
    simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using hh
  · intro C hC
    obtain ⟨E,hE,hEC⟩ := Finset.mem_map.mp hC
    subst C
    apply Finset.ext
    intro i
    obtain ⟨j,rfl⟩ := Fin.revPerm.surjective i
    simp only [Equiv.toEmbedding_apply]
    change Fin.rev j∈coordinateEdgeSupport p (p.reflectionCoordinateEquiv E) ↔
      Fin.rev j∈coordinateEdgeSupport p (p.reflectionCoordinateEquiv D)
    rw [←gramReflectedCoordinateSupport_mem,←gramReflectedCoordinateSupport_mem]
    exact Finset.ext_iff.mp ((B.property.2 D hD).2.2.2 E hE) j

/-- A literal coordinate-class pair, independent of the chosen orientation
or minimum representative, is transported bijectively. -/
noncomputable def gramIntrinsicCleanBlockReflectionEquiv {k : ℕ} (p : GramWickPattern k)
    :
    GramIntrinsicCleanBlocks p.reflected ≃ GramIntrinsicCleanBlocks p where
  toFun := gramIntrinsicCleanBlock_reflectedImage p
  invFun := gramIntrinsicCleanBlock_reflectedPullback p
  left_inv B := by
    apply Subtype.ext
    change (B.val.map p.reflectionCoordinateEquiv.toEmbedding).map
      p.reflectionCoordinateEquiv.symm.toEmbedding=B.val
    ext C
    simp
  right_inv B := by
    apply Subtype.ext
    change (B.val.map p.reflectionCoordinateEquiv.symm.toEmbedding).map
      p.reflectionCoordinateEquiv.toEmbedding=B.val
    ext C
    simp

theorem gramIntrinsicCleanBlockReflectionEquiv_mem {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p.reflected) (C : Quotient p.reflected.coordinate) :
    C∈B.val ↔ p.reflectionCoordinateEquiv C∈(gramIntrinsicCleanBlockReflectionEquiv p B).val := by
  change C∈B.val ↔ p.reflectionCoordinateEquiv C∈B.val.map p.reflectionCoordinateEquiv.toEmbedding
  simp

theorem gramIntrinsicCleanBlockReflectionEquiv_edge_mem {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p.reflected) (i : Fin k) :
    i∈gramIntrinsicCleanBlockEdges p.reflected B ↔
      Fin.rev i∈gramIntrinsicCleanBlockEdges p (gramIntrinsicCleanBlockReflectionEquiv p B) := by
  let C := gramIntrinsicCleanBlockClass p.reflected B
  have hC := gramIntrinsicCleanBlockClass_mem p.reflected B
  rw [gramIntrinsicCleanBlockEdges_eq_support p.reflected B C hC,
    gramIntrinsicCleanBlockEdges_eq_support p (gramIntrinsicCleanBlockReflectionEquiv p B)
      (p.reflectionCoordinateEquiv C) ((gramIntrinsicCleanBlockReflectionEquiv_mem p B C).mp hC)]
  exact gramReflectedCoordinateSupport_mem p C i

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `reflected_graph` -/

section

/-! # Whole-trace reflection of the intrinsic damaged graph

Every sample, twin clean block and original uncovered edge is transported.
The graph isomorphism reverses literal sample incidences.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance intrinsicGraphReflectionQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramIntrinsicCoveredEdges_reflected_mem {k : ℕ} (p : GramWickPattern k)
    (i : Fin k) :
    i∈gramIntrinsicCoveredEdges p.reflected ↔ Fin.rev i∈gramIntrinsicCoveredEdges p := by
  constructor
  · intro hi
    obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨gramIntrinsicCleanBlockReflectionEquiv p B,
      Finset.mem_univ _,(gramIntrinsicCleanBlockReflectionEquiv_edge_mem p B i).mp hB⟩
  · intro hi
    obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp hi
    let A := (gramIntrinsicCleanBlockReflectionEquiv p).symm B
    have hA : i∈gramIntrinsicCleanBlockEdges p.reflected A := by
      apply (gramIntrinsicCleanBlockReflectionEquiv_edge_mem p A i).mpr
      simpa only [A,Equiv.apply_symm_apply] using hB
    exact Finset.mem_biUnion.mpr ⟨A,Finset.mem_univ _,hA⟩

theorem gramIntrinsicDirtyOriginalEdges_reflected_mem {k : ℕ} (p : GramWickPattern k)
    (i : Fin k) :
    i∈gramIntrinsicDirtyOriginalEdges p.reflected ↔ Fin.rev i∈gramIntrinsicDirtyOriginalEdges p := by
  simp only [gramIntrinsicDirtyOriginalEdges,Finset.mem_sdiff,Finset.mem_univ,true_and,
    gramIntrinsicCoveredEdges_reflected_mem p i]

noncomputable def gramIntrinsicDirtyEdgeReflectionEquiv {k : ℕ} (p : GramWickPattern k)
    :
    gramIntrinsicDirtyOriginalEdges p.reflected ≃ gramIntrinsicDirtyOriginalEdges p where
  toFun a := ⟨Fin.rev a.val,(gramIntrinsicDirtyOriginalEdges_reflected_mem p a.val).mp a.property⟩
  invFun a := ⟨Fin.rev a.val,(gramIntrinsicDirtyOriginalEdges_reflected_mem p _).mpr
    (by simpa only [Fin.rev_rev] using a.property)⟩
  left_inv a := by apply Subtype.ext;exact Fin.rev_rev a.val
  right_inv a := by apply Subtype.ext;exact Fin.rev_rev a.val

noncomputable def gramIntrinsicDamagedBlockReflectionEquiv {k : ℕ} (p : GramWickPattern k)
    :
    GramIntrinsicDamagedBlock p.reflected ≃ GramIntrinsicDamagedBlock p :=
  Equiv.sumCongr (gramIntrinsicCleanBlockReflectionEquiv p) (gramIntrinsicDirtyEdgeReflectionEquiv p)

theorem gramIntrinsicDamagedBlockReflectionEquiv_edge_mem {k : ℕ} (p : GramWickPattern k)
    
    (b : GramIntrinsicDamagedBlock p.reflected) (i : Fin k) :
    i∈gramIntrinsicDamagedBlockEdges p.reflected b ↔
      Fin.rev i∈gramIntrinsicDamagedBlockEdges p (gramIntrinsicDamagedBlockReflectionEquiv p b) := by
  rcases b with B|a
  · exact gramIntrinsicCleanBlockReflectionEquiv_edge_mem p B i
  · change i∈({a.val} : Finset (Fin k)) ↔ Fin.rev i∈({Fin.rev a.val} : Finset (Fin k))
    simp only [Finset.mem_singleton]
    constructor
    · exact congrArg Fin.rev
    · intro h
      exact Fin.revPerm.injective h

theorem gramIntrinsicDamagedBlockReflectionEquiv_sample_mem {k : ℕ} (p : GramWickPattern k)
    
    (b : GramIntrinsicDamagedBlock p.reflected) (S : Quotient p.reflected.sample) :
    S∈gramIntrinsicDamagedBlockSamples p.reflected b ↔
      p.reflectionSampleEquiv S∈gramIntrinsicDamagedBlockSamples p
        (gramIntrinsicDamagedBlockReflectionEquiv p b) := by
  change S∈gramActiveSamples p.reflected _ ↔ p.reflectionSampleEquiv S∈gramActiveSamples p _
  rw [mem_gramActiveSamples,mem_gramActiveSamples]
  rw [gramSampleDegree_reflected p _ _
    (gramIntrinsicDamagedBlockReflectionEquiv_edge_mem p b)]

noncomputable def gramIntrinsicDamagedVertexReflectionEquiv {k : ℕ} (p : GramWickPattern k)
    :
    GramIntrinsicDamagedVertex p.reflected ≃ GramIntrinsicDamagedVertex p :=
  Equiv.sumCongr p.reflectionSampleEquiv (gramIntrinsicDamagedBlockReflectionEquiv p)

noncomputable def gramIntrinsicDamagedGraphReflectionIso {k : ℕ} (p : GramWickPattern k)
    :
    gramIntrinsicDamagedGraph p.reflected ≃g gramIntrinsicDamagedGraph p where
  toEquiv := gramIntrinsicDamagedVertexReflectionEquiv p
  map_rel_iff' := by
    intro u v
    rcases u with S|b <;> rcases v with T|c
    · rfl
    · exact (gramIntrinsicDamagedBlockReflectionEquiv_sample_mem p c S).symm
    · exact (gramIntrinsicDamagedBlockReflectionEquiv_sample_mem p b T).symm
    · rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `reflected_core` -/

section

/-! # Whole-trace reflection of the canonical intrinsic core

Dirty blocks, nonbridge endpoints and the original bridge-cut hull all
transport along the actual reflected graph isomorphism.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramIntrinsicProtectedVertex_reflected_iff {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicDamagedVertex p.reflected) :
    GramIntrinsicProtectedVertex p.reflected v ↔
      GramIntrinsicProtectedVertex p (gramIntrinsicDamagedVertexReflectionEquiv p v) := by
  let f := gramIntrinsicDamagedGraphReflectionIso p
  change GramIntrinsicProtectedVertex p.reflected v ↔ GramIntrinsicProtectedVertex p (f v)
  constructor
  · intro hv
    rcases hv with ⟨d,rfl⟩|⟨u,hu,hbr⟩
    · exact Or.inl ⟨gramIntrinsicDirtyEdgeReflectionEquiv p d,rfl⟩
    · exact Or.inr ⟨f u,f.map_rel_iff.mpr hu,
        fun h => hbr ((graphIso_isBridge_iff f v u).mp h)⟩
  · intro hv
    rcases hv with ⟨d,hd⟩|⟨u,hu,hbr⟩
    · let d0 := (gramIntrinsicDirtyEdgeReflectionEquiv p).symm d
      refine Or.inl ⟨d0,f.injective ?_⟩
      have hh : f (Sum.inr (Sum.inr d0))=Sum.inr (Sum.inr d) := by
        change Sum.inr (Sum.inr (gramIntrinsicDirtyEdgeReflectionEquiv p
          ((gramIntrinsicDirtyEdgeReflectionEquiv p).symm d)))=Sum.inr (Sum.inr d)
        rw [Equiv.apply_symm_apply]
      exact hd.trans hh.symm
    · obtain ⟨u,rfl⟩ := f.surjective u
      exact Or.inr ⟨u,f.map_rel_iff.mp hu,
        fun h => hbr ((graphIso_isBridge_iff f v u).mpr h)⟩

theorem gramIntrinsicBridgeCore_reflected_iff {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicDamagedVertex p.reflected) :
    GramIntrinsicBridgeCore p.reflected v ↔
      GramIntrinsicBridgeCore p (gramIntrinsicDamagedVertexReflectionEquiv p v) :=
  graphBridgeCutHull_iso_iff (gramIntrinsicDamagedGraphReflectionIso p)
    (GramIntrinsicProtectedVertex p.reflected) (GramIntrinsicProtectedVertex p)
    (gramIntrinsicProtectedVertex_reflected_iff p) v

noncomputable def gramIntrinsicCoreVertexReflectionEquiv {k : ℕ} (p : GramWickPattern k)
    :
    GramIntrinsicCoreVertex p.reflected ≃ GramIntrinsicCoreVertex p where
  toFun v := ⟨gramIntrinsicDamagedVertexReflectionEquiv p v.val,
    (gramIntrinsicBridgeCore_reflected_iff p v.val).mp v.property⟩
  invFun v := ⟨(gramIntrinsicDamagedVertexReflectionEquiv p).symm v.val,
    (gramIntrinsicBridgeCore_reflected_iff p _).mpr
      (by simpa only [Equiv.apply_symm_apply] using v.property)⟩
  left_inv v := by
    apply Subtype.ext
    exact (gramIntrinsicDamagedVertexReflectionEquiv p).symm_apply_apply v.val
  right_inv v := by
    apply Subtype.ext
    exact (gramIntrinsicDamagedVertexReflectionEquiv p).apply_symm_apply v.val

noncomputable def gramIntrinsicCoreGraphReflectionIso {k : ℕ} (p : GramWickPattern k)
    :
    gramIntrinsicCoreGraph p.reflected ≃g gramIntrinsicCoreGraph p where
  toEquiv := gramIntrinsicCoreVertexReflectionEquiv p
  map_rel_iff' := by
    intro u v
    exact (gramIntrinsicDamagedGraphReflectionIso p).map_rel_iff

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `reflected_attachments` -/

section

/-! # Actual attachments under whole-trace reflection

Dirty sample loops keep their single sample class while reversal exchanges
the source and target occurrence. Both degree and loop-neighbor marks
transport along the canonical graph isomorphism.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance reflectedAttachmentQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance reflectedAttachmentCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

theorem gramIntrinsicDirtyLoopEdges_reflected_mem {k : ℕ} (p : GramWickPattern k)
    (d : gramIntrinsicDirtyOriginalEdges p.reflected) :
    d∈gramIntrinsicDirtyLoopEdges p.reflected ↔
      gramIntrinsicDirtyEdgeReflectionEquiv p d∈gramIntrinsicDirtyLoopEdges p := by
  simp only [gramIntrinsicDirtyLoopEdges,Finset.mem_filter,Finset.mem_univ,true_and,
    GramIntrinsicDirtyLoop]
  constructor
  · intro h
    have hh := congrArg p.reflectionSampleEquiv h
    change Quotient.mk p.sample (gramSampleReflection k d.val)=
      Quotient.mk p.sample (gramSampleReflection k (nextIndex d.val)) at hh
    rw [gramReflection_sample_next,←gramReflection_next_rev] at hh
    exact hh.symm
  · intro h
    apply p.reflectionSampleEquiv.injective
    change Quotient.mk p.sample (gramSampleReflection k d.val)=
      Quotient.mk p.sample (gramSampleReflection k (nextIndex d.val))
    rw [gramReflection_sample_next,←gramReflection_next_rev]
    exact h.symm

theorem gramIntrinsicDirtyLoop_reflected_source {k : ℕ} (p : GramWickPattern k)
    (d : gramIntrinsicDirtyOriginalEdges p.reflected)
    (hd : d∈gramIntrinsicDirtyLoopEdges p.reflected) :
    p.reflectionSampleEquiv (Quotient.mk p.reflected.sample d.val)=
      Quotient.mk p.sample (Fin.rev d.val) := by
  change Quotient.mk p.sample (gramSampleReflection k d.val)=
    Quotient.mk p.sample (Fin.rev d.val)
  have h := (Finset.mem_filter.mp hd).2
  have hh := congrArg p.reflectionSampleEquiv h
  change Quotient.mk p.sample (gramSampleReflection k d.val)=
    Quotient.mk p.sample (gramSampleReflection k (nextIndex d.val)) at hh
  simpa only [gramReflection_sample_next] using hh

theorem gramIntrinsicCoreBasicAttachments_reflected_mem {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p.reflected) :
    v∈gramIntrinsicCoreBasicAttachments p.reflected ↔
      gramIntrinsicCoreVertexReflectionEquiv p v∈gramIntrinsicCoreBasicAttachments p := by
  simp only [gramIntrinsicCoreBasicAttachments,Finset.mem_filter,Finset.mem_univ,true_and]
  change ((gramIntrinsicCoreGraph p.reflected).degree v≤1 ∨
      3≤(gramIntrinsicCoreGraph p.reflected).degree v) ↔
    ((gramIntrinsicCoreGraph p).degree (gramIntrinsicCoreGraphReflectionIso p v)≤1 ∨
      3≤(gramIntrinsicCoreGraph p).degree (gramIntrinsicCoreGraphReflectionIso p v))
  rw [(gramIntrinsicCoreGraphReflectionIso p).degree_eq v]

theorem gramIntrinsicCoreLoopNeighborAttachments_reflected_mem {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p.reflected) :
    v∈gramIntrinsicCoreLoopNeighborAttachments p.reflected ↔
      gramIntrinsicCoreVertexReflectionEquiv p v∈gramIntrinsicCoreLoopNeighborAttachments p := by
  simp only [gramIntrinsicCoreLoopNeighborAttachments,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨d,hd,hv⟩
    refine ⟨gramIntrinsicDirtyEdgeReflectionEquiv p d,
      (gramIntrinsicDirtyLoopEdges_reflected_mem p d).mp hd,?_⟩
    have hh := congrArg (gramIntrinsicDamagedVertexReflectionEquiv p) hv
    change gramIntrinsicDamagedVertexReflectionEquiv p v.val=
      Sum.inl (p.reflectionSampleEquiv (Quotient.mk p.reflected.sample d.val)) at hh
    rw [gramIntrinsicDirtyLoop_reflected_source p d hd] at hh
    exact hh
  · rintro ⟨d,hd,hv⟩
    let d0 := (gramIntrinsicDirtyEdgeReflectionEquiv p).symm d
    have hd0 : d0∈gramIntrinsicDirtyLoopEdges p.reflected := by
      apply (gramIntrinsicDirtyLoopEdges_reflected_mem p d0).mpr
      simpa only [d0,Equiv.apply_symm_apply] using hd
    refine ⟨d0,hd0,(gramIntrinsicDamagedVertexReflectionEquiv p).injective ?_⟩
    change gramIntrinsicDamagedVertexReflectionEquiv p v.val=
      Sum.inl (p.reflectionSampleEquiv (Quotient.mk p.reflected.sample d0.val))
    rw [gramIntrinsicDirtyLoop_reflected_source p d0 hd0]
    have he0 : Fin.rev d0.val=d.val :=
      congrArg Subtype.val ((gramIntrinsicDirtyEdgeReflectionEquiv p).apply_symm_apply d)
    rw [he0]
    exact hv

theorem gramIntrinsicCoreAttachments_reflected_mem {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p.reflected) :
    v∈gramIntrinsicCoreAttachments p.reflected ↔
      gramIntrinsicCoreVertexReflectionEquiv p v∈gramIntrinsicCoreAttachments p := by
  simp only [gramIntrinsicCoreAttachments,Finset.mem_union,
    gramIntrinsicCoreBasicAttachments_reflected_mem p v,
    gramIntrinsicCoreLoopNeighborAttachments_reflected_mem p v]

noncomputable def gramIntrinsicCoreAttachmentReflectionEquiv {k : ℕ} (p : GramWickPattern k) :
    gramIntrinsicCoreAttachments p.reflected ≃ gramIntrinsicCoreAttachments p where
  toFun v := ⟨gramIntrinsicCoreVertexReflectionEquiv p v.val,
    (gramIntrinsicCoreAttachments_reflected_mem p v.val).mp v.property⟩
  invFun v := ⟨(gramIntrinsicCoreVertexReflectionEquiv p).symm v.val,
    (gramIntrinsicCoreAttachments_reflected_mem p _).mpr
      (by simpa only [Equiv.apply_symm_apply] using v.property)⟩
  left_inv v := by
    apply Subtype.ext
    exact (gramIntrinsicCoreVertexReflectionEquiv p).symm_apply_apply v.val
  right_inv v := by
    apply Subtype.ext
    exact (gramIntrinsicCoreVertexReflectionEquiv p).apply_symm_apply v.val

end EllipsoidFitting.Graph.CompressedLiftGram

end
