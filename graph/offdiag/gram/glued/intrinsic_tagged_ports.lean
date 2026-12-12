import graph.offdiag.gram.glued.intrinsic
import graph.offdiag.gram.glued.sample
import graph.offdiag.gram.intrinsic.zero_deficit_tree
import graph.graph.root_wedge_transport
import graph.offdiag.gram.intrinsic.core
import graph.tree.wedge
import graph.offdiag.gram.intrinsic.core_ports
import graph.offdiag.gram.intrinsic.tagged_core_ports
import graph.offdiag.gram.fresh.clean

/-!
# Intrinsic tagged ports

This module collects the following parts, each in its own section:

- `intrinsic_graph_wedge`: The actual intrinsic incidence graph is a rooted tree insertion
- `intrinsic_core`: The actual canonical intrinsic core under a leading tree insertion
- `intrinsic_attachments`: Canonical intrinsic attachment marks survive a leading insertion
- `intrinsic_endpoints`: Literal original endpoint and incidence transport under insertion
- `intrinsic_tagged_ports`: Actual attachment-tagged original core ports under leading insertion
-/

/-! ## `intrinsic_graph_wedge` -/

section

/-! # The actual intrinsic incidence graph is a rooted tree insertion

Literal sample and block maps are induced graph embeddings. They meet
only at the one original sample root, cover every vertex, and contain
every original incidence edge. The inserted actual leading graph is a
tree. No spanning-tree selection or canonical-core stability is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance gluedGraphWedgeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

section
variable {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
variable (p : GramWickPattern n) (q : GramWickPattern (k-n))
variable (W : GramPatternPairing p) (V : GramPatternPairing q)
variable (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)).r
  (gramChronologicalEdgeAt hk a n) a)
include hn0 hq0 hclose

noncomputable def gramGluedLocalIntrinsicVertex (hδ : gramDimensionDeficit p=0) :
    GramIntrinsicDamagedVertex (gramMinimalPattern W) →
      GramIntrinsicDamagedVertex (gramClosedIntervalGluedPattern hk a hn p q W V) :=
  Sum.map (gramGluedSampleLocalClass hk a hn W.val V.val hclose)
    (gramGluedLocalDamagedBlock hk a hn hn0 hq0 p q W V hclose hδ)

noncomputable def gramGluedExteriorIntrinsicVertex :
    GramIntrinsicDamagedVertex (gramMinimalPattern V) →
      GramIntrinsicDamagedVertex (gramClosedIntervalGluedPattern hk a hn p q W V) :=
  Sum.map (gramGluedSampleExteriorClass hk a hn W.val V.val hclose)
    (gramGluedExteriorDamagedBlock hk a hn hn0 hq0 p q W V hclose)

theorem gramGluedLocalIntrinsicVertex_injective (hδ : gramDimensionDeficit p=0) :
    Function.Injective (gramGluedLocalIntrinsicVertex hk a hn hn0 hq0 p q W V hclose hδ) := by
  intro x y h
  cases x with
  | inl S =>
    cases y with
    | inl T =>
      exact congrArg Sum.inl
        (gramGluedSampleLocalClass_injective hk a hn hn0 hq0 W.val V.val hclose (Sum.inl.inj h))
    | inr B => cases h
  | inr B =>
    cases y with
    | inl S => cases h
    | inr D =>
      exact congrArg Sum.inr
        (gramGluedLocalDamagedBlock_injective hk a hn hn0 hq0 p q W V hclose hδ (Sum.inr.inj h))

theorem gramGluedExteriorIntrinsicVertex_injective :
    Function.Injective (gramGluedExteriorIntrinsicVertex hk a hn hn0 hq0 p q W V hclose) := by
  intro x y h
  cases x with
  | inl S =>
    cases y with
    | inl T =>
      exact congrArg Sum.inl
        (gramGluedSampleExteriorClass_injective hk a hn hn0 hq0 W.val V.val hclose (Sum.inl.inj h))
    | inr B => cases h
  | inr B =>
    cases y with
    | inl S => cases h
    | inr D =>
      exact congrArg Sum.inr
        (gramGluedExteriorDamagedBlock_injective hk a hn hn0 hq0 p q W V hclose (Sum.inr.inj h))

private theorem local_incidence_iff (hδ : gramDimensionDeficit p=0)
    (S : Quotient (gramMinimalPattern W).sample) (B : GramIntrinsicDamagedBlock (gramMinimalPattern W)) :
    gramGluedSampleLocalClass hk a hn W.val V.val hclose S∈
        gramIntrinsicDamagedBlockSamples (gramClosedIntervalGluedPattern hk a hn p q W V)
          (gramGluedLocalDamagedBlock hk a hn hn0 hq0 p q W V hclose hδ B) ↔
      S∈gramIntrinsicDamagedBlockSamples (gramMinimalPattern W) B := by
  erw [gramGluedLocalDamagedBlock_samples hk a hn hn0 hq0 p q W V hclose hδ B]
  constructor
  · intro h
    obtain ⟨T,hT,hTS⟩ := Finset.mem_image.mp h
    have heq : T=S := gramGluedSampleLocalClass_injective hk a hn hn0 hq0 W.val V.val hclose hTS
    exact heq ▸ hT
  · intro h
    exact Finset.mem_image.mpr ⟨S,h,rfl⟩

private theorem exterior_incidence_iff
    (S : Quotient (gramMinimalPattern V).sample) (B : GramIntrinsicDamagedBlock (gramMinimalPattern V)) :
    gramGluedSampleExteriorClass hk a hn W.val V.val hclose S∈
        gramIntrinsicDamagedBlockSamples (gramClosedIntervalGluedPattern hk a hn p q W V)
          (gramGluedExteriorDamagedBlock hk a hn hn0 hq0 p q W V hclose B) ↔
      S∈gramIntrinsicDamagedBlockSamples (gramMinimalPattern V) B := by
  erw [gramGluedExteriorDamagedBlock_samples hk a hn hn0 hq0 p q W V hclose B]
  constructor
  · intro h
    obtain ⟨T,hT,hTS⟩ := Finset.mem_image.mp h
    have heq : T=S := gramGluedSampleExteriorClass_injective hk a hn hn0 hq0 W.val V.val hclose hTS
    exact heq ▸ hT
  · intro h
    exact Finset.mem_image.mpr ⟨S,h,rfl⟩

noncomputable def gramGluedLocalIntrinsicGraphEmbedding (hδ : gramDimensionDeficit p=0) :
    gramIntrinsicDamagedGraph (gramMinimalPattern W) ↪g
      gramIntrinsicDamagedGraph (gramClosedIntervalGluedPattern hk a hn p q W V) where
  toFun := gramGluedLocalIntrinsicVertex hk a hn hn0 hq0 p q W V hclose hδ
  inj' := gramGluedLocalIntrinsicVertex_injective hk a hn hn0 hq0 p q W V hclose hδ
  map_rel_iff' := by
    intro x y
    cases x with
    | inl S =>
      cases y with
      | inl T => rfl
      | inr B => exact local_incidence_iff hk a hn hn0 hq0 p q W V hclose hδ S B
    | inr B =>
      cases y with
      | inl S => exact local_incidence_iff hk a hn hn0 hq0 p q W V hclose hδ S B
      | inr D => rfl

noncomputable def gramGluedExteriorIntrinsicGraphEmbedding :
    gramIntrinsicDamagedGraph (gramMinimalPattern V) ↪g
      gramIntrinsicDamagedGraph (gramClosedIntervalGluedPattern hk a hn p q W V) where
  toFun := gramGluedExteriorIntrinsicVertex hk a hn hn0 hq0 p q W V hclose
  inj' := gramGluedExteriorIntrinsicVertex_injective hk a hn hn0 hq0 p q W V hclose
  map_rel_iff' := by
    intro x y
    cases x with
    | inl S =>
      cases y with
      | inl T => rfl
      | inr B => exact exterior_incidence_iff hk a hn hn0 hq0 p q W V hclose S B
    | inr B =>
      cases y with
      | inl S => exact exterior_incidence_iff hk a hn hn0 hq0 p q W V hclose S B
      | inr D => rfl

theorem gramGluedIntrinsicVertex_intersection (hδ : gramDimensionDeficit p=0)
    (x : GramIntrinsicDamagedVertex (gramMinimalPattern W))
    (y : GramIntrinsicDamagedVertex (gramMinimalPattern V)) :
    gramGluedLocalIntrinsicVertex hk a hn hn0 hq0 p q W V hclose hδ x=
        gramGluedExteriorIntrinsicVertex hk a hn hn0 hq0 p q W V hclose y ↔
      x=Sum.inl (Quotient.mk (gramMinimalPattern W).sample (⟨0,hn0⟩ : Fin n)) ∧
      y=Sum.inl (Quotient.mk (gramMinimalPattern V).sample (⟨0,hq0⟩ : Fin (k-n))) := by
  constructor
  · intro h
    cases x with
    | inl S =>
      cases y with
      | inl T =>
        have hh := (gramGluedSampleLocalClass_eq_exteriorClass_iff
          hk a hn hn0 hq0 W.val V.val hclose S T).mp (Sum.inl.inj h)
        exact ⟨congrArg Sum.inl hh.1,congrArg Sum.inl hh.2⟩
      | inr B => cases h
    | inr B =>
      cases y with
      | inl S => cases h
      | inr D =>
        exact False.elim (gramGluedDamagedBlock_no_cross hk a hn hn0 hq0 p q W V hclose hδ B D
          (Sum.inr.inj h))
  · rintro ⟨rfl,rfl⟩
    apply congrArg Sum.inl
    exact (gramGluedSampleLocalClass_eq_exteriorClass_iff hk a hn hn0 hq0 W.val V.val hclose _ _).mpr
      ⟨rfl,rfl⟩

theorem gramGluedIntrinsicVertices_cover (hδ : gramDimensionDeficit p=0)
    (v : GramIntrinsicDamagedVertex (gramClosedIntervalGluedPattern hk a hn p q W V)) :
    (∃ x,gramGluedLocalIntrinsicVertex hk a hn hn0 hq0 p q W V hclose hδ x=v) ∨
      ∃ y,gramGluedExteriorIntrinsicVertex hk a hn hn0 hq0 p q W V hclose y=v := by
  cases v with
  | inl S =>
    induction S using Quotient.inductionOn with
    | h i =>
      obtain ⟨j,rfl⟩ := (gramClosedIntervalEdgeEquiv hk a hn).surjective i
      cases j with
      | inl j => exact Or.inl ⟨.inl (Quotient.mk _ j),rfl⟩
      | inr j => exact Or.inr ⟨.inl (Quotient.mk _ j),rfl⟩
  | inr B =>
    rcases gramGluedDamagedBlocks_cover hk a hn hn0 hq0 p q W V hclose hδ B with ⟨D,hD⟩|⟨D,hD⟩
    · exact Or.inl ⟨.inr D,congrArg Sum.inr hD⟩
    · exact Or.inr ⟨.inr D,congrArg Sum.inr hD⟩

theorem gramGluedIntrinsicEdges_cover (hδ : gramDimensionDeficit p=0)
    {v w : GramIntrinsicDamagedVertex (gramClosedIntervalGluedPattern hk a hn p q W V)}
    (h : (gramIntrinsicDamagedGraph (gramClosedIntervalGluedPattern hk a hn p q W V)).Adj v w) :
    (∃ x y,(gramIntrinsicDamagedGraph (gramMinimalPattern W)).Adj x y ∧
      gramGluedLocalIntrinsicVertex hk a hn hn0 hq0 p q W V hclose hδ x=v ∧
      gramGluedLocalIntrinsicVertex hk a hn hn0 hq0 p q W V hclose hδ y=w) ∨
    ∃ x y,(gramIntrinsicDamagedGraph (gramMinimalPattern V)).Adj x y ∧
      gramGluedExteriorIntrinsicVertex hk a hn hn0 hq0 p q W V hclose x=v ∧
      gramGluedExteriorIntrinsicVertex hk a hn hn0 hq0 p q W V hclose y=w := by
  cases v with
  | inl S =>
    cases w with
    | inl T => cases h
    | inr B =>
      rcases gramGluedDamagedBlocks_cover hk a hn hn0 hq0 p q W V hclose hδ B with ⟨D,rfl⟩|⟨D,rfl⟩
      · change S∈gramIntrinsicDamagedBlockSamples _ _ at h
        erw [gramGluedLocalDamagedBlock_samples hk a hn hn0 hq0 p q W V hclose hδ D] at h
        obtain ⟨T,hT,he⟩ := Finset.mem_image.mp h
        exact Or.inl ⟨.inl T,.inr D,hT,congrArg Sum.inl he,rfl⟩
      · change S∈gramIntrinsicDamagedBlockSamples _ _ at h
        erw [gramGluedExteriorDamagedBlock_samples hk a hn hn0 hq0 p q W V hclose D] at h
        obtain ⟨T,hT,he⟩ := Finset.mem_image.mp h
        exact Or.inr ⟨.inl T,.inr D,hT,congrArg Sum.inl he,rfl⟩
  | inr B =>
    cases w with
    | inr D => cases h
    | inl S =>
      rcases gramGluedDamagedBlocks_cover hk a hn hn0 hq0 p q W V hclose hδ B with ⟨D,rfl⟩|⟨D,rfl⟩
      · change S∈gramIntrinsicDamagedBlockSamples _ _ at h
        erw [gramGluedLocalDamagedBlock_samples hk a hn hn0 hq0 p q W V hclose hδ D] at h
        obtain ⟨T,hT,he⟩ := Finset.mem_image.mp h
        exact Or.inl ⟨.inr D,.inl T,hT,rfl,congrArg Sum.inl he⟩
      · change S∈gramIntrinsicDamagedBlockSamples _ _ at h
        erw [gramGluedExteriorDamagedBlock_samples hk a hn hn0 hq0 p q W V hclose D] at h
        obtain ⟨T,hT,he⟩ := Finset.mem_image.mp h
        exact Or.inr ⟨.inr D,.inl T,hT,rfl,congrArg Sum.inl he⟩

end

noncomputable def gramClosedIntervalIntrinsicGraphWedge {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q) (hδ : gramDimensionDeficit p=0) :
    GraphRootWedge (gramIntrinsicDamagedGraph (gramMinimalPattern W))
      (gramIntrinsicDamagedGraph (gramMinimalPattern V))
      (gramIntrinsicDamagedGraph (gramClosedIntervalGluedPattern hk a hn p q W V)) := by
  let hc := gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0 p W hδ V.val
  refine ⟨gramGluedLocalIntrinsicGraphEmbedding hk a hn hn0 hq0 p q W V hc hδ,
    gramGluedExteriorIntrinsicGraphEmbedding hk a hn hn0 hq0 p q W V hc,
    .inl (Quotient.mk _ (⟨0,hn0⟩ : Fin n)),
    .inl (Quotient.mk _ (⟨0,hq0⟩ : Fin (k-n))),?_,?_,?_,?_⟩
  · exact (gramGluedIntrinsicVertex_intersection hk a hn hn0 hq0 p q W V hc hδ _ _).mpr ⟨rfl,rfl⟩
  · exact gramGluedIntrinsicVertex_intersection hk a hn hn0 hq0 p q W V hc hδ
  · exact gramGluedIntrinsicVertices_cover hk a hn hn0 hq0 p q W V hc hδ
  · exact gramGluedIntrinsicEdges_cover hk a hn hn0 hq0 p q W V hc hδ

theorem gramClosedIntervalIntrinsicGraphWedge_left_isTree {n : ℕ}
    (p : GramWickPattern n) (W : GramPatternPairing p) (hn0 : 0 < n)
    (hδ : gramDimensionDeficit p=0) : (gramIntrinsicDamagedGraph (gramMinimalPattern W)).IsTree := by
  have hmin := gramMinimalPattern_eq_of_zero_deficit p W hn0 hδ
  have hz : gramDimensionDeficit (gramMinimalPattern W)=0 := by rw [hmin];exact hδ
  exact gramIntrinsicDamagedGraph_isTree_of_zero_deficit (gramMinimalPattern W) (gramMinimalPairing W) hn0 hz

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `intrinsic_core` -/

section

/-! # The actual canonical intrinsic core under a leading tree insertion

The exterior protected set is transported literally. Its nonemptiness is
obtained from an actual core vertex when needed, so no protected-set or
core-stability assumption enters the statements.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance gluedCoreQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

section
variable {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
variable (p : GramWickPattern n) (q : GramWickPattern (k-n))
variable (W : GramPatternPairing p) (V : GramPatternPairing q)
variable (hδ : gramDimensionDeficit p=0)

private theorem glued_dirty_vertex_iff
    (v : GramIntrinsicDamagedVertex (gramClosedIntervalGluedPattern hk a hn p q W V)) :
    (∃ i : gramIntrinsicDirtyOriginalEdges (gramClosedIntervalGluedPattern hk a hn p q W V),
      v=Sum.inr (Sum.inr i)) ↔
    ∃ y,(∃ j : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern V),y=Sum.inr (Sum.inr j)) ∧
      (gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ).right y=v := by
  let hc := gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0 p W hδ V.val
  constructor
  · rintro ⟨i,rfl⟩
    have hi := (Finset.ext_iff.mp
      (gramGluedIntrinsicDirtyOriginalEdges_eq_exterior hk a hn hn0 hq0 p q W V hδ) i.val).mp i.property
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
    refine ⟨.inr (.inr ⟨j,hj⟩),⟨⟨j,hj⟩,rfl⟩,?_⟩
    change Sum.inr (Sum.inr (gramGluedExteriorDirtyEdge hk a hn hn0 hq0 p q W V hc ⟨j,hj⟩))=
      Sum.inr (Sum.inr i)
    exact congrArg (fun d => Sum.inr (Sum.inr d)) (Subtype.ext he)
  · rintro ⟨y,⟨j,rfl⟩,rfl⟩
    exact ⟨gramGluedExteriorDirtyEdge hk a hn hn0 hq0 p q W V hc j,rfl⟩

theorem gramGluedIntrinsicProtectedVertex_iff
    (v : GramIntrinsicDamagedVertex (gramClosedIntervalGluedPattern hk a hn p q W V)) :
    GramIntrinsicProtectedVertex (gramClosedIntervalGluedPattern hk a hn p q W V) v ↔
      ∃ y,GramIntrinsicProtectedVertex (gramMinimalPattern V) y ∧
        (gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ).right y=v := by
  exact (gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ).protectedVertex_iff_exterior
    (gramClosedIntervalIntrinsicGraphWedge_left_isTree p W hn0 hδ)
    (fun y => ∃ j : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern V),y=Sum.inr (Sum.inr j))
    (fun v => ∃ i : gramIntrinsicDirtyOriginalEdges (gramClosedIntervalGluedPattern hk a hn p q W V),
      v=Sum.inr (Sum.inr i))
    (glued_dirty_vertex_iff hk a hn hn0 hq0 p q W V hδ) v

theorem gramGluedIntrinsicBridgeCore_iff
    (v : GramIntrinsicDamagedVertex (gramClosedIntervalGluedPattern hk a hn p q W V)) :
    GramIntrinsicBridgeCore (gramClosedIntervalGluedPattern hk a hn p q W V) v ↔
      ∃ y,GramIntrinsicBridgeCore (gramMinimalPattern V) y ∧
        (gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ).right y=v := by
  let E := gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ
  have hh (hP : ∃ y,GramIntrinsicProtectedVertex (gramMinimalPattern V) y) :
      GramIntrinsicBridgeCore (gramClosedIntervalGluedPattern hk a hn p q W V) v ↔
        ∃ y,GramIntrinsicBridgeCore (gramMinimalPattern V) y ∧ E.right y=v :=
    E.protectedCore_iff_exterior
      (gramClosedIntervalIntrinsicGraphWedge_left_isTree p W hn0 hδ)
      (gramIntrinsicDamagedGraph_connected (gramMinimalPattern V) hq0)
      (fun y => ∃ j : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern V),y=Sum.inr (Sum.inr j))
      (fun v => ∃ i : gramIntrinsicDirtyOriginalEdges (gramClosedIntervalGluedPattern hk a hn p q W V),
        v=Sum.inr (Sum.inr i))
      (glued_dirty_vertex_iff hk a hn hn0 hq0 p q W V hδ) hP v
  constructor
  · intro hv
    obtain ⟨z,hz⟩ := gramIntrinsicCore_exists_protected
      (gramClosedIntervalGluedPattern hk a hn p q W V) hk v hv
    obtain ⟨y,hy,_⟩ := (gramGluedIntrinsicProtectedVertex_iff hk a hn hn0 hq0 p q W V hδ z).mp hz
    exact (hh ⟨y,hy⟩).mp hv
  · rintro ⟨y,hy,he⟩
    obtain ⟨z,hz⟩ := gramIntrinsicCore_exists_protected (gramMinimalPattern V) hq0 y hy
    exact (hh ⟨z,hz⟩).mpr ⟨y,hy,he⟩

noncomputable def gramGluedIntrinsicCoreVertexEquiv :
    GramIntrinsicCoreVertex (gramMinimalPattern V) ≃
      GramIntrinsicCoreVertex (gramClosedIntervalGluedPattern hk a hn p q W V) :=
  Equiv.ofBijective
    (fun y => ⟨(gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ).right y.val,
      (gramGluedIntrinsicBridgeCore_iff hk a hn hn0 hq0 p q W V hδ _).mpr ⟨y.val,y.property,rfl⟩⟩)
    ⟨by
      intro y z h
      apply Subtype.ext
      exact (gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ).right.injective
        (congrArg Subtype.val h),by
      intro v
      obtain ⟨y,hy,he⟩ := (gramGluedIntrinsicBridgeCore_iff hk a hn hn0 hq0 p q W V hδ v.val).mp v.property
      exact ⟨⟨y,hy⟩,Subtype.ext he⟩⟩

@[simp] theorem gramGluedIntrinsicCoreVertexEquiv_val
    (y : GramIntrinsicCoreVertex (gramMinimalPattern V)) :
    (gramGluedIntrinsicCoreVertexEquiv hk a hn hn0 hq0 p q W V hδ y).val=
      (gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ).right y.val := rfl

noncomputable def gramGluedIntrinsicCoreGraphIso :
    gramIntrinsicCoreGraph (gramMinimalPattern V) ≃g
      gramIntrinsicCoreGraph (gramClosedIntervalGluedPattern hk a hn p q W V) where
  toEquiv := gramGluedIntrinsicCoreVertexEquiv hk a hn hn0 hq0 p q W V hδ
  map_rel_iff' := by
    intro y z
    exact (gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ).right.map_rel_iff

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `intrinsic_attachments` -/

section

/-! # Canonical intrinsic attachment marks survive a leading insertion

The actual core graph, dirty loops, and their core sample neighbors are
transported through the literal exterior maps. The set of attachment
marks therefore changes by a genuine equivalence.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance gluedAttachmentQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance gluedAttachmentCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
variable (p : GramWickPattern n) (q : GramWickPattern (k-n))
variable (W : GramPatternPairing p) (V : GramPatternPairing q)
variable (hδ : gramDimensionDeficit p=0)

noncomputable def gramGluedExteriorDirtyEdgeEquiv :
    gramIntrinsicDirtyOriginalEdges (gramMinimalPattern V) ≃
      gramIntrinsicDirtyOriginalEdges (gramClosedIntervalGluedPattern hk a hn p q W V) := by
  let hc := gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0 p W hδ V.val
  exact Equiv.ofBijective (gramGluedExteriorDirtyEdge hk a hn hn0 hq0 p q W V hc)
    ⟨(gramGluedExteriorDirtyEdge hk a hn hn0 hq0 p q W V hc).injective,by
      intro i
      have hi := (Finset.ext_iff.mp
        (gramGluedIntrinsicDirtyOriginalEdges_eq_exterior hk a hn hn0 hq0 p q W V hδ) i.val).mp i.property
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
      exact ⟨⟨j,hj⟩,Subtype.ext he⟩⟩

@[simp] theorem gramGluedExteriorDirtyEdgeEquiv_val
    (j : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern V)) :
    (gramGluedExteriorDirtyEdgeEquiv hk a hn hn0 hq0 p q W V hδ j).val=
      gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) j.val := rfl

theorem gramGluedExteriorDirtyLoop_iff
    (j : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern V)) :
    GramIntrinsicDirtyLoop (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedExteriorDirtyEdgeEquiv hk a hn hn0 hq0 p q W V hδ j) ↔
      GramIntrinsicDirtyLoop (gramMinimalPattern V) j := by
  let hc := gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0 p W hδ V.val
  let i := gramGluedExteriorDirtyEdgeEquiv hk a hn hn0 hq0 p q W V hδ j
  have hC : (gramActiveSamples (gramClosedIntervalGluedPattern hk a hn p q W V) {i.val}).card=
      (gramActiveSamples (gramMinimalPattern V) {j.val}).card := by
    change (gramIntrinsicDamagedBlockSamples (gramClosedIntervalGluedPattern hk a hn p q W V)
      (gramGluedExteriorDamagedBlock hk a hn hn0 hq0 p q W V hc (.inr j))).card=_
    erw [gramGluedExteriorDamagedBlock_samples hk a hn hn0 hq0 p q W V hc (.inr j)]
    exact Finset.card_image_of_injective _
      (gramGluedSampleExteriorClass_injective hk a hn hn0 hq0 W.val V.val hc)
  have h1 := gramIntrinsic_single_edge_active_card (gramMinimalPattern V) j
  have h2 := gramIntrinsic_single_edge_active_card (gramClosedIntervalGluedPattern hk a hn p q W V) i
  change GramIntrinsicDirtyLoop _ i ↔ _
  by_cases hi : GramIntrinsicDirtyLoop (gramClosedIntervalGluedPattern hk a hn p q W V) i <;>
    by_cases hj : GramIntrinsicDirtyLoop (gramMinimalPattern V) j <;> simp only [hi,hj,ite_true,ite_false] at * <;> omega

theorem gramGluedIntrinsicCoreBasicAttachments_mem
    (y : GramIntrinsicCoreVertex (gramMinimalPattern V)) :
    gramGluedIntrinsicCoreVertexEquiv hk a hn hn0 hq0 p q W V hδ y∈
        gramIntrinsicCoreBasicAttachments (gramClosedIntervalGluedPattern hk a hn p q W V) ↔
      y∈gramIntrinsicCoreBasicAttachments (gramMinimalPattern V) := by
  simp only [gramIntrinsicCoreBasicAttachments,Finset.mem_filter,Finset.mem_univ,true_and]
  change ((gramIntrinsicCoreGraph (gramClosedIntervalGluedPattern hk a hn p q W V)).degree
      (gramGluedIntrinsicCoreGraphIso hk a hn hn0 hq0 p q W V hδ y)≤1 ∨
    3≤(gramIntrinsicCoreGraph (gramClosedIntervalGluedPattern hk a hn p q W V)).degree
      (gramGluedIntrinsicCoreGraphIso hk a hn hn0 hq0 p q W V hδ y)) ↔ _
  rw [(gramGluedIntrinsicCoreGraphIso hk a hn hn0 hq0 p q W V hδ).degree_eq y]

theorem gramGluedIntrinsicCoreLoopNeighborAttachments_mem
    (y : GramIntrinsicCoreVertex (gramMinimalPattern V)) :
    gramGluedIntrinsicCoreVertexEquiv hk a hn hn0 hq0 p q W V hδ y∈
        gramIntrinsicCoreLoopNeighborAttachments (gramClosedIntervalGluedPattern hk a hn p q W V) ↔
      y∈gramIntrinsicCoreLoopNeighborAttachments (gramMinimalPattern V) := by
  simp only [gramIntrinsicCoreLoopNeighborAttachments,Finset.mem_filter,Finset.mem_univ,true_and]
  let e := gramGluedExteriorDirtyEdgeEquiv hk a hn hn0 hq0 p q W V hδ
  let E := gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ
  have hloop (j : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern V)) :
      e j∈gramIntrinsicDirtyLoopEdges (gramClosedIntervalGluedPattern hk a hn p q W V) ↔
        j∈gramIntrinsicDirtyLoopEdges (gramMinimalPattern V) := by
    simp only [gramIntrinsicDirtyLoopEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    exact gramGluedExteriorDirtyLoop_iff hk a hn hn0 hq0 p q W V hδ j
  constructor
  · rintro ⟨i,hi,he⟩
    obtain ⟨j,rfl⟩ := e.surjective i
    refine ⟨j,(hloop j).mp hi,E.right.injective ?_⟩
    exact he
  · rintro ⟨j,hj,he⟩
    refine ⟨e j,(hloop j).mpr hj,?_⟩
    exact congrArg E.right he

theorem gramGluedIntrinsicCoreAttachments_mem
    (y : GramIntrinsicCoreVertex (gramMinimalPattern V)) :
    gramGluedIntrinsicCoreVertexEquiv hk a hn hn0 hq0 p q W V hδ y∈
        gramIntrinsicCoreAttachments (gramClosedIntervalGluedPattern hk a hn p q W V) ↔
      y∈gramIntrinsicCoreAttachments (gramMinimalPattern V) := by
  simp only [gramIntrinsicCoreAttachments,Finset.mem_union,
    gramGluedIntrinsicCoreBasicAttachments_mem hk a hn hn0 hq0 p q W V hδ y,
    gramGluedIntrinsicCoreLoopNeighborAttachments_mem hk a hn hn0 hq0 p q W V hδ y]

noncomputable def gramGluedIntrinsicCoreAttachmentEquiv :
    gramIntrinsicCoreAttachments (gramMinimalPattern V) ≃
      gramIntrinsicCoreAttachments (gramClosedIntervalGluedPattern hk a hn p q W V) :=
  (gramGluedIntrinsicCoreVertexEquiv hk a hn hn0 hq0 p q W V hδ).subtypeEquiv
    (fun y => (gramGluedIntrinsicCoreAttachments_mem hk a hn hn0 hq0 p q W V hδ y).symm)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `intrinsic_endpoints` -/

section

/-! # Literal original endpoint and incidence transport under insertion

The endpoint side is preserved. Actual sample classes, actual block of
an original edge, and the original incidence edge commute with the two
literal interval maps. These are identities of the original objects.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance gluedEndpointQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

def gramLocalCyclicEndpoint {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) :
    GramSampleEndpoint n ↪ GramSampleEndpoint k := gramLocalCyclicCoordinate hk a hn

@[simp] theorem gramLocalCyclicEndpoint_fst {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (x : GramSampleEndpoint n) : (gramLocalCyclicEndpoint hk a hn x).1=gramLocalCyclicEdge hk a hn x.1 := rfl
@[simp] theorem gramLocalCyclicEndpoint_snd {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (x : GramSampleEndpoint n) : (gramLocalCyclicEndpoint hk a hn x).2=x.2 := rfl

noncomputable def gramClosedIntervalEndpointEquiv {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) :
    GramSampleEndpoint n ⊕ GramSampleEndpoint (k-n) ≃ GramSampleEndpoint k :=
  gramClosedIntervalCoordinateEquiv hk a hn

@[simp] theorem gramClosedIntervalEndpointEquiv_inl {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (x : GramSampleEndpoint n) : gramClosedIntervalEndpointEquiv hk a hn (.inl x)=
      gramLocalCyclicEndpoint hk a hn x := rfl
@[simp] theorem gramClosedIntervalEndpointEquiv_inr {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (x : GramSampleEndpoint (k-n)) : gramClosedIntervalEndpointEquiv hk a hn (.inr x)=
      gramLocalCyclicEndpoint hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) x := rfl

section
variable {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
variable (p : GramWickPattern n) (q : GramWickPattern (k-n))
variable (W : GramPatternPairing p) (V : GramPatternPairing q)
variable (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)).r
  (gramChronologicalEdgeAt hk a n) a)
include hn0 hq0 hclose

theorem gramGluedLocalEndpoint_sampleClass (x : GramSampleEndpoint n) :
    gramSampleEndpointClass (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramLocalCyclicEndpoint hk a hn x)=
      gramGluedSampleLocalClass hk a hn W.val V.val hclose
        (gramSampleEndpointClass (gramMinimalPattern W) x) := by
  rcases x with ⟨i,s⟩
  fin_cases s
  · rfl
  · change Quotient.mk _ (nextIndex (gramLocalCyclicEdge hk a hn i))=
      Quotient.mk _ (gramLocalCyclicEdge hk a hn (nextIndex i))
    exact Quotient.sound (gramLocalCyclicEdge_next_setoid _ hk a hn hclose i)

theorem gramGluedExteriorEndpoint_sampleClass (x : GramSampleEndpoint (k-n)) :
    gramSampleEndpointClass (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramLocalCyclicEndpoint hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) x)=
      gramGluedSampleExteriorClass hk a hn W.val V.val hclose
        (gramSampleEndpointClass (gramMinimalPattern V) x) := by
  rcases x with ⟨i,s⟩
  fin_cases s
  · rfl
  · change Quotient.mk _ (nextIndex (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) i))=Quotient.mk _
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) (nextIndex i))
    exact Quotient.sound (gramLocalCyclicEdge_next_setoid _ hk
      (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
      (gramLocalInterval_closing_complement (gramClosedIntervalGluedPattern hk a hn p q W V)
        hk a hn hclose) i)

theorem gramGluedLocalIntrinsicBlockOfEdge (hδ : gramDimensionDeficit p=0) (i : Fin n) :
    gramIntrinsicDamagedBlockOfEdge (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramLocalCyclicEdge hk a hn i)=
      gramGluedLocalDamagedBlock hk a hn hn0 hq0 p q W V hclose hδ
        (gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern W) i) := by
  have hm : gramLocalCyclicEdge hk a hn i∈
      gramIntrinsicDamagedBlockEdges (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedLocalDamagedBlock hk a hn hn0 hq0 p q W V hclose hδ
          (gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern W) i)) := by
    erw [gramGluedLocalDamagedBlock_edges hk a hn hn0 hq0 p q W V hclose hδ]
    exact Finset.mem_image.mpr ⟨i,gramIntrinsicDamagedBlockOfEdge_mem _ i,rfl⟩
  exact gramIntrinsicDamagedBlock_mem_unique _ (gramClosedIntervalGluedPairing hk a hn p q W V)
    _ _ _ (gramIntrinsicDamagedBlockOfEdge_mem _ _) hm

theorem gramGluedExteriorIntrinsicBlockOfEdge (i : Fin (k-n)) :
    gramIntrinsicDamagedBlockOfEdge (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) i)=
      gramGluedExteriorDamagedBlock hk a hn hn0 hq0 p q W V hclose
        (gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern V) i) := by
  have hm : gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) i∈
      gramIntrinsicDamagedBlockEdges (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedExteriorDamagedBlock hk a hn hn0 hq0 p q W V hclose
          (gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern V) i)) := by
    erw [gramGluedExteriorDamagedBlock_edges hk a hn hn0 hq0 p q W V hclose]
    exact Finset.mem_image.mpr ⟨i,gramIntrinsicDamagedBlockOfEdge_mem _ i,rfl⟩
  exact gramIntrinsicDamagedBlock_mem_unique _ (gramClosedIntervalGluedPairing hk a hn p q W V)
    _ _ _ (gramIntrinsicDamagedBlockOfEdge_mem _ _) hm

theorem gramGluedLocalEndpointEdge (hδ : gramDimensionDeficit p=0) (x : GramSampleEndpoint n) :
    gramIntrinsicEndpointEdge (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramLocalCyclicEndpoint hk a hn x)=
      Sym2.map (gramGluedLocalIntrinsicVertex hk a hn hn0 hq0 p q W V hclose hδ)
        (gramIntrinsicEndpointEdge (gramMinimalPattern W) x) := by
  unfold gramIntrinsicEndpointEdge
  erw [gramGluedLocalEndpoint_sampleClass hk a hn hn0 hq0 p q W V hclose x,
    gramGluedLocalIntrinsicBlockOfEdge hk a hn hn0 hq0 p q W V hclose hδ x.1]
  rfl

theorem gramGluedExteriorEndpointEdge (x : GramSampleEndpoint (k-n)) :
    gramIntrinsicEndpointEdge (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramLocalCyclicEndpoint hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) x)=
      Sym2.map (gramGluedExteriorIntrinsicVertex hk a hn hn0 hq0 p q W V hclose)
        (gramIntrinsicEndpointEdge (gramMinimalPattern V) x) := by
  unfold gramIntrinsicEndpointEdge
  erw [gramGluedExteriorEndpoint_sampleClass hk a hn hn0 hq0 p q W V hclose x,
    gramGluedExteriorIntrinsicBlockOfEdge hk a hn hn0 hq0 p q W V hclose x.1]
  rfl

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `intrinsic_tagged_ports` -/

section

/-! # Actual attachment-tagged original core ports under leading insertion

Every retained core incidence is exterior. The literal original endpoint
map preserves its side, while the tag is transported by the actual
attachment equivalence. Distinct attachment tags over the same original
endpoint remain distinct. No deduplication or core-stability premise is
supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance gluedTaggedPortQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance gluedTaggedPortCoreFintype {j : ℕ} (r : GramWickPattern j) :
    Fintype (GramIntrinsicCoreVertex r) := Fintype.ofFinite _

section
variable {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
variable (p : GramWickPattern n) (q : GramWickPattern (k-n))
variable (W : GramPatternPairing p) (V : GramPatternPairing q)
variable (hδ : gramDimensionDeficit p=0)
include hn0 hq0 hδ

local notation "G" => gramClosedIntervalGluedPattern hk a hn p q W V
local notation "L" => gramMinimalPattern W
local notation "H" => gramMinimalPattern V
local notation "E" => gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ
local notation "C" => gramGluedIntrinsicCoreVertexEquiv hk a hn hn0 hq0 p q W V hδ
local notation "A" => gramGluedIntrinsicCoreAttachmentEquiv hk a hn hn0 hq0 p q W V hδ
local notation "ι" => gramLocalCyclicEndpoint hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
local notation "hc" => gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0 p W hδ V.val

private theorem local_block_not_core (B : GramIntrinsicDamagedBlock L) :
    ¬GramIntrinsicBridgeCore G
      (Sum.inr (gramGluedLocalDamagedBlock hk a hn hn0 hq0 p q W V hc hδ B)) := by
  intro hb
  obtain ⟨y,hy,he⟩ := (gramGluedIntrinsicBridgeCore_iff hk a hn hn0 hq0 p q W V hδ _).mp hb
  cases y with
  | inl S => cases he
  | inr D =>
    exact gramGluedDamagedBlock_no_cross hk a hn hn0 hq0 p q W V hc hδ B D (Sum.inr.inj he).symm

/-- Both ends of the incidence must lie in the core. A hanging local edge
can touch the shared core sample, but its block is outside the core. -/
theorem gramGluedCoreEndpoint_is_exterior (x : GramSampleEndpoint k)
    (u v : GramIntrinsicCoreVertex G) (he : gramIntrinsicEndpointEdge G x=s(u.val,v.val)) :
    ∃ y : GramSampleEndpoint (k-n),ι y=x := by
  obtain ⟨z,rfl⟩ := (gramClosedIntervalEndpointEquiv hk a hn).surjective x
  cases z with
  | inr z => exact ⟨z,rfl⟩
  | inl z =>
    have hb : GramIntrinsicBridgeCore G (Sum.inr (gramIntrinsicDamagedBlockOfEdge G
        (gramLocalCyclicEdge hk a hn z.1))) := by
      change s(Sum.inl (gramSampleEndpointClass G (gramLocalCyclicEndpoint hk a hn z)),
        Sum.inr (gramIntrinsicDamagedBlockOfEdge G (gramLocalCyclicEdge hk a hn z.1)))=s(u.val,v.val) at he
      rcases Sym2.eq_iff.mp he with ⟨_,hB⟩|⟨_,hB⟩
      · exact hB.symm ▸ v.property
      · exact hB.symm ▸ u.property
    erw [gramGluedLocalIntrinsicBlockOfEdge hk a hn hn0 hq0 p q W V hc hδ z.1] at hb
    exact False.elim (local_block_not_core hk a hn hn0 hq0 p q W V hδ _ hb)

private theorem exterior_endpoint_edge (x : GramSampleEndpoint (k-n)) :
    gramIntrinsicEndpointEdge G (ι x)=Sym2.map (E).right (gramIntrinsicEndpointEdge H x) :=
  gramGluedExteriorEndpointEdge hk a hn hn0 hq0 p q W V hc x

theorem gramGluedCorePortFiber_mem_iff (u v : GramIntrinsicCoreVertex H)
    (x : GramSampleEndpoint (k-n)) :
    ι x∈gramIntrinsicCorePortFiber G (C u) (C v) ↔ x∈gramIntrinsicCorePortFiber H u v := by
  simp only [gramIntrinsicCorePortFiber,Finset.mem_filter,Finset.mem_univ,true_and]
  erw [exterior_endpoint_edge hk a hn hn0 hq0 p q W V hδ x,
    gramGluedIntrinsicCoreVertexEquiv_val hk a hn hn0 hq0 p q W V hδ u,
    gramGluedIntrinsicCoreVertexEquiv_val hk a hn hn0 hq0 p q W V hδ v]
  change Sym2.map (E).right (gramIntrinsicEndpointEdge H x)=Sym2.map (E).right s(u.val,v.val) ↔ _
  exact (Sym2.map.injective (E).right.injective).eq_iff

theorem gramGluedCoreAttachmentPortsAt_mem_iff (u : GramIntrinsicCoreVertex H)
    (x : GramSampleEndpoint (k-n)) :
    ι x∈gramIntrinsicCoreAttachmentPortsAt G (C u) ↔ x∈gramIntrinsicCoreAttachmentPortsAt H u := by
  constructor
  · intro hx
    obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.mp hx
    let v0 := (C).symm v
    have hv' : (gramIntrinsicCoreGraph G).Adj (C u) v := by
      simpa only [SimpleGraph.mem_neighborFinset] using hv
    have hv0 : (gramIntrinsicCoreGraph G).Adj (C u) (C v0) := by
      simpa only [v0,Equiv.apply_symm_apply] using hv' 
    have hx0 : ι x∈gramIntrinsicCorePortFiber G (C u) (C v0) := by
      simpa only [v0,Equiv.apply_symm_apply] using hxv
    refine Finset.mem_biUnion.mpr ⟨v0,?_,
      (gramGluedCorePortFiber_mem_iff hk a hn hn0 hq0 p q W V hδ u v0 x).mp hx0⟩
    simpa only [SimpleGraph.mem_neighborFinset] using
      ((gramGluedIntrinsicCoreGraphIso hk a hn hn0 hq0 p q W V hδ).map_rel_iff.mp hv0)
  · intro hx
    obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_biUnion.mpr ⟨C v,?_,
      (gramGluedCorePortFiber_mem_iff hk a hn hn0 hq0 p q W V hδ u v x).mpr hxv⟩
    have hv' : (gramIntrinsicCoreGraph H).Adj u v := by
      simpa only [SimpleGraph.mem_neighborFinset] using hv
    have ht := (gramGluedIntrinsicCoreGraphIso hk a hn hn0 hq0 p q W V hδ).map_rel_iff.mpr hv'
    change (gramIntrinsicCoreGraph G).Adj (C u) (C v) at ht
    simpa only [SimpleGraph.mem_neighborFinset] using ht

theorem gramGluedCoreAttachmentPort_is_exterior (u : GramIntrinsicCoreVertex G)
    (x : GramSampleEndpoint k) (hx : x∈gramIntrinsicCoreAttachmentPortsAt G u) :
    ∃ y : GramSampleEndpoint (k-n),ι y=x := by
  obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.mp hx
  exact gramGluedCoreEndpoint_is_exterior hk a hn hn0 hq0 p q W V hδ x u v
    (Finset.mem_filter.mp hxv).2

noncomputable def gramGluedIntrinsicTaggedCorePort (z : GramIntrinsicTaggedCorePort H) :
    GramIntrinsicTaggedCorePort G :=
  ⟨A z.1,⟨ι z.2.val,
    (gramGluedCoreAttachmentPortsAt_mem_iff hk a hn hn0 hq0 p q W V hδ z.1.val z.2.val).mpr
      z.2.property⟩⟩

@[simp] theorem gramGluedIntrinsicTaggedCorePort_attachment (z : GramIntrinsicTaggedCorePort H) :
    (gramGluedIntrinsicTaggedCorePort hk a hn hn0 hq0 p q W V hδ z).1=A z.1 := rfl
@[simp] theorem gramGluedIntrinsicTaggedCorePort_original (z : GramIntrinsicTaggedCorePort H) :
    gramIntrinsicTaggedCorePort_original (gramGluedIntrinsicTaggedCorePort hk a hn hn0 hq0 p q W V hδ z)=
      ι (gramIntrinsicTaggedCorePort_original z) := rfl

theorem gramGluedIntrinsicTaggedCorePort_bijective :
    Function.Bijective (gramGluedIntrinsicTaggedCorePort hk a hn hn0 hq0 p q W V hδ) := by
  constructor
  · intro z w h
    apply tagged_port_data_injective H
    have ht : A z.1=A w.1 := congrArg Sigma.fst h
    have ho : ι z.2.val=ι w.2.val := congrArg gramIntrinsicTaggedCorePort_original h
    exact Prod.ext ((A).injective ht) ((ι).injective ho)
  · intro z
    let u := (A).symm z.1
    obtain ⟨y,hy⟩ := gramGluedCoreAttachmentPort_is_exterior hk a hn hn0 hq0 p q W V hδ
      z.1.val z.2.val z.2.property
    have hu : A u=z.1 := (A).apply_symm_apply z.1
    have hut : C u.val=z.1.val := congrArg Subtype.val hu
    have htag : z.2.val∈gramIntrinsicCoreAttachmentPortsAt G (C u.val) :=
      (congrArg (fun v : GramIntrinsicCoreVertex G => z.2.val∈gramIntrinsicCoreAttachmentPortsAt G v) hut).mpr
        z.2.property
    have hyG : ι y∈gramIntrinsicCoreAttachmentPortsAt G (C u.val) :=
      (congrArg (fun x : GramSampleEndpoint k => x∈gramIntrinsicCoreAttachmentPortsAt G (C u.val)) hy).mpr htag
    have hyH := (gramGluedCoreAttachmentPortsAt_mem_iff hk a hn hn0 hq0 p q W V hδ u.val y).mp hyG
    refine ⟨⟨u,⟨y,hyH⟩⟩,tagged_port_data_injective G ?_⟩
    exact Prod.ext hu hy

/-- Actual tags are retained even if two attachment tags project to the
same original endpoint. This is a genuine finite bijection. -/
noncomputable def gramGluedIntrinsicTaggedCorePortEquiv :
    GramIntrinsicTaggedCorePort H ≃ GramIntrinsicTaggedCorePort G :=
  Equiv.ofBijective (gramGluedIntrinsicTaggedCorePort hk a hn hn0 hq0 p q W V hδ)
    (gramGluedIntrinsicTaggedCorePort_bijective hk a hn hn0 hq0 p q W V hδ)

@[simp] theorem gramGluedIntrinsicTaggedCorePortEquiv_original (z : GramIntrinsicTaggedCorePort H) :
    gramIntrinsicTaggedCorePort_original (gramGluedIntrinsicTaggedCorePortEquiv hk a hn hn0 hq0 p q W V hδ z)=
      ι (gramIntrinsicTaggedCorePort_original z) := rfl

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
