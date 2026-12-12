import graph.offdiag.gram.sample.attachment_normalization_step
import graph.offdiag.gram.sample.bridge
import graph.offdiag.gram.local.closed
import graph.offdiag.gram.intrinsic.attachment_erasure
import graph.offdiag.gram.glued.intrinsic_tagged_ports
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.glued.support_degrees
import graph.graph.root_wedge_transport
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-!
# Bridge retained block

This module collects the following parts, each in its own section:

- `bridge_local_leading`: Genuine generated leading words on sample-side bridge branches
- `bridge_erasure`: Erasing an actual canonical sample attachment preserves the core
- `bridge_core_marks`: Exact enriched marks after erasing a genuine clean bridge branch
- `bridge_graph_wedge`: The actual original graph splits as the erased tree and its exterior
- `bridge_core_status`: Actual core status at every retained vertex of a clean branch erasure
- `bridge_degree_drop`: Strict degree decrease when a real clean sample branch is erased
- `bridge_retained_block`: A clean retained core block survives every nested sample branch erasure
-/

/-! ## `bridge_local_leading` -/

section

/-! # Genuine generated leading words on sample-side bridge branches

Exact original class images and actual finite-tree Euler accounting prove
zero local deficit. The same restricted original mate then generates both
local kernels. The root sample need not belong to the global core.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- Exact zero deficit of the literal whole-component local interval. -/
theorem gramSampleBridgeClosedInterval_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y))
    (hfree : ∀v,GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y v →
      ¬GramIntrinsicBridgeCore p v)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    gramDimensionDeficit (gramLocalClosedPattern p hk I.start I.bound)=0 := by
  have hs := gramSampleBridgeLocalClosedPattern_sample_card p W hk a y hbridge I
  have hc := gramSampleBridgeLocalClosedPattern_coordinate_card p W hk a y hfree I
  have hE := gramSampleBridgeRootFar_euler p W hk (Quotient.mk p.sample a) y hxy hbridge hfree
  have hlen : I.length=(gramIntrinsicFarEdges p (.inl (Quotient.mk p.sample a)) y).card := by
    rw [←I.edges_eq,gramLocalCyclicEdges_card]
  rw [←hlen] at hE
  have hEi : (I.length : ℤ)=
      ((gramIntrinsicFarSampleClasses p (.inl (Quotient.mk p.sample a)) y).card : ℤ)+
      ((gramIntrinsicFarBlocks p (.inl (Quotient.mk p.sample a)) y).card : ℤ) := by
    exact_mod_cast hE
  unfold gramDimensionDeficit
  rw [hs,hc]
  push_cast
  omega

/-- The actual original restricted pairing; cleanliness is proved from hfree. -/
noncomputable def gramSampleBridgeLocalClosedPairing {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hfree : ∀v,GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y v →
      ¬GramIntrinsicBridgeCore p v)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    GramPatternPairing (gramLocalClosedPattern p hk I.start I.bound) :=
  gramSampleBridgeClosedPairing p W hk a y
    (fun B hB => gramSampleBridgeFarBlocks_clean_of_not_core p _ y hfree B hB) I

/-- Neither local sample nor coordinate generation is a supplied premise. -/
theorem gramSampleBridgeClosedInterval_minimal {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y))
    (hfree : ∀v,GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y v →
      ¬GramIntrinsicBridgeCore p v)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    gramMinimalPattern (gramSampleBridgeLocalClosedPairing p W hk a y hfree I)=
      gramLocalClosedPattern p hk I.start I.bound :=
  gramMinimalPattern_eq_of_zero_deficit _ (gramSampleBridgeLocalClosedPairing p W hk a y hfree I)
    I.positive (gramSampleBridgeClosedInterval_zero_deficit p W hk a y hxy hbridge hfree I)

/-- A genuine original sample-side branch supplies an actual generated leading configuration. -/
noncomputable def gramSampleBridgeMinimalConfiguration {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y))
    (hfree : ∀v,GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y v →
      ¬GramIntrinsicBridgeCore p v) :
    let I := gramSampleBridgeClosedInterval p W hk a y hxy hbridge
    GramMinimalConfiguration I.length := by
  let I := gramSampleBridgeClosedInterval p W hk a y hxy hbridge
  exact ⟨gramLocalClosedPattern p hk I.start I.bound,
    gramSampleBridgeLocalClosedPairing p W hk a y hfree I,
    gramSampleBridgeClosedInterval_minimal p W hk a y hxy hbridge hfree I⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_erasure` -/

section

/-! # Erasing an actual canonical sample attachment preserves the core

The removed component is a derived genuine leading word. Restricting the
same original mate to it and its complementary interval, then gluing,
recovers the original generated pattern. Thus the canonical core of its
actual exterior is isomorphic to the original core; no stability premise
is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance sampleBridgeErasureQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance sampleBridgeErasureCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0 < k) (a : Fin k)
variable (y : GramIntrinsicDamagedVertex p)
variable (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
variable (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y))
variable (hfree : ∀v,GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y v → ¬GramIntrinsicBridgeCore p v)
variable (b : GramIntrinsicDamagedBlock p) (hb : GramIntrinsicBridgeCore p (.inr b))
variable (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y)

include W hfree hb in
/-- An actual retained core block supplies an original exterior edge. -/
theorem GramIntrinsicSampleAttachmentClosedInterval.bridge_length_lt : I.length< k := by
  obtain ⟨e,he⟩ : (gramIntrinsicDamagedBlockEdges p b).Nonempty := by
    cases b with
    | inl B => exact gramIntrinsicCleanBlockEdges_nonempty p B
    | inr d => exact Finset.singleton_nonempty d.val
  have heN : e∉gramIntrinsicFarEdges p (.inl (Quotient.mk p.sample a)) y := by
    intro heF
    have hf := (mem_gramIntrinsicFarEdges_iff_blockOfEdge p W _ y e).mp heF
    have hB := gramIntrinsicDamagedBlock_mem_unique p W e _ b
      (gramIntrinsicDamagedBlockOfEdge_mem p e) he
    rw [hB] at hf
    exact hfree _ hf hb
  have hlt : (gramIntrinsicFarEdges p (.inl (Quotient.mk p.sample a)) y).card< k := by
    have hss : gramIntrinsicFarEdges p (.inl (Quotient.mk p.sample a)) y ⊂ Finset.univ :=
      (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr ⟨e,Finset.mem_univ _,heN⟩
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_lt_card hss
  rw [I.length_eq_farEdges_card p hk a y]
  exact hlt

noncomputable def GramIntrinsicSampleAttachmentClosedInterval.bridgeExteriorPairing :
    GramPatternPairing (gramLocalClosedPattern p hk
      (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length)) :=
  gramLocalExteriorPairing p W hk I.start I.bound I.closes
    (gramSampleBridgeClosedInterval_mate_closed p W hk a y (fun B hB => gramSampleBridgeFarBlocks_clean_of_not_core p _ y hfree B hB) I)

/-- The exact original colored mate is recovered, not merely its graph. -/
theorem GramIntrinsicSampleAttachmentClosedInterval.bridge_rebuild_raw :
    gramClosedIntervalGlue hk I.start I.bound
      (gramSampleBridgeClosedPairing p W hk a y (fun B hB => gramSampleBridgeFarBlocks_clean_of_not_core p _ y hfree B hB) I).val
      (I.bridgeExteriorPairing p W hk a y hfree).val=W.val :=
  gramClosedIntervalGlue_restrictions_eq hk I.start I.bound W.val
    (gramSampleBridgeClosedInterval_mate_closed p W hk a y (fun B hB => gramSampleBridgeFarBlocks_clean_of_not_core p _ y hfree B hB) I)

include hmin in
/-- Generation of the original kernels identifies the entire rebuilt pattern. -/
theorem GramIntrinsicSampleAttachmentClosedInterval.bridge_rebuild_pattern :
    gramClosedIntervalGluedPattern hk I.start I.bound
      (gramLocalClosedPattern p hk I.start I.bound)
      (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
        (Nat.sub_le k I.length))
      (gramSampleBridgeClosedPairing p W hk a y (fun B hB => gramSampleBridgeFarBlocks_clean_of_not_core p _ y hfree B hB) I)
      (I.bridgeExteriorPairing p W hk a y hfree)=p := by
  apply GramWickPattern.ext
  · change gramSampleSetoid (gramClosedIntervalGlue hk I.start I.bound _ _)=p.sample
    rw [I.bridge_rebuild_raw p W hk a y hfree]
    exact congrArg GramWickPattern.sample hmin
  · change gramCoordinateSetoid (gramClosedIntervalGlue hk I.start I.bound _ _)=p.coordinate
    rw [I.bridge_rebuild_raw p W hk a y hfree]
    exact congrArg GramWickPattern.coordinate hmin

include hxy hbridge b hb in
noncomputable def GramIntrinsicSampleAttachmentClosedInterval.bridgeExteriorCoreGraphIso :
    gramIntrinsicCoreGraph (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree)) ≃g
      gramIntrinsicCoreGraph p := by
  have hG := I.bridge_rebuild_pattern p W hmin hk a y hfree
  have hδ := gramSampleBridgeClosedInterval_zero_deficit p W hk a y hxy hbridge hfree I
  have hq : 0< k-I.length := by have hh := I.bridge_length_lt p W hk a y hfree b hb;omega
  have e := gramGluedIntrinsicCoreGraphIso hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (gramSampleBridgeClosedPairing p W hk a y (fun B hB => gramSampleBridgeFarBlocks_clean_of_not_core p _ y hfree B hB) I) (I.bridgeExteriorPairing p W hk a y hfree) hδ
  exact (congrArg (fun G : GramWickPattern k =>
    gramIntrinsicCoreGraph (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree)) ≃g
      gramIntrinsicCoreGraph G) hG).mp e

include hmin hxy hbridge b hb in
/-- The literal exterior retains exactly the original dimension deficit. -/
theorem GramIntrinsicSampleAttachmentClosedInterval.bridge_deficit_eq_exterior :
    gramDimensionDeficit p=
      gramDimensionDeficit (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree)) := by
  have hδ := gramSampleBridgeClosedInterval_zero_deficit p W hk a y hxy hbridge hfree I
  have hq : 0< k-I.length := by have hh := I.bridge_length_lt p W hk a y hfree b hb;omega
  have h := gramClosedIntervalGluedPattern_deficit_of_zero_deficit hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (gramSampleBridgeClosedPairing p W hk a y (fun B hB => gramSampleBridgeFarBlocks_clean_of_not_core p _ y hfree B hB) I) (I.bridgeExteriorPairing p W hk a y hfree) hδ
  rw [I.bridge_rebuild_pattern p W hmin hk a y hfree] at h
  exact h

include hmin hxy hbridge b hb in
/-- Exact factorization of the original generated numerical weight after
one actual canonical erasure. The exterior owns the shared root label. -/
theorem GramIntrinsicSampleAttachmentClosedInterval.bridge_generated_weight_factorization (d m : ℕ) :
    gramGeneratedColorWeight W.val d m=
      gramRootedGeneratedColorWeight (gramSampleBridgeClosedPairing p W hk a y (fun B hB => gramSampleBridgeFarBlocks_clean_of_not_core p _ y hfree B hB) I).val I.positive d m*
        gramGeneratedColorWeight (I.bridgeExteriorPairing p W hk a y hfree).val d m := by
  have hδ := gramSampleBridgeClosedInterval_zero_deficit p W hk a y hxy hbridge hfree I
  have hq : 0< k-I.length := by have hh := I.bridge_length_lt p W hk a y hfree b hb;omega
  have h := gramClosedIntervalGeneratedColorWeight_of_zero_deficit (d := d) (m := m)
    hk I.start I.bound I.positive hq (gramLocalClosedPattern p hk I.start I.bound)
    (gramSampleBridgeClosedPairing p W hk a y (fun B hB => gramSampleBridgeFarBlocks_clean_of_not_core p _ y hfree B hB) I) hδ (I.bridgeExteriorPairing p W hk a y hfree).val
  rw [I.bridge_rebuild_raw p W hk a y hfree] at h
  exact h

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_core_marks` -/

section

/-! # Exact enriched marks after erasing a genuine clean bridge branch -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
noncomputable local instance bridgeMarksQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance bridgeMarksCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0 < k) (a : Fin k)
variable (y : GramIntrinsicDamagedVertex p)
variable (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
variable (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y))
variable (hfree : ∀v,GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y v → ¬GramIntrinsicBridgeCore p v)
variable (b : GramIntrinsicDamagedBlock p) (hb : GramIntrinsicBridgeCore p (.inr b))
variable (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y)

include hmin hxy hbridge b hb in
noncomputable def GramIntrinsicSampleAttachmentClosedInterval.bridgeExteriorAttachmentEquiv :
    gramIntrinsicCoreAttachments (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree)) ≃
      gramIntrinsicCoreAttachments p := by
  have hG := I.bridge_rebuild_pattern p W hmin hk a y hfree
  have hδ := gramSampleBridgeClosedInterval_zero_deficit p W hk a y hxy hbridge hfree I
  have hq : 0< k-I.length := by have hh := I.bridge_length_lt p W hk a y hfree b hb;omega
  have e := gramGluedIntrinsicCoreAttachmentEquiv hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (gramSampleBridgeLocalClosedPairing p W hk a y hfree I)
    (I.bridgeExteriorPairing p W hk a y hfree) hδ
  exact (congrArg (fun G : GramWickPattern k =>
    gramIntrinsicCoreAttachments (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree)) ≃
      gramIntrinsicCoreAttachments G) hG).mp e

include hmin hxy hbridge b hb in
noncomputable def GramIntrinsicSampleAttachmentClosedInterval.bridgeExteriorTaggedPortEquiv :
    GramIntrinsicTaggedCorePort (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree)) ≃
      GramIntrinsicTaggedCorePort p := by
  have hG := I.bridge_rebuild_pattern p W hmin hk a y hfree
  have hδ := gramSampleBridgeClosedInterval_zero_deficit p W hk a y hxy hbridge hfree I
  have hq : 0< k-I.length := by have hh := I.bridge_length_lt p W hk a y hfree b hb;omega
  have e := gramGluedIntrinsicTaggedCorePortEquiv hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (gramSampleBridgeLocalClosedPairing p W hk a y hfree I)
    (I.bridgeExteriorPairing p W hk a y hfree) hδ
  exact (congrArg (fun G : GramWickPattern k =>
    GramIntrinsicTaggedCorePort (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree)) ≃
      GramIntrinsicTaggedCorePort G) hG).mp e

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_graph_wedge` -/

section

/-! # The actual original graph splits as the erased tree and its exterior -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramClosedIntervalIntrinsicGraphWedge_root_sample {k n : ℕ}
    (hk : 0< k) (a : Fin k) (hn : n≤ k) (hn0 : 0< n) (hq0 : 0< k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hδ : gramDimensionDeficit p=0) :
    (gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ).left
      (gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ).leftRoot=
      .inl (Quotient.mk (gramClosedIntervalGluedPattern hk a hn p q W V).sample a) := by
  change Sum.inl (Quotient.mk _ (gramLocalCyclicEdge hk a hn (⟨0,hn0⟩ : Fin n)))=_
  change Sum.inl (Quotient.mk _ (gramChronologicalEdgeAt hk a 0))=_
  rw [gramChronologicalEdgeAt_zero]
  rfl

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0 < k) (a : Fin k)
variable (y : GramIntrinsicDamagedVertex p)
variable (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
variable (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y))
variable (hfree : ∀v,GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y v → ¬GramIntrinsicBridgeCore p v)
variable (b : GramIntrinsicDamagedBlock p) (hb : GramIntrinsicBridgeCore p (.inr b))
variable (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y)

include hmin in
 theorem GramIntrinsicSampleAttachmentClosedInterval.bridge_rebuild_pattern_local :
    gramClosedIntervalGluedPattern hk I.start I.bound
      (gramLocalClosedPattern p hk I.start I.bound)
      (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
        (Nat.sub_le k I.length))
      (gramSampleBridgeLocalClosedPairing p W hk a y hfree I)
      (I.bridgeExteriorPairing p W hk a y hfree)=p := by
  exact I.bridge_rebuild_pattern p W hmin hk a y hfree

include hmin hxy hbridge b hb in
noncomputable def GramIntrinsicSampleAttachmentClosedInterval.bridgeGraphWedge :
    GraphRootWedge
      (gramIntrinsicDamagedGraph (gramMinimalPattern (gramSampleBridgeLocalClosedPairing p W hk a y hfree I)))
      (gramIntrinsicDamagedGraph (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree)))
      (gramIntrinsicDamagedGraph p) := by
  have hδ := gramSampleBridgeClosedInterval_zero_deficit p W hk a y hxy hbridge hfree I
  have hq : 0< k-I.length := by have hh := I.bridge_length_lt p W hk a y hfree b hb;omega
  let E := gramClosedIntervalIntrinsicGraphWedge hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (gramSampleBridgeLocalClosedPairing p W hk a y hfree I)
    (I.bridgeExteriorPairing p W hk a y hfree) hδ
  exact E.mapTarget (gramIntrinsicDamagedGraphIsoOfEq
    (I.bridge_rebuild_pattern_local p W hmin hk a y hfree))

include hmin hxy hbridge b hb in
 theorem GramIntrinsicSampleAttachmentClosedInterval.bridgeGraphWedge_root_sample :
    (I.bridgeGraphWedge p W hmin hk a y hxy hbridge hfree b hb).left
      (I.bridgeGraphWedge p W hmin hk a y hxy hbridge hfree b hb).leftRoot=
      .inl (Quotient.mk p.sample a) := by
  have hδ := gramSampleBridgeClosedInterval_zero_deficit p W hk a y hxy hbridge hfree I
  have hq : 0< k-I.length := by have hh := I.bridge_length_lt p W hk a y hfree b hb;omega
  let E := gramClosedIntervalIntrinsicGraphWedge hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (gramSampleBridgeLocalClosedPairing p W hk a y hfree I)
    (I.bridgeExteriorPairing p W hk a y hfree) hδ
  let e := gramIntrinsicDamagedGraphIsoOfEq (I.bridge_rebuild_pattern_local p W hmin hk a y hfree)
  change e (E.left E.leftRoot)=Sum.inl (Quotient.mk p.sample a)
  have hr := gramClosedIntervalIntrinsicGraphWedge_root_sample hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (gramSampleBridgeLocalClosedPairing p W hk a y hfree I)
    (I.bridgeExteriorPairing p W hk a y hfree) hδ
  change E.left E.leftRoot=_ at hr
  rw [hr]
  change gramIntrinsicDamagedGraphIsoOfEq (I.bridge_rebuild_pattern_local p W hmin hk a y hfree)
    (.inl (Quotient.mk _ I.start))=_
  rw [gramIntrinsicDamagedGraphIsoOfEq_sample]
  exact congrArg Sum.inl (Quotient.sound I.starts_at_root)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_core_status` -/

section

/-! # Actual core status at every retained vertex of a clean branch erasure -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramClosedIntervalIntrinsicGraphWedge_right_core_iff {k n : ℕ}
    (hk : 0< k) (a : Fin k) (hn : n≤ k) (hn0 : 0< n) (hq0 : 0< k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hδ : gramDimensionDeficit p=0) (v : GramIntrinsicDamagedVertex (gramMinimalPattern V)) :
    GramIntrinsicBridgeCore (gramClosedIntervalGluedPattern hk a hn p q W V)
      ((gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ).right v) ↔
      GramIntrinsicBridgeCore (gramMinimalPattern V) v := by
  rw [gramGluedIntrinsicBridgeCore_iff hk a hn hn0 hq0 p q W V hδ]
  constructor
  · rintro ⟨u,hu,he⟩
    have huv := (gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ).right.injective he
    exact huv ▸ hu
  · intro hv
    exact ⟨v,hv,rfl⟩

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0 < k) (a : Fin k)
variable (y : GramIntrinsicDamagedVertex p)
variable (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
variable (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y))
variable (hfree : ∀v,GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y v → ¬GramIntrinsicBridgeCore p v)
variable (b : GramIntrinsicDamagedBlock p) (hb : GramIntrinsicBridgeCore p (.inr b))
variable (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y)

include hmin hxy hbridge b hb in
 theorem GramIntrinsicSampleAttachmentClosedInterval.bridgeGraphWedge_right_core_iff
    (v : GramIntrinsicDamagedVertex (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree))) :
    GramIntrinsicBridgeCore p ((I.bridgeGraphWedge p W hmin hk a y hxy hbridge hfree b hb).right v) ↔
      GramIntrinsicBridgeCore (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree)) v := by
  unfold GramIntrinsicSampleAttachmentClosedInterval.bridgeGraphWedge
  rw [GraphRootWedge.mapTarget_right,gramIntrinsicDamagedGraphIsoOfEq_core_iff]
  exact gramClosedIntervalIntrinsicGraphWedge_right_core_iff _ _ _ _ _ _ _ _ _ _ _

include hmin hxy hbridge b hb in
/-- Even when the erased branch was rooted outside the core, that same
sample root remains outside the actual exterior core. -/
 theorem GramIntrinsicSampleAttachmentClosedInterval.bridgeExteriorRoot_not_core
    (hroot : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a))) :
    ¬GramIntrinsicBridgeCore (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree))
      (I.bridgeGraphWedge p W hmin hk a y hxy hbridge hfree b hb).rightRoot := by
  intro hc
  have h := (I.bridgeGraphWedge_right_core_iff p W hmin hk a y hxy hbridge hfree b hb _).mpr hc
  have he := (I.bridgeGraphWedge p W hmin hk a y hxy hbridge hfree b hb).root_eq
  rw [←he,I.bridgeGraphWedge_root_sample p W hmin hk a y hxy hbridge hfree b hb] at h
  exact hroot h

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_degree_drop` -/

section

/-! # Strict degree decrease when a real clean sample branch is erased -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
noncomputable local instance bridgeDegreeQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

 theorem gramIntrinsicDamagedGraph_sample_degree_pos {k : ℕ} (p : GramWickPattern k)
    (i : Fin k) :
    0<(gramIntrinsicDamagedGraph p).degree (.inl (Quotient.mk p.sample i)) := by
  have h : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample i))
      (.inr (gramIntrinsicDamagedBlockOfEdge p i)) :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ _
      (gramIntrinsicDamagedBlockOfEdge_mem p i))
  exact h.degree_pos_left

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0 < k) (a : Fin k)
variable (y : GramIntrinsicDamagedVertex p)
variable (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
variable (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y))
variable (hfree : ∀v,GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y v → ¬GramIntrinsicBridgeCore p v)
variable (b : GramIntrinsicDamagedBlock p) (hb : GramIntrinsicBridgeCore p (.inr b))
variable (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y)

include hmin hxy hbridge b hb in
/-- The root retained in the actual exterior has strictly fewer neighbors.
This supplies a terminating measure for successive nested branch erasures. -/
 theorem GramIntrinsicSampleAttachmentClosedInterval.bridgeExteriorRoot_degree_lt :
    (gramIntrinsicDamagedGraph (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree))).degree
      (I.bridgeGraphWedge p W hmin hk a y hxy hbridge hfree b hb).rightRoot <
      (gramIntrinsicDamagedGraph p).degree (.inl (Quotient.mk p.sample a)) := by
  let E := I.bridgeGraphWedge p W hmin hk a y hxy hbridge hfree b hb
  have hlocal : 0<(gramIntrinsicDamagedGraph
      (gramMinimalPattern (gramSampleBridgeLocalClosedPairing p W hk a y hfree I))).degree E.leftRoot := by
    change 0<(gramIntrinsicDamagedGraph
      (gramMinimalPattern (gramSampleBridgeLocalClosedPairing p W hk a y hfree I))).degree
        (.inl (Quotient.mk _ (⟨0,I.positive⟩ : Fin I.length)))
    exact gramIntrinsicDamagedGraph_sample_degree_pos _ _
  have hd := E.root_degree
  have hr := I.bridgeGraphWedge_root_sample p W hmin hk a y hxy hbridge hfree b hb
  change E.left E.leftRoot=.inl (Quotient.mk p.sample a) at hr
  rw [hr] at hd
  change (gramIntrinsicDamagedGraph (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree))).degree
    E.rightRoot<_
  omega

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_retained_block` -/

section

/-! # A clean retained core block survives every nested sample branch erasure -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramIntrinsicDamagedGraphIsoOfEq_clean_iff {k : ℕ}
    {p q : GramWickPattern k} (h : p=q) (v : GramIntrinsicDamagedVertex p) :
    (∃B : GramIntrinsicCleanBlocks q,gramIntrinsicDamagedGraphIsoOfEq h v=.inr (.inl B)) ↔
      ∃B : GramIntrinsicCleanBlocks p,v=.inr (.inl B) := by
  cases h
  rfl

 theorem gramGluedExteriorIntrinsicVertex_clean_iff {k n : ℕ}
    (hk : 0< k) (a : Fin k) (hn : n≤ k) (hn0 : 0< n) (hq0 : 0< k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hδ : gramDimensionDeficit p=0) (v : GramIntrinsicDamagedVertex (gramMinimalPattern V)) :
    (∃B : GramIntrinsicCleanBlocks (gramClosedIntervalGluedPattern hk a hn p q W V),
      (gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ).right v=.inr (.inl B)) ↔
      ∃B : GramIntrinsicCleanBlocks (gramMinimalPattern V),v=.inr (.inl B) := by
  cases v with
  | inl S =>
    constructor
    · rintro ⟨D,h⟩
      change Sum.inl _=Sum.inr _ at h
      cases h
    · rintro ⟨D,h⟩
      cases h
  | inr b =>
    cases b with
    | inl B =>
      constructor
      · intro _
        exact ⟨B,rfl⟩
      · intro _
        exact ⟨_,rfl⟩
    | inr d =>
      constructor
      · rintro ⟨D,h⟩
        change Sum.inr (Sum.inr _)=Sum.inr (Sum.inl _) at h
        cases h
      · rintro ⟨D,h⟩
        cases h

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0 < k) (a : Fin k)
variable (y : GramIntrinsicDamagedVertex p)
variable (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
variable (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y))
variable (hfree : ∀v,GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y v → ¬GramIntrinsicBridgeCore p v)
variable (b : GramIntrinsicDamagedBlock p) (hb : GramIntrinsicBridgeCore p (.inr b))
variable (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y)

include hmin hxy hbridge b hb in
 theorem GramIntrinsicSampleAttachmentClosedInterval.bridgeGraphWedge_right_clean_iff
    (v : GramIntrinsicDamagedVertex (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree))) :
    (∃B : GramIntrinsicCleanBlocks p,
      (I.bridgeGraphWedge p W hmin hk a y hxy hbridge hfree b hb).right v=.inr (.inl B)) ↔
      ∃B : GramIntrinsicCleanBlocks (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree)),
        v=.inr (.inl B) := by
  unfold GramIntrinsicSampleAttachmentClosedInterval.bridgeGraphWedge
  rw [GraphRootWedge.mapTarget_right,gramIntrinsicDamagedGraphIsoOfEq_clean_iff]
  exact gramGluedExteriorIntrinsicVertex_clean_iff _ _ _ _ _ _ _ _ _ _ _

include hmin hxy hbridge b hb in
 theorem GramIntrinsicSampleAttachmentClosedInterval.bridgeGraphWedge_core_cover
    (v : GramIntrinsicDamagedVertex p) (hv : GramIntrinsicBridgeCore p v) :
    ∃u : GramIntrinsicDamagedVertex (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree)),
      GramIntrinsicBridgeCore (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree)) u ∧
      (I.bridgeGraphWedge p W hmin hk a y hxy hbridge hfree b hb).right u=v := by
  have hδ := gramSampleBridgeClosedInterval_zero_deficit p W hk a y hxy hbridge hfree I
  have hq : 0< k-I.length := by have hh := I.bridge_length_lt p W hk a y hfree b hb;omega
  let e := gramIntrinsicDamagedGraphIsoOfEq (I.bridge_rebuild_pattern_local p W hmin hk a y hfree)
  have hc : GramIntrinsicBridgeCore
      (gramClosedIntervalGluedPattern hk I.start I.bound
        (gramLocalClosedPattern p hk I.start I.bound)
        (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length))
        (gramSampleBridgeLocalClosedPairing p W hk a y hfree I)
        (I.bridgeExteriorPairing p W hk a y hfree)) (e.symm v) := by
    apply (gramIntrinsicDamagedGraphIsoOfEq_core_iff
      (I.bridge_rebuild_pattern_local p W hmin hk a y hfree) (e.symm v)).mp
    change GramIntrinsicBridgeCore p (e (e.symm v))
    rw [e.apply_symm_apply]
    exact hv
  obtain ⟨u,hu,he⟩ := (gramGluedIntrinsicBridgeCore_iff hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length))
    (gramSampleBridgeLocalClosedPairing p W hk a y hfree I)
    (I.bridgeExteriorPairing p W hk a y hfree) hδ (e.symm v)).mp hc
  refine ⟨u,hu,?_⟩
  change e (_)=v
  exact (congrArg e he).trans (e.apply_symm_apply v)

include hmin hxy hbridge b hb in
/-- The concrete next input for recursive erasure retains the same clean
core block next to the same offcore sample root. -/
 theorem GramIntrinsicSampleAttachmentClosedInterval.bridgeExterior_retains_clean_core_neighbor
    (B : GramIntrinsicCleanBlocks p) (hB : GramIntrinsicBridgeCore p (.inr (.inl B)))
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) (.inr (.inl B))) :
    ∃C : GramIntrinsicCleanBlocks (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree)),
      GramIntrinsicBridgeCore (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree)) (.inr (.inl C)) ∧
      (gramIntrinsicDamagedGraph (gramMinimalPattern (I.bridgeExteriorPairing p W hk a y hfree))).Adj
        (I.bridgeGraphWedge p W hmin hk a y hxy hbridge hfree b hb).rightRoot (.inr (.inl C)) := by
  obtain ⟨u,hu,he⟩ := I.bridgeGraphWedge_core_cover p W hmin hk a y hxy hbridge hfree b hb
    (.inr (.inl B)) hB
  obtain ⟨C,hC⟩ := (I.bridgeGraphWedge_right_clean_iff p W hmin hk a y hxy hbridge hfree b hb u).mp ⟨B,he⟩
  subst u
  refine ⟨C,hu,?_⟩
  let E := I.bridgeGraphWedge p W hmin hk a y hxy hbridge hfree b hb
  apply E.right.map_rel_iff.mp
  rw [←E.root_eq,I.bridgeGraphWedge_root_sample p W hmin hk a y hxy hbridge hfree b hb,he]
  exact hSB

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
