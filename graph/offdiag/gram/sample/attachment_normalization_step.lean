import graph.offdiag.gram.sample.bridge
import graph.offdiag.gram.intrinsic.local
import graph.offdiag.gram.intrinsic.damaged_incidence
import graph.graph.root_wedge_transport
import graph.offdiag.gram.closed.interval
import graph.offdiag.gram.core.source
import graph.offdiag.gram.glued.core_source_ports
import graph.offdiag.gram.intrinsic.attachment_erasure

/-!
# Attachment normalization step

This module collects the following parts, each in its own section:

- `bridge_local_coordinate_quotient`: Both original coordinate classes of every clean bridge-side block
- `bridge_opposite_edges`: The opposite bridge side is the exact complementary original edge set
- `attachment_normalization_step`: Rooted actual normalization at a core-sample attachment
-/

/-! ## `bridge_local_coordinate_quotient` -/

section

/-! # Both original coordinate classes of every clean bridge-side block

The local coordinate quotient is its literal original class image. That
image is the disjoint union of the unordered pairs of actual far clean
blocks, giving precisely two classes per block without choosing an anchor.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance sampleBridgeLocalCoordinateQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramSampleBridgeFarBlocks_eq_clean_image_of_not_core {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p)
    (hfree : ∀v,GramIntrinsicFarComponent p x y v → ¬GramIntrinsicBridgeCore p v) :
    gramIntrinsicFarBlocks p x y=(gramIntrinsicFarCleanBlocks p x y).image
      (Sum.inl : GramIntrinsicCleanBlocks p → GramIntrinsicDamagedBlock p) := by
  ext b
  constructor
  · intro hb
    have hf := (mem_gramIntrinsicFarBlocks p x y b).mp hb
    obtain ⟨B,rfl⟩ := gramSampleBridgeFarBlocks_clean_of_not_core p x y hfree b hf
    exact Finset.mem_image.mpr ⟨B,(mem_gramIntrinsicFarCleanBlocks p x y B).mpr hf,rfl⟩
  · rintro hb
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hb
    exact (mem_gramIntrinsicFarBlocks p x y _).mpr
      ((mem_gramIntrinsicFarCleanBlocks p x y B).mp hB)

theorem gramSampleBridgeLocalClosedCoordinateImage_eq {k : ℕ} (p : GramWickPattern k)
    (_W : GramPatternPairing p) (hk : 0 < k) (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hfree : ∀v,GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y v →
      ¬GramIntrinsicBridgeCore p v)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    gramIntrinsicLocalClosedCoordinateImage p hk a y I=
      gramIntrinsicFarCoordinateClasses p (.inl (Quotient.mk p.sample a)) y := by
  let x : GramIntrinsicDamagedVertex p := .inl (Quotient.mk p.sample a)
  ext C
  constructor
  · intro hC
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hC
    let e := gramLocalCyclicEdge hk I.start I.bound u.1
    have he : e∈gramIntrinsicFarEdges p x y := by
      rw [←I.edges_eq]
      exact Finset.mem_image.mpr ⟨u.1,Finset.mem_univ _,rfl⟩
    obtain ⟨b,hb,heB⟩ := (mem_gramIntrinsicFarEdges p x y e).mp he
    obtain ⟨B,rfl⟩ := gramSampleBridgeFarBlocks_clean_of_not_core p x y hfree b hb
    exact Finset.mem_biUnion.mpr ⟨B,(mem_gramIntrinsicFarCleanBlocks p x y B).mpr hb,
      gramIntrinsicCleanBlock_edge_port_mem p B e heB u.2⟩
  · intro hC
    obtain ⟨B,hB,hCB⟩ := Finset.mem_biUnion.mp hC
    have hb := (mem_gramIntrinsicFarCleanBlocks p x y B).mp hB
    obtain ⟨e,he⟩ := gramCoordinateSupport_nonempty p C
    have heB : e∈gramIntrinsicCleanBlockEdges p B := by
      rw [gramIntrinsicCleanBlockEdges_eq_support p B C hCB]
      exact he
    have heF : e∈gramIntrinsicFarEdges p x y :=
      (mem_gramIntrinsicFarEdges p x y e).mpr ⟨.inl B,hb,heB⟩
    rw [←I.edges_eq] at heF
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp heF
    obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p C e).mp he
    exact Finset.mem_image.mpr ⟨(i,u),Finset.mem_univ _,by
      change Quotient.mk p.coordinate (gramLocalCyclicEdge hk I.start I.bound i,u)=C
      rw [hi]
      exact hu⟩

private noncomputable def sampleBridgeLocalCoordinateQuotientImageEquiv {k : ℕ}
    (p : GramWickPattern k) (hk : 0 < k) (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    Quotient (gramLocalClosedPattern p hk I.start I.bound).coordinate ≃
      gramIntrinsicLocalClosedCoordinateImage p hk a y I := by
  let f := fun v : GramCoordinateOccurrence I.length =>
    (gramLocalCyclicEdge hk I.start I.bound v.1,v.2)
  have he : Set.range (@Quotient.mk'' _ p.coordinate ∘ f)=
      (gramIntrinsicLocalClosedCoordinateImage p hk a y I : Set (Quotient p.coordinate)) := by
    ext C
    simp only [Set.mem_range,Function.comp_apply,Finset.mem_coe,
      gramIntrinsicLocalClosedCoordinateImage,Finset.mem_image,Finset.mem_univ,true_and,f]
  exact (Setoid.comapQuotientEquiv f p.coordinate).trans (Set.equivOfEq he)

theorem gramSampleBridgeLocalClosedPattern_coordinate_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hfree : ∀v,GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y v →
      ¬GramIntrinsicBridgeCore p v)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    Nat.card (Quotient (gramLocalClosedPattern p hk I.start I.bound).coordinate)=
      2*(gramIntrinsicFarBlocks p (.inl (Quotient.mk p.sample a)) y).card := by
  rw [Nat.card_congr (sampleBridgeLocalCoordinateQuotientImageEquiv p hk a y I),
    Nat.card_eq_fintype_card,Fintype.card_coe,
    gramSampleBridgeLocalClosedCoordinateImage_eq p W hk a y hfree I,
    gramIntrinsicFarCoordinateClasses_card,
    gramSampleBridgeFarBlocks_eq_clean_image_of_not_core p _ y hfree,
    Finset.card_image_of_injective _ Sum.inl_injective]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_opposite_edges` -/

section

/-! # The opposite bridge side is the exact complementary original edge set -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramIntrinsicFar_swap_iff_not {k : ℕ} (p : GramWickPattern k) (hk : 0< k)
    (x y : GramIntrinsicDamagedVertex p)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(x,y)) (v : GramIntrinsicDamagedVertex p) :
    GramIntrinsicFarComponent p x y v ↔ ¬GramIntrinsicFarComponent p y x v := by
  have hs : s(y,x)=s(x,y) := Sym2.eq_swap
  simp only [GramIntrinsicFarComponent,hs]
  exact graphDeleteEdge_component_iff_not_other _ (gramIntrinsicDamagedGraph_connected p hk) x y hbridge v

 theorem gramIntrinsicFarEdges_swap_complement {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (x y : GramIntrinsicDamagedVertex p)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(x,y)) :
    gramIntrinsicFarEdges p x y=Finset.univ\gramIntrinsicFarEdges p y x := by
  ext e
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,
    mem_gramIntrinsicFarEdges_iff_blockOfEdge p W]
  exact gramIntrinsicFar_swap_iff_not p hk x y hbridge _

 theorem GramIntrinsicSampleAttachmentClosedInterval.complement_edges {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (y : GramIntrinsicDamagedVertex p)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),y))
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length)=
      gramIntrinsicFarEdges p y (.inl (Quotient.mk p.sample a)) := by
  rw [gramLocalCyclicComplementEdges hk I.start I.bound,I.edges_eq]
  symm
  have hs : s(y,Sum.inl (Quotient.mk p.sample a))=s(Sum.inl (Quotient.mk p.sample a),y) := Sym2.eq_swap
  exact gramIntrinsicFarEdges_swap_complement p W hk y _ (by simpa only [hs] using hbridge)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `attachment_normalization_step` -/

section

/-! # Rooted actual normalization at a core-sample attachment

This is the other genuine bipartite boundary case. Single clean loop
branches are included by the actual closed-interval theorem. The source
root is retained through the original exterior edge map, and every
original colored mate is reconstructed from the removed word and child.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
variable (y : GramIntrinsicDamagedVertex p)
variable (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
variable (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (hy : ¬GramIntrinsicBridgeCore p y)
variable (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y)
include hmin

local notation "V" => I.exteriorPairing p W hk a y hxy hx hy
local notation "ι" => gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk I.start I.length)
  (Nat.sub_le k I.length)

theorem GramIntrinsicSampleAttachmentClosedInterval.coreSourcePorts_eq_image :
    gramIntrinsicCoreSourcePorts p=
      (gramIntrinsicCoreSourcePorts (gramMinimalPattern V)).image ι := by
  have hδ := gramIntrinsicSampleAttachmentClosedInterval_zero_deficit p W hk a y hxy hx hy I
  have hq : 0< k-I.length := by have hh := I.length_lt p W hmin hk a y hxy hx hy;omega
  have h := gramGluedCoreSourcePorts_eq_image hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (I.pairing p W hk a y hxy hx hy) V hδ
  rw [I.rebuild_pattern p W hmin hk a y hxy hx hy] at h
  exact h

private theorem source_root_exists (i : Fin k) (hi : i∈gramIntrinsicCoreSourcePorts p) :
    ∃ j : Fin (k-I.length),j∈gramIntrinsicCoreSourcePorts (gramMinimalPattern V) ∧ ι j=i := by
  have him := hi
  rw [I.coreSourcePorts_eq_image p W hmin hk a y hxy hx hy] at him
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp him
  exact ⟨j,hj,he⟩

noncomputable def GramIntrinsicSampleAttachmentClosedInterval.exteriorSourceRoot
    (i : Fin k) (hi : i∈gramIntrinsicCoreSourcePorts p) : Fin (k-I.length) :=
  Classical.choose (source_root_exists p W hmin hk a y hxy hx hy I i hi)

theorem GramIntrinsicSampleAttachmentClosedInterval.exteriorSourceRoot_spec
    (i : Fin k) (hi : i∈gramIntrinsicCoreSourcePorts p) :
    I.exteriorSourceRoot p W hmin hk a y hxy hx hy i hi∈
      gramIntrinsicCoreSourcePorts (gramMinimalPattern V) ∧
      ι (I.exteriorSourceRoot p W hmin hk a y hxy hx hy i hi)=i :=
  Classical.choose_spec (source_root_exists p W hmin hk a y hxy hx hy I i hi)

noncomputable def GramIntrinsicSampleAttachmentClosedInterval.rootedExterior
    (i : Fin k) (hi : i∈gramIntrinsicCoreSourcePorts p) :
    GramCoreSourceRootedConfiguration (k-I.length) :=
  ⟨⟨gramMinimalPattern V,gramMinimalPairing V,rfl⟩,
    ⟨I.exteriorSourceRoot p W hmin hk a y hxy hx hy i hi,
      (I.exteriorSourceRoot_spec p W hmin hk a y hxy hx hy i hi).1⟩⟩

noncomputable def GramIntrinsicSampleAttachmentClosedInterval.prependNormalizationCode
    (child : GramCoreSourceNormalizationCode (k-I.length)) : GramCoreSourceNormalizationCode k :=
  .leading hk I.start I.bound I.positive
    (by have hh := I.length_lt p W hmin hk a y hxy hx hy;omega)
      (I.pairing p W hk a y hxy hx hy).val child

theorem GramIntrinsicSampleAttachmentClosedInterval.prependNormalizationCode_decode
    (i : Fin k) (hi : i∈gramIntrinsicCoreSourcePorts p)
    (child : GramCoreSourceNormalizationCode (k-I.length))
    (hchild : child.decode=gramCoreSourceRootedRaw
      (I.rootedExterior p W hmin hk a y hxy hx hy i hi)) :
    (I.prependNormalizationCode p W hmin hk a y hxy hx hy child).decode=(W.val,i) := by
  have hraw : child.decodeRaw=(V).val := congrArg Prod.fst hchild
  have hroot : child.decodeRoot=I.exteriorSourceRoot p W hmin hk a y hxy hx hy i hi :=
    congrArg Prod.snd hchild
  apply Prod.ext
  · change gramClosedIntervalGlue hk I.start I.bound
      (I.pairing p W hk a y hxy hx hy).val child.decodeRaw=W.val
    rw [hraw]
    exact I.rebuild_raw p W hk a y hxy hx hy
  · change ι child.decodeRoot=i
    rw [hroot]
    exact (I.exteriorSourceRoot_spec p W hmin hk a y hxy hx hy i hi).2

/-- The exterior stays attachment-free when the actual original core is.
This is transported by the proved graft equivalence, not assumed. -/
theorem GramIntrinsicSampleAttachmentClosedInterval.exterior_attachments_empty
    (hA : gramIntrinsicCoreAttachments p=∅) :
    gramIntrinsicCoreAttachments (gramMinimalPattern V)=∅ := by
  have hδ := gramIntrinsicSampleAttachmentClosedInterval_zero_deficit p W hk a y hxy hx hy I
  have hq : 0< k-I.length := by have hh := I.length_lt p W hmin hk a y hxy hx hy;omega
  let E := gramGluedIntrinsicCoreAttachmentEquiv hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (I.pairing p W hk a y hxy hx hy) V hδ
  have E' : gramIntrinsicCoreAttachments (gramMinimalPattern V) ≃ gramIntrinsicCoreAttachments p :=
    (congrArg (fun r : GramWickPattern k =>
      gramIntrinsicCoreAttachments (gramMinimalPattern V) ≃ gramIntrinsicCoreAttachments r)
      (I.rebuild_pattern p W hmin hk a y hxy hx hy)).mp E
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have h := (E' ⟨v,hv⟩).property
  simp [hA] at h

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
