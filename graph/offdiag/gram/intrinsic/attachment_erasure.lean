import graph.offdiag.gram.intrinsic.local
import graph.offdiag.gram.intrinsic.far
import graph.offdiag.gram.local.closed
import graph.offdiag.gram.glued.intrinsic_tagged_ports
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.glued.support_degrees

/-!
# Attachment erasure

This module collects the following parts, each in its own section:

- `local_leading`: Genuine leading local words of the canonical intrinsic branches
- `attachment_erasure`: Erasing an actual canonical sample attachment preserves the core
-/

/-! ## `local_leading` -/

section

/-! # Genuine leading local words of the canonical intrinsic branches

The exact original class images and the whole-component tree Euler identity
prove zero local deficit, then generation of both local kernels by the
restricted original mate. The one-edge clean loop branch is included.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem GramIntrinsicSampleAttachmentClosedInterval.length_eq_farEdges_card {k : ℕ}
    (p : GramWickPattern k) (hk : 0 < k) (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    I.length=(gramIntrinsicFarEdges p (.inl (Quotient.mk p.sample a)) y).card := by
  rw [←I.edges_eq,gramLocalCyclicEdges_card]

/-- Local zero deficit follows from genuine whole-component coverage and
its actual tree Euler identity. No local deficit bound is supplied. -/
theorem gramIntrinsicSampleAttachmentClosedInterval_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    gramDimensionDeficit (gramLocalClosedPattern p hk I.start I.bound)=0 := by
  have hs := gramIntrinsicLocalClosedPattern_sample_card p W hk a y hxy hx hy I
  have hc := gramIntrinsicLocalClosedPattern_coordinate_card p W hk a y hxy hx hy I
  have hE := gramIntrinsicSampleRootFar_euler p W hk (Quotient.mk p.sample a) y hxy hx hy
  rw [←I.length_eq_farEdges_card p hk a y] at hE
  have hEi : (I.length : ℤ)=
      ((gramIntrinsicFarSampleClasses p (.inl (Quotient.mk p.sample a)) y).card : ℤ)+
      ((gramIntrinsicFarBlocks p (.inl (Quotient.mk p.sample a)) y).card : ℤ) := by
    exact_mod_cast hE
  unfold gramDimensionDeficit
  rw [hs,hc]
  push_cast
  omega

/-- The same actual restricted mate generates BOTH full local kernels. -/
theorem gramIntrinsicSampleAttachmentClosedInterval_minimal {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    gramMinimalPattern (I.pairing p W hk a y hxy hx hy)=
      gramLocalClosedPattern p hk I.start I.bound :=
  gramMinimalPattern_eq_of_zero_deficit _ (I.pairing p W hk a y hxy hx hy)
    I.positive (gramIntrinsicSampleAttachmentClosedInterval_zero_deficit p W hk a y hxy hx hy I)

/-- An actual sample-containing far component supplies a genuine generated
leading closed configuration on the literal original interval. -/
noncomputable def gramIntrinsicSampleAttachmentMinimalConfiguration {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y) :
    let I := gramIntrinsicSampleAttachmentClosedInterval p W hk a y hxy hx hy
    GramMinimalConfiguration I.length := by
  let I := gramIntrinsicSampleAttachmentClosedInterval p W hk a y hxy hx hy
  exact ⟨gramLocalClosedPattern p hk I.start I.bound,
    I.pairing p W hk a y hxy hx hy,
    gramIntrinsicSampleAttachmentClosedInterval_minimal p W hk a y hxy hx hy I⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `attachment_erasure` -/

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

noncomputable local instance intrinsicErasureQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance intrinsicErasureCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0 < k) (a : Fin k)
variable (y : GramIntrinsicDamagedVertex p)
variable (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
variable (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (hy : ¬GramIntrinsicBridgeCore p y)
variable (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y)

include W hmin hxy hx hy in
/-- There is an original exterior edge: the actual core root has a core
incidence, while every removed block lies strictly outside that core. -/
theorem GramIntrinsicSampleAttachmentClosedInterval.length_lt : I.length< k := by
  let x : GramIntrinsicCoreVertex p := ⟨.inl (Quotient.mk p.sample a),hx⟩
  have hcoord : gramCoordinateSetoid W.val=p.coordinate := congrArg GramWickPattern.coordinate hmin
  have hd := gramIntrinsicCoreGraph_degree_pos p W hcoord hk x
  have hn : ((gramIntrinsicCoreGraph p).neighborFinset x).Nonempty := by
    apply Finset.card_pos.mp
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hd
  obtain ⟨v,hv⟩ := hn
  have hadj : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) v.val := by
    have hcv : (gramIntrinsicCoreGraph p).Adj x v := by
      simpa only [SimpleGraph.mem_neighborFinset] using hv
    change (gramIntrinsicDamagedGraph p).Adj x.val v.val at hcv
    exact hcv
  obtain ⟨b,hb⟩ : ∃ b : GramIntrinsicDamagedBlock p,v.val=Sum.inr b := by
    cases hval : v.val with
    | inl S => rw [hval] at hadj;contradiction
    | inr b => exact ⟨b,rfl⟩
  have hs : Quotient.mk p.sample a∈gramIntrinsicDamagedBlockSamples p b := by
    rw [hb] at hadj
    exact hadj
  obtain ⟨e,he,_⟩ := gramActiveSample_exists_endpoint p (gramIntrinsicDamagedBlockEdges p b)
    (Quotient.mk p.sample a) hs
  have heN : e∉gramIntrinsicFarEdges p (.inl (Quotient.mk p.sample a)) y := by
    intro heF
    have hf := (mem_gramIntrinsicFarEdges_iff_blockOfEdge p W _ y e).mp heF
    have hB := gramIntrinsicDamagedBlock_mem_unique p W e _ b
      (gramIntrinsicDamagedBlockOfEdge_mem p e) he
    rw [hB] at hf
    have hc : GramIntrinsicBridgeCore p (.inr b) := hb ▸ v.property
    exact gramIntrinsicFar_not_core p hk _ y hxy hx hy _ hf hc
  have hlt : (gramIntrinsicFarEdges p (.inl (Quotient.mk p.sample a)) y).card< k := by
    have hss : gramIntrinsicFarEdges p (.inl (Quotient.mk p.sample a)) y ⊂ Finset.univ :=
      (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr ⟨e,Finset.mem_univ _,heN⟩
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_lt_card hss
  rw [I.length_eq_farEdges_card p hk a y]
  exact hlt

noncomputable def GramIntrinsicSampleAttachmentClosedInterval.exteriorPairing :
    GramPatternPairing (gramLocalClosedPattern p hk
      (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length)) :=
  gramLocalExteriorPairing p W hk I.start I.bound I.closes
    (I.mate_closed p W hk a y hxy hx hy)

/-- The exact original colored mate is recovered, not merely its graph. -/
theorem GramIntrinsicSampleAttachmentClosedInterval.rebuild_raw :
    gramClosedIntervalGlue hk I.start I.bound
      (I.pairing p W hk a y hxy hx hy).val
      (I.exteriorPairing p W hk a y hxy hx hy).val=W.val :=
  gramClosedIntervalGlue_restrictions_eq hk I.start I.bound W.val
    (I.mate_closed p W hk a y hxy hx hy)

include hmin in
/-- Generation of the original kernels identifies the entire rebuilt pattern. -/
theorem GramIntrinsicSampleAttachmentClosedInterval.rebuild_pattern :
    gramClosedIntervalGluedPattern hk I.start I.bound
      (gramLocalClosedPattern p hk I.start I.bound)
      (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
        (Nat.sub_le k I.length))
      (I.pairing p W hk a y hxy hx hy)
      (I.exteriorPairing p W hk a y hxy hx hy)=p := by
  apply GramWickPattern.ext
  · change gramSampleSetoid (gramClosedIntervalGlue hk I.start I.bound _ _)=p.sample
    rw [I.rebuild_raw p W hk a y hxy hx hy]
    exact congrArg GramWickPattern.sample hmin
  · change gramCoordinateSetoid (gramClosedIntervalGlue hk I.start I.bound _ _)=p.coordinate
    rw [I.rebuild_raw p W hk a y hxy hx hy]
    exact congrArg GramWickPattern.coordinate hmin

noncomputable def GramIntrinsicSampleAttachmentClosedInterval.exteriorCoreGraphIso :
    gramIntrinsicCoreGraph (gramMinimalPattern (I.exteriorPairing p W hk a y hxy hx hy)) ≃g
      gramIntrinsicCoreGraph p := by
  have hG := I.rebuild_pattern p W hmin hk a y hxy hx hy
  have hδ := gramIntrinsicSampleAttachmentClosedInterval_zero_deficit p W hk a y hxy hx hy I
  have hq : 0< k-I.length := by have hh := I.length_lt p W hmin hk a y hxy hx hy;omega
  have e := gramGluedIntrinsicCoreGraphIso hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (I.pairing p W hk a y hxy hx hy) (I.exteriorPairing p W hk a y hxy hx hy) hδ
  exact (congrArg (fun G : GramWickPattern k =>
    gramIntrinsicCoreGraph (gramMinimalPattern (I.exteriorPairing p W hk a y hxy hx hy)) ≃g
      gramIntrinsicCoreGraph G) hG).mp e

include hmin in
/-- The literal exterior retains exactly the original dimension deficit. -/
theorem GramIntrinsicSampleAttachmentClosedInterval.deficit_eq_exterior :
    gramDimensionDeficit p=
      gramDimensionDeficit (gramMinimalPattern (I.exteriorPairing p W hk a y hxy hx hy)) := by
  have hδ := gramIntrinsicSampleAttachmentClosedInterval_zero_deficit p W hk a y hxy hx hy I
  have hq : 0< k-I.length := by have hh := I.length_lt p W hmin hk a y hxy hx hy;omega
  have h := gramClosedIntervalGluedPattern_deficit_of_zero_deficit hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (I.pairing p W hk a y hxy hx hy) (I.exteriorPairing p W hk a y hxy hx hy) hδ
  rw [I.rebuild_pattern p W hmin hk a y hxy hx hy] at h
  exact h

include hmin in
/-- Exact factorization of the original generated numerical weight after
one actual canonical erasure. The exterior owns the shared root label. -/
theorem GramIntrinsicSampleAttachmentClosedInterval.generated_weight_factorization (d m : ℕ) :
    gramGeneratedColorWeight W.val d m=
      gramRootedGeneratedColorWeight (I.pairing p W hk a y hxy hx hy).val I.positive d m*
        gramGeneratedColorWeight (I.exteriorPairing p W hk a y hxy hx hy).val d m := by
  have hδ := gramIntrinsicSampleAttachmentClosedInterval_zero_deficit p W hk a y hxy hx hy I
  have hq : 0< k-I.length := by have hh := I.length_lt p W hmin hk a y hxy hx hy;omega
  have h := gramClosedIntervalGeneratedColorWeight_of_zero_deficit (d := d) (m := m)
    hk I.start I.bound I.positive hq (gramLocalClosedPattern p hk I.start I.bound)
    (I.pairing p W hk a y hxy hx hy) hδ (I.exteriorPairing p W hk a y hxy hx hy).val
  rw [I.rebuild_raw p W hk a y hxy hx hy] at h
  exact h

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
