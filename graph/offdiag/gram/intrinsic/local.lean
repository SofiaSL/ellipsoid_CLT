import graph.offdiag.gram.intrinsic.far_interval_edges
import graph.offdiag.gram.intrinsic.far
import graph.offdiag.gram.local.closed
import Mathlib.Data.Setoid.Basic
import graph.offdiag.gram.intrinsic.damaged_incidence

/-!
# Local

This module collects the following parts, each in its own section:

- `local_closed_attachment`: Actual closed local words at canonical intrinsic sample attachments
- `local_sample_quotient`: Exact original sample quotient of an intrinsic local branch
- `local_coordinate_quotient`: Both original coordinate classes of every intrinsic local block
-/

/-! ## `local_closed_attachment` -/

section

/-! # Actual closed local words at canonical intrinsic sample attachments

The original whole-edge interval and its raw mate closure are derived from
the literal canonical offcore component. Single clean loop branches are
included; a far sample is not required.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- Existence of an actual nonempty closed cyclic interval whose original
edge image is exactly the whole sample-side far component. -/
theorem exists_gramIntrinsicSampleAttachmentClosedInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y) :
    ∃ n : ℕ,∃ _hn0 : 0 < n,∃ hn : n ≤ k,∃ b : Fin k,
      gramLocalCyclicEdges hk b hn=
        gramIntrinsicFarEdges p (.inl (Quotient.mk p.sample a)) y ∧
      p.sample.r b a ∧ p.sample.r (gramChronologicalEdgeAt hk b n) b := by
  classical
  obtain ⟨α,β,hαβ,hβk,hα,hβ,hrange⟩ :=
    exists_gramIntrinsicSampleAttachmentWholeEdgeInterval p W hk a y hxy hx hy
  let n := β-α
  have hn0 : 0 < n := by dsimp [n];omega
  have hn : n ≤ k := by dsimp [n];omega
  let b := gramChronologicalEdgeAt hk a α
  refine ⟨n,hn0,hn,b,?_,hα,?_⟩
  · apply Finset.ext
    intro e
    obtain ⟨t,ht⟩ := (gramChronologicalIndexEquiv hk a).surjective e
    have ht' : gramChronologicalEdgeAt hk a t.val=e := ht
    rw [mem_gramIntrinsicFarEdges_iff_blockOfEdge p W]
    have hr := hrange t
    rw [ht'] at hr
    rw [hr]
    constructor
    · intro he
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
      have hi' : gramChronologicalEdgeAt hk a (α+i.val)=
          gramChronologicalEdgeAt hk a t.val := by
        change gramChronologicalEdgeAt hk b i.val=e at hi
        dsimp only [b] at hi
        rw [gramChronologicalEdgeAt_add] at hi
        exact hi.trans ht'.symm
      have hit : α+i.val < k := by have := i.isLt;dsimp [n] at this;omega
      have heq : (⟨α+i.val,hit⟩ : Fin k)=t :=
        gramChronologicalEdgeAt_injective hk a hi'
      have hv : α+i.val=t.val := congrArg (fun q : Fin k => q.val) heq
      have hin := i.isLt
      dsimp [n] at hin
      omega
    · intro he
      let i : Fin n := ⟨t.val-α,by dsimp [n];omega⟩
      apply Finset.mem_image.mpr
      refine ⟨i,Finset.mem_univ _,?_⟩
      change gramChronologicalEdgeAt hk b i.val=e
      dsimp only [b]
      rw [gramChronologicalEdgeAt_add]
      have hval : α+i.val=t.val := by dsimp [i];omega
      rw [hval,ht']
  · have he : gramChronologicalEdgeAt hk b n=gramChronologicalEdgeAt hk a β := by
      dsimp only [b]
      rw [gramChronologicalEdgeAt_add]
      have hsum : α+n=β := by dsimp [n];omega
      rw [hsum]
    rw [he]
    exact p.sample.trans hβ (p.sample.symm hα)

/-- Literal interval data chosen from the actual full trace, before any
quotient cardinality or moment computation. -/
structure GramIntrinsicSampleAttachmentClosedInterval {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (y : GramIntrinsicDamagedVertex p) where
  length : ℕ
  positive : 0 < length
  bound : length ≤ k
  start : Fin k
  edges_eq : gramLocalCyclicEdges hk start bound=
    gramIntrinsicFarEdges p (.inl (Quotient.mk p.sample a)) y
  starts_at_root : p.sample.r start a
  closes : p.sample.r (gramChronologicalEdgeAt hk start length) start

noncomputable def gramIntrinsicSampleAttachmentClosedInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y) :
    GramIntrinsicSampleAttachmentClosedInterval p hk a y := by
  let h := exists_gramIntrinsicSampleAttachmentClosedInterval p W hk a y hxy hx hy
  let n := Classical.choose h
  let hn0 := Classical.choose (Classical.choose_spec h)
  let hn := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let b := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec h)))
  have hb := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec h)))
  exact ⟨n,hn0,hn,b,hb.1,hb.2.1,hb.2.2⟩

/-- Closure is derived from the genuine whole far-block union. -/
theorem GramIntrinsicSampleAttachmentClosedInterval.mate_closed {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    GramLocalIntervalMateClosed hk I.start I.bound W.val := by
  intro u hu
  rw [I.edges_eq] at hu ⊢
  exact gramIntrinsicFarEdges_mate_mem p W hk (.inl (Quotient.mk p.sample a)) y
    hxy hx hy u hu

/-- The actual local closed pairing retains the original original-slot
mate; the endpoint and mate-closure interfaces are now discharged. -/
noncomputable def GramIntrinsicSampleAttachmentClosedInterval.pairing {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    GramPatternPairing (gramLocalClosedPattern p hk I.start I.bound) :=
  gramLocalClosedPairing p W hk I.start I.bound I.closes
    (I.mate_closed p W hk a y hxy hx hy)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `local_sample_quotient` -/

section

/-! # Exact original sample quotient of an intrinsic local branch

The whole local original sample image is exactly the far sample classes
and one retained core root. No independent local labels are introduced.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance intrinsicLocalSampleQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

/-- The actual finite quotient of a pulled-back kernel is precisely its
finite original class image. -/
private noncomputable def localQuotientImageEquiv {A B : Type*} [Fintype A]
    (f : A → B) (r : Setoid B) :
    Quotient (Setoid.comap f r) ≃
      (Finset.univ.image (fun a => Quotient.mk r (f a))) := by
  classical
  have he : Set.range (@Quotient.mk'' _ r ∘ f)=
      (Finset.univ.image (fun a => Quotient.mk r (f a)) : Set (Quotient r)) := by
    ext C
    simp only [Set.mem_range,Function.comp_apply,Finset.mem_coe,Finset.mem_image,
      Finset.mem_univ,true_and]
  exact (Setoid.comapQuotientEquiv f r).trans (Set.equivOfEq he)

noncomputable def gramIntrinsicLocalClosedSampleImage {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) : Finset (Quotient p.sample) :=
  Finset.univ.image (fun i : Fin I.length =>
    Quotient.mk p.sample (gramLocalCyclicEdge hk I.start I.bound i))

/-- Whole far-block coverage gives the exact original sample image. -/
theorem gramIntrinsicLocalClosedSampleImage_eq {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    gramIntrinsicLocalClosedSampleImage p hk a y I=
      insert (Quotient.mk p.sample a)
        (gramIntrinsicFarSampleClasses p (.inl (Quotient.mk p.sample a)) y) := by
  classical
  let x : GramIntrinsicDamagedVertex p := .inl (Quotient.mk p.sample a)
  apply Finset.ext
  intro C
  constructor
  · intro hC
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hC
    have he : gramLocalCyclicEdge hk I.start I.bound i∈gramIntrinsicFarEdges p x y := by
      rw [←I.edges_eq]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨b,hb,hib⟩ := (mem_gramIntrinsicFarEdges p x y _).mp he
    have hadj : (gramIntrinsicDamagedGraph p).Adj
        (.inr b) (.inl (Quotient.mk p.sample (gramLocalCyclicEdge hk I.start I.bound i))) :=
      (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ _ hib)
    have hport := gramIntrinsicFar_full_neighbor p hk x y hxy hx hy _ _ hb hadj
    rcases hport with hfar|hroot
    · apply Finset.mem_insert_of_mem
      apply (mem_gramIntrinsicFarSampleClasses p x y C).mpr
      change GramIntrinsicFarComponent p x y
        (.inl (Quotient.mk p.sample (gramLocalCyclicEdge hk I.start I.bound i))) at hfar
      exact hi ▸ hfar
    · apply Finset.mem_insert.mpr
      left
      change Sum.inl (Quotient.mk p.sample (gramLocalCyclicEdge hk I.start I.bound i))=
        Sum.inl (Quotient.mk p.sample a) at hroot
      exact hi.symm.trans (Sum.inl.inj hroot)
  · intro hC
    rcases Finset.mem_insert.mp hC with hroot|hfar
    · subst C
      let i : Fin I.length := ⟨0,I.positive⟩
      apply Finset.mem_image.mpr
      refine ⟨i,Finset.mem_univ _,?_⟩
      change Quotient.mk p.sample (gramChronologicalEdgeAt hk I.start 0)=_
      rw [gramChronologicalEdgeAt_zero]
      exact Quotient.sound I.starts_at_root
    · obtain ⟨i,rfl⟩ := Quotient.exists_rep C
      have hi := (mem_gramIntrinsicFarSampleClasses p x y _).mp hfar
      have hadj : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample i))
          (.inr (gramIntrinsicDamagedBlockOfEdge p i)) :=
        (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ _
          (gramIntrinsicDamagedBlockOfEdge_mem p i))
      have hport := gramIntrinsicFar_full_neighbor p hk x y hxy hx hy _ _ hi hadj
      have hblock : GramIntrinsicFarComponent p x y
          (.inr (gramIntrinsicDamagedBlockOfEdge p i)) := by
        rcases hport with hblock|hroot
        · exact hblock
        · change Sum.inr (gramIntrinsicDamagedBlockOfEdge p i)=Sum.inl (Quotient.mk p.sample a) at hroot
          cases hroot
      have he := (mem_gramIntrinsicFarEdges_iff_blockOfEdge p W x y i).mpr hblock
      rw [←I.edges_eq] at he
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg (Quotient.mk p.sample) hj⟩

/-- The retained root is outside the actual far sample domain. -/
theorem gramIntrinsicSampleRoot_not_farSampleClasses {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y) :
    Quotient.mk p.sample a∉
      gramIntrinsicFarSampleClasses p (.inl (Quotient.mk p.sample a)) y := by
  intro h
  have hfar := (mem_gramIntrinsicFarSampleClasses p _ y _).mp h
  exact gramIntrinsicFar_not_core p hk _ y hxy hx hy _ hfar hx

/-- Exact local sample cardinality, with one copy of the exterior root. -/
theorem gramIntrinsicLocalClosedPattern_sample_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    Nat.card (Quotient (gramLocalClosedPattern p hk I.start I.bound).sample)=
      (gramIntrinsicFarSampleClasses p (.inl (Quotient.mk p.sample a)) y).card+1 := by
  have hc := Nat.card_congr
    (localQuotientImageEquiv (gramLocalCyclicEdge hk I.start I.bound) p.sample)
  change Nat.card (Quotient (gramLocalClosedPattern p hk I.start I.bound).sample)=
    Nat.card (gramIntrinsicLocalClosedSampleImage p hk a y I) at hc
  rw [hc,Nat.card_eq_fintype_card,Fintype.card_coe,
    gramIntrinsicLocalClosedSampleImage_eq p W hk a y hxy hx hy I,
    Finset.card_insert_of_notMem (gramIntrinsicSampleRoot_not_farSampleClasses p hk a y hxy hx hy)]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `local_coordinate_quotient` -/

section

/-! # Both original coordinate classes of every intrinsic local block

The local coordinate quotient is its literal original class image. That
image is the disjoint union of the unordered pairs of actual far clean
blocks, giving precisely two classes per block without choosing an anchor.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance intrinsicLocalCoordinateQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramIntrinsicFarCleanBlocks {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) : Finset (GramIntrinsicCleanBlocks p) :=
  Finset.univ.filter (fun B => GramIntrinsicFarComponent p x y (.inr (.inl B)))

theorem mem_gramIntrinsicFarCleanBlocks {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) (B : GramIntrinsicCleanBlocks p) :
    B∈gramIntrinsicFarCleanBlocks p x y ↔ GramIntrinsicFarComponent p x y (.inr (.inl B)) := by
  simp only [gramIntrinsicFarCleanBlocks,Finset.mem_filter,Finset.mem_univ,true_and]

theorem gramIntrinsicFarBlocks_eq_clean_image {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (x y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj x y)
    (hx : GramIntrinsicBridgeCore p x) (hy : ¬GramIntrinsicBridgeCore p y) :
    gramIntrinsicFarBlocks p x y=(gramIntrinsicFarCleanBlocks p x y).image
      (Sum.inl : GramIntrinsicCleanBlocks p → GramIntrinsicDamagedBlock p) := by
  ext b
  constructor
  · intro hb
    have hf := (mem_gramIntrinsicFarBlocks p x y b).mp hb
    obtain ⟨B,rfl⟩ := gramIntrinsicFar_block_clean p hk x y hxy hx hy b hf
    exact Finset.mem_image.mpr ⟨B,(mem_gramIntrinsicFarCleanBlocks p x y B).mpr hf,rfl⟩
  · rintro hb
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hb
    exact (mem_gramIntrinsicFarBlocks p x y _).mpr
      ((mem_gramIntrinsicFarCleanBlocks p x y B).mp hB)

noncomputable def gramIntrinsicFarCoordinateClasses {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) : Finset (Quotient p.coordinate) :=
  (gramIntrinsicFarCleanBlocks p x y).biUnion (fun B => B.val)

theorem gramIntrinsicFarCoordinateClasses_card {k : ℕ} (p : GramWickPattern k)
    (x y : GramIntrinsicDamagedVertex p) :
    (gramIntrinsicFarCoordinateClasses p x y).card=2*(gramIntrinsicFarCleanBlocks p x y).card := by
  have hd : Set.PairwiseDisjoint (↑(gramIntrinsicFarCleanBlocks p x y))
      (fun B : GramIntrinsicCleanBlocks p => B.val) := by
    intro B _ D _ hne
    exact gramIntrinsicCleanBlocks_classes_disjoint p B D hne
  unfold gramIntrinsicFarCoordinateClasses
  rw [Finset.card_biUnion hd]
  calc
    (∑ B∈gramIntrinsicFarCleanBlocks p x y,B.val.card)=
        (gramIntrinsicFarCleanBlocks p x y).card*2 :=
      Finset.sum_const_nat (fun B _ => B.property.1)
    _=2*(gramIntrinsicFarCleanBlocks p x y).card := Nat.mul_comm _ _

noncomputable def gramIntrinsicLocalClosedCoordinateImage {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) : Finset (Quotient p.coordinate) :=
  Finset.univ.image (fun u : GramCoordinateOccurrence I.length =>
    Quotient.mk p.coordinate (gramLocalCyclicEdge hk I.start I.bound u.1,u.2))

theorem gramIntrinsicLocalClosedCoordinateImage_eq {k : ℕ} (p : GramWickPattern k)
    (_W : GramPatternPairing p) (hk : 0 < k) (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y)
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
    obtain ⟨B,rfl⟩ := gramIntrinsicFar_block_clean p hk x y hxy hx hy b hb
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

private noncomputable def intrinsicLocalCoordinateQuotientImageEquiv {k : ℕ}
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

theorem gramIntrinsicLocalClosedPattern_coordinate_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y)
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y) :
    Nat.card (Quotient (gramLocalClosedPattern p hk I.start I.bound).coordinate)=
      2*(gramIntrinsicFarBlocks p (.inl (Quotient.mk p.sample a)) y).card := by
  rw [Nat.card_congr (intrinsicLocalCoordinateQuotientImageEquiv p hk a y I),
    Nat.card_eq_fintype_card,Fintype.card_coe,
    gramIntrinsicLocalClosedCoordinateImage_eq p W hk a y hxy hx hy I,
    gramIntrinsicFarCoordinateClasses_card,
    gramIntrinsicFarBlocks_eq_clean_image p hk _ y hxy hx hy,
    Finset.card_image_of_injective _ Sum.inl_injective]

end EllipsoidFitting.Graph.CompressedLiftGram

end
