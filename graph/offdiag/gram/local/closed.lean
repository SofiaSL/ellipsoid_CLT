import graph.offdiag.gram.local.closed_interval
import graph.offdiag.gram.attachment.interval
import graph.offdiag.gram.offcore.block
import Mathlib.Data.Setoid.Basic
import graph.offdiag.gram.clean.coordinate_classes
import graph.offdiag.gram.zero.deficit_minimal

/-!
# Closed

This module collects the following parts, each in its own section:

- `closed_attachment`: Actual closed local words at a sample-side attachment
- `closed_sample_quotient`: Actual local sample classes at a sample-side attachment
- `closed_coordinate_quotient`: The two actual clean colors of each local far block
- `closed_sample_attachment`: Genuine leading closed local object at a sample attachment
-/

/-! ## `closed_attachment` -/

section

/-! # Actual closed local words at a sample-side attachment

The literal whole-edge interval is derived from the full original trace.
Its edge image is exactly the genuine far-block union; actual whole-block
mate invariance therefore discharges the local restriction's closure
interface. The resulting pairing is the original mate on its original
four factor colors. No local deficit or generated-minimum assumption is
used in constructing this actual closed object.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

attribute [simp] gramChronologicalEdgeAt_add

/-- Existence of an actual nonempty closed cyclic interval whose original
edge image is exactly the whole sample-side far component. -/
theorem exists_gramSampleAttachmentClosedInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,
      GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y (.inl S)) :
    ∃ n : ℕ,∃ _hn0 : 0 < n,∃ hn : n ≤ k,∃ b : Fin k,
      gramLocalCyclicEdges hk b hn=
        gramGeneralFarEdges p hk (.inl (Quotient.mk p.sample a)) y ∧
      p.sample.r b a ∧ p.sample.r (gramChronologicalEdgeAt hk b n) b := by
  classical
  obtain ⟨α,β,hαβ,hβk,hα,hβ,hrange⟩ :=
    exists_gramSampleAttachmentWholeEdgeInterval p W hk a y hxy hx hy hS
  let n := β-α
  have hn0 : 0 < n := by dsimp [n];omega
  have hn : n ≤ k := by dsimp [n];omega
  let b := gramChronologicalEdgeAt hk a α
  refine ⟨n,hn0,hn,b,?_,hα,?_⟩
  · apply Finset.ext
    intro e
    obtain ⟨t,ht⟩ := (gramChronologicalIndexEquiv hk a).surjective e
    have ht' : gramChronologicalEdgeAt hk a t.val=e := ht
    rw [mem_gramGeneralFarEdges_iff_blockOfEdge p W]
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
structure GramSampleAttachmentClosedInterval {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (y : GramDamagedVertex p) where
  length : ℕ
  positive : 0 < length
  bound : length ≤ k
  start : Fin k
  edges_eq : gramLocalCyclicEdges hk start bound=
    gramGeneralFarEdges p hk (.inl (Quotient.mk p.sample a)) y
  starts_at_root : p.sample.r start a
  closes : p.sample.r (gramChronologicalEdgeAt hk start length) start

noncomputable def gramSampleAttachmentClosedInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,
      GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y (.inl S)) :
    GramSampleAttachmentClosedInterval p hk a y := by
  let h := exists_gramSampleAttachmentClosedInterval p W hk a y hxy hx hy hS
  let n := Classical.choose h
  let hn0 := Classical.choose (Classical.choose_spec h)
  let hn := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let b := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec h)))
  have hb := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec h)))
  exact ⟨n,hn0,hn,b,hb.1,hb.2.1,hb.2.2⟩

/-- Closure is derived from the genuine whole far-block union. -/
theorem GramSampleAttachmentClosedInterval.mate_closed {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,
      GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y (.inl S))
    (I : GramSampleAttachmentClosedInterval p hk a y) :
    GramLocalIntervalMateClosed hk I.start I.bound W.val := by
  intro u hu
  rw [I.edges_eq] at hu ⊢
  exact gramGeneralFarEdges_mate_mem p W hk (.inl (Quotient.mk p.sample a)) y
    hxy hx hy hS u hu

/-- The actual local closed pairing retains the original original-slot
mate; the endpoint and mate-closure interfaces are now discharged. -/
noncomputable def GramSampleAttachmentClosedInterval.pairing {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,
      GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y (.inl S))
    (I : GramSampleAttachmentClosedInterval p hk a y) :
    GramPatternPairing (gramLocalClosedPattern p hk I.start I.bound) :=
  gramLocalClosedPairing p W hk I.start I.bound I.closes
    (I.mate_closed p W hk a y hxy hx hy hS)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `closed_sample_quotient` -/

section

/-! # Actual local sample classes at a sample-side attachment

The local sample quotient is the original far sample classes together with
exactly the retained core root. The root class is counted once. This is an
exact image identification in the original quotient, with no independent
local sample labels or supplied Euler/deficit identity.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance localSampleQuotientFintype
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

noncomputable def gramLocalClosedSampleImage {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (y : GramDamagedVertex p)
    (I : GramSampleAttachmentClosedInterval p hk a y) : Finset (Quotient p.sample) :=
  Finset.univ.image (fun i : Fin I.length =>
    Quotient.mk p.sample (gramLocalCyclicEdge hk I.start I.bound i))

/-- Whole far-block coverage gives the exact original sample image. -/
theorem gramLocalClosedSampleImage_eq {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y)
    (I : GramSampleAttachmentClosedInterval p hk a y) :
    gramLocalClosedSampleImage p hk a y I=
      insert (Quotient.mk p.sample a)
        (gramGeneralFarSampleClasses p hk (.inl (Quotient.mk p.sample a)) y) := by
  classical
  let x : GramDamagedVertex p := .inl (Quotient.mk p.sample a)
  apply Finset.ext
  intro C
  constructor
  · intro hC
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hC
    have he : gramLocalCyclicEdge hk I.start I.bound i∈gramGeneralFarEdges p hk x y := by
      rw [←I.edges_eq]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨b,hb,hib⟩ := (mem_gramGeneralFarEdges p hk x y _).mp he
    have hport := gramGeneralFar_block_endpoint_coverage p hk x y hxy hx hy b hb
      (gramLocalCyclicEdge hk I.start I.bound i) hib 0
    rcases hport with hfar|hroot
    · apply Finset.mem_insert_of_mem
      apply (mem_gramGeneralFarSampleClasses p hk x y C).mpr
      change GramGeneralFarComponent p hk x y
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
      have hi := (mem_gramGeneralFarSampleClasses p hk x y _).mp hfar
      have hport := gramGeneralFar_original_block p hk x y hxy hx hy i 0 hi
      have hblock : GramGeneralFarComponent p hk x y
          (.inr (gramDamagedBlockOfEdge p i)) := by
        rcases hport with hblock|hroot
        · exact hblock
        · change Sum.inr (gramDamagedBlockOfEdge p i)=Sum.inl (Quotient.mk p.sample a) at hroot
          cases hroot
      have he := (mem_gramGeneralFarEdges_iff_blockOfEdge p W hk x y i).mpr hblock
      rw [←I.edges_eq] at he
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg (Quotient.mk p.sample) hj⟩

/-- The retained root is outside the actual far sample domain. -/
theorem gramSampleRoot_not_farSampleClasses {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y) :
    Quotient.mk p.sample a∉
      gramGeneralFarSampleClasses p hk (.inl (Quotient.mk p.sample a)) y := by
  intro h
  have hfar := (mem_gramGeneralFarSampleClasses p hk _ y _).mp h
  exact gramGeneralFar_not_core p hk _ y hxy hx hy _ hfar hx

/-- Exact local sample cardinality, with one copy of the exterior root. -/
theorem gramLocalClosedPattern_sample_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y)
    (I : GramSampleAttachmentClosedInterval p hk a y) :
    Nat.card (Quotient (gramLocalClosedPattern p hk I.start I.bound).sample)=
      (gramGeneralFarSampleClasses p hk (.inl (Quotient.mk p.sample a)) y).card+1 := by
  have hc := Nat.card_congr
    (localQuotientImageEquiv (gramLocalCyclicEdge hk I.start I.bound) p.sample)
  change Nat.card (Quotient (gramLocalClosedPattern p hk I.start I.bound).sample)=
    Nat.card (gramLocalClosedSampleImage p hk a y I) at hc
  rw [hc,Nat.card_eq_fintype_card,Fintype.card_coe,
    gramLocalClosedSampleImage_eq p W hk a y hxy hx hy I,
    Finset.card_insert_of_notMem (gramSampleRoot_not_farSampleClasses p hk a y hxy hx hy)]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `closed_coordinate_quotient` -/

section

/-! # The two actual clean colors of each local far block

The local coordinate quotient is exactly the original two coordinate
classes of each whole clean far block. The global clean-port class map is
injective, so no extra color identification or label choice is introduced.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance localCoordinateQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramGeneralFarCleanAnchors {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (x y : GramDamagedVertex p) : Finset (gramCleanAnchorEdges p) :=
  Finset.univ.filter (fun b => GramGeneralFarComponent p hk x y (.inr (Sum.inl b)))

theorem mem_gramGeneralFarCleanAnchors {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (x y : GramDamagedVertex p) (b : gramCleanAnchorEdges p) :
    b∈gramGeneralFarCleanAnchors p hk x y ↔
      GramGeneralFarComponent p hk x y (.inr (Sum.inl b)) := by
  simp only [gramGeneralFarCleanAnchors,Finset.mem_filter,Finset.mem_univ,true_and]

theorem gramGeneralFarBlocks_eq_clean_image {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (x y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,GramGeneralFarComponent p hk x y (.inl S)) :
    gramGeneralFarBlocks p hk x y=
      (gramGeneralFarCleanAnchors p hk x y).image (Sum.inl : gramCleanAnchorEdges p → GramDamagedBlock p) := by
  apply Finset.ext
  intro b
  constructor
  · intro hb
    have hfar := (mem_gramGeneralFarBlocks p hk x y b).mp hb
    obtain ⟨a,ha⟩ := gramGeneralFar_block_clean p W hk x y hxy hx hy hS b hfar
    exact Finset.mem_image.mpr ⟨a,
      (mem_gramGeneralFarCleanAnchors p hk x y a).mpr (ha ▸ hfar),ha.symm⟩
  · intro hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact (mem_gramGeneralFarBlocks p hk x y _).mpr
      ((mem_gramGeneralFarCleanAnchors p hk x y a).mp ha)

noncomputable def gramLocalClosedCoordinateImage {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (y : GramDamagedVertex p)
    (I : GramSampleAttachmentClosedInterval p hk a y) : Finset (Quotient p.coordinate) :=
  Finset.univ.image (fun x : GramCoordinateOccurrence I.length =>
    Quotient.mk p.coordinate (gramLocalCyclicEdge hk I.start I.bound x.1,x.2))

def gramFarCleanCoordinateClass {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (x y : GramDamagedVertex p)
    (v : (gramGeneralFarCleanAnchors p hk x y)×Fin 2) : Quotient p.coordinate :=
  gramCleanCoordinateClass p (v.1.val,v.2)

theorem gramFarCleanCoordinateClass_injective {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (x y : GramDamagedVertex p) :
    Function.Injective (gramFarCleanCoordinateClass p hk x y) := by
  intro v w h
  have h' := gramCleanCoordinateClass_injective p h
  exact Prod.ext
    (Subtype.ext (congrArg (fun z : GramCleanCoordinatePort p => z.1) h'))
    (congrArg (fun z : GramCleanCoordinatePort p => z.2) h')

/-- The local coordinate image consists of both literal clean colors of
exactly the far blocks, in the same original coordinate quotient. -/
theorem gramLocalClosedCoordinateImage_eq {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,
      GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y (.inl S))
    (I : GramSampleAttachmentClosedInterval p hk a y) :
    gramLocalClosedCoordinateImage p hk a y I=
      Finset.univ.image (gramFarCleanCoordinateClass p hk (.inl (Quotient.mk p.sample a)) y) := by
  classical
  let x : GramDamagedVertex p := .inl (Quotient.mk p.sample a)
  apply Finset.ext
  intro C
  constructor
  · intro hC
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hC
    let e := gramLocalCyclicEdge hk I.start I.bound v.1
    have he : e∈gramGeneralFarEdges p hk x y := by
      rw [←I.edges_eq]
      exact Finset.mem_image.mpr ⟨v.1,Finset.mem_univ _,rfl⟩
    obtain ⟨b,hb,heb⟩ := (mem_gramGeneralFarEdges p hk x y e).mp he
    obtain ⟨b',hbb'⟩ := gramGeneralFar_block_clean p W hk x y hxy hx hy hS b hb
    have hem : e∈gramCleanSupport p b'.val := by
      simpa only [hbb',gramDamagedBlockEdges] using heb
    have hpair := gramCleanSupport_twin_capacity p W b'.val b'.property e hem
    have hcm : C∈({Quotient.mk p.coordinate (b'.val,0),
        Quotient.mk p.coordinate (b'.val,1)} : Finset (Quotient p.coordinate)) := by
      rw [←hpair,←hv]
      rcases v with ⟨i,u⟩
      fin_cases u <;> simp [e]
    have hba : b'∈gramGeneralFarCleanAnchors p hk x y :=
      (mem_gramGeneralFarCleanAnchors p hk x y b').mpr (hbb' ▸ hb)
    rcases Finset.mem_insert.mp hcm with hzero|hone
    · exact Finset.mem_image.mpr ⟨(⟨b',hba⟩,0),Finset.mem_univ _,hzero.symm⟩
    · exact Finset.mem_image.mpr
        ⟨(⟨b',hba⟩,1),Finset.mem_univ _,(Finset.mem_singleton.mp hone).symm⟩
  · intro hC
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hC
    have hb := (mem_gramGeneralFarCleanAnchors p hk x y v.1.val).mp v.1.property
    have hanchor : v.1.val.val∈gramCleanSupport p v.1.val.val :=
      (mem_coordinateEdgeSupport_iff_exists p _ _).mpr ⟨0,rfl⟩
    have he : v.1.val.val∈gramGeneralFarEdges p hk x y :=
      (mem_gramGeneralFarEdges p hk x y _).mpr ⟨Sum.inl v.1.val,hb,hanchor⟩
    rw [←I.edges_eq] at he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    apply Finset.mem_image.mpr
    refine ⟨(i,v.2),Finset.mem_univ _,?_⟩
    change Quotient.mk p.coordinate (gramLocalCyclicEdge hk I.start I.bound i,v.2)=C
    rw [hi]
    exact hv

/-- The local quotient is its literal original-coordinate image. -/
private noncomputable def localCoordinateQuotientImageEquiv {k : ℕ}
    (p : GramWickPattern k) (hk : 0 < k) (a : Fin k) (y : GramDamagedVertex p)
    (I : GramSampleAttachmentClosedInterval p hk a y) :
    Quotient (gramLocalClosedPattern p hk I.start I.bound).coordinate ≃
      gramLocalClosedCoordinateImage p hk a y I := by
  classical
  let f := fun v : GramCoordinateOccurrence I.length =>
    (gramLocalCyclicEdge hk I.start I.bound v.1,v.2)
  have he : Set.range (@Quotient.mk'' _ p.coordinate ∘ f)=
      (gramLocalClosedCoordinateImage p hk a y I : Set (Quotient p.coordinate)) := by
    ext C
    simp only [Set.mem_range,Function.comp_apply,Finset.mem_coe,
      gramLocalClosedCoordinateImage,Finset.mem_image,Finset.mem_univ,true_and,f]
  exact (Setoid.comapQuotientEquiv f p.coordinate).trans (Set.equivOfEq he)

/-- Each actual far clean block contributes precisely two local coordinate
classes, independently of the original numerical coordinate labeling. -/
theorem gramLocalClosedPattern_coordinate_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,
      GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y (.inl S))
    (I : GramSampleAttachmentClosedInterval p hk a y) :
    Nat.card (Quotient (gramLocalClosedPattern p hk I.start I.bound).coordinate)=
      2*(gramGeneralFarBlocks p hk (.inl (Quotient.mk p.sample a)) y).card := by
  let x : GramDamagedVertex p := .inl (Quotient.mk p.sample a)
  rw [Nat.card_congr (localCoordinateQuotientImageEquiv p hk a y I),
    Nat.card_eq_fintype_card,Fintype.card_coe,
    gramLocalClosedCoordinateImage_eq p W hk a y hxy hx hy hS I,
    Finset.card_image_of_injective _ (gramFarCleanCoordinateClass_injective p hk x y)]
  rw [gramGeneralFarBlocks_eq_clean_image p W hk x y hxy hx hy hS,
    Finset.card_image_of_injective _ Sum.inl_injective]
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `closed_sample_attachment` -/

section

/-! # Genuine leading closed local object at a sample attachment

Exact original class images and the actual pendant incidence-tree Euler
identity imply zero local deficit. Nonnegativity of the actual generated
minimum then proves that the pulled-back local kernels are already the
mate-generated kernels. Neither zero deficit nor minimality is a premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramLocalCyclicEdges_card {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) : (gramLocalCyclicEdges hk a hn).card=n := by
  rw [gramLocalCyclicEdges,Finset.card_image_of_injective _
    (gramLocalCyclicEdge hk a hn).injective]
  simp only [Finset.card_univ,Fintype.card_fin]

theorem GramSampleAttachmentClosedInterval.length_eq_farEdges_card {k : ℕ}
    (p : GramWickPattern k) (hk : 0 < k) (a : Fin k) (y : GramDamagedVertex p)
    (I : GramSampleAttachmentClosedInterval p hk a y) :
    I.length=(gramGeneralFarEdges p hk (.inl (Quotient.mk p.sample a)) y).card := by
  rw [←I.edges_eq,gramLocalCyclicEdges_card]

/-- Local zero deficit follows from genuine whole-component coverage and
its actual tree Euler identity. No local deficit bound is supplied. -/
theorem gramSampleAttachmentClosedInterval_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,
      GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y (.inl S))
    (I : GramSampleAttachmentClosedInterval p hk a y) :
    gramDimensionDeficit (gramLocalClosedPattern p hk I.start I.bound)=0 := by
  have hs := gramLocalClosedPattern_sample_card p W hk a y hxy hx hy I
  have hc := gramLocalClosedPattern_coordinate_card p W hk a y hxy hx hy hS I
  have hE := gramSampleRootFar_euler p W hk (Quotient.mk p.sample a) y hxy hx hy hS
  rw [←I.length_eq_farEdges_card p hk a y] at hE
  have hEi : (I.length : ℤ)=
      ((gramGeneralFarSampleClasses p hk (.inl (Quotient.mk p.sample a)) y).card : ℤ)+
      ((gramGeneralFarBlocks p hk (.inl (Quotient.mk p.sample a)) y).card : ℤ) := by
    exact_mod_cast hE
  unfold gramDimensionDeficit
  rw [hs,hc]
  push_cast
  omega

/-- The same actual restricted mate generates BOTH full local kernels. -/
theorem gramSampleAttachmentClosedInterval_minimal {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,
      GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y (.inl S))
    (I : GramSampleAttachmentClosedInterval p hk a y) :
    gramMinimalPattern (I.pairing p W hk a y hxy hx hy hS)=
      gramLocalClosedPattern p hk I.start I.bound :=
  gramMinimalPattern_eq_of_zero_deficit _ (I.pairing p W hk a y hxy hx hy hS)
    I.positive (gramSampleAttachmentClosedInterval_zero_deficit p W hk a y hxy hx hy hS I)

/-- An actual sample-containing far component supplies a genuine generated
leading closed configuration on the literal original interval. -/
noncomputable def gramSampleAttachmentMinimalConfiguration {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,
      GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y (.inl S)) :
    let I := gramSampleAttachmentClosedInterval p W hk a y hxy hx hy hS
    GramMinimalConfiguration I.length := by
  let I := gramSampleAttachmentClosedInterval p W hk a y hxy hx hy hS
  exact ⟨gramLocalClosedPattern p hk I.start I.bound,
    I.pairing p W hk a y hxy hx hy hS,
    gramSampleAttachmentClosedInterval_minimal p W hk a y hxy hx hy hS I⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end
