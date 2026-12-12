import graph.offdiag.gram.clean.last
import graph.offdiag.gram.core.path_segment_status
import graph.offdiag.gram.intrinsic.cyclic_segment_metadata
import graph.offdiag.gram.marked.clean_boundary_pivot

/-!
# Last writer tags

This module collects the following parts, each in its own section:

- `last_reader_joint_recovery`: Joint actual recovery of a clean strip orientation and lower state
- `last_state_tags`: Genuine all-tag transport for the actual-state clean reader
- `last_writer`: A computed actual clean boundary writer
- `last_primitive_equiv`: Genuine enabled clean primitive equivalence
- `last_writer_tags`: Canonically reconstructed all-tag inverse of the clean writer
-/

/-! ## `last_reader_joint_recovery` -/

section

/-! # Joint actual recovery of a clean strip orientation and lower state

The real boundary writer recovers the complete lower last-tagged state.
Its checked forward roundtrip then identifies the independent orientation.
All charts and kernel equalities are derived from actual geometry; the
independent record carries no output unit, layout or rotation address.
-/

open scoped Classical
set_option quotPrecheck false
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanJointRecoveryQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanJointRecoveryCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

namespace GramCleanLongStripPivot
section
variable {n : ℕ} {p : GramWickPattern ((n+1)+2)} {C : GramIntrinsicCoreSegmentClass p}
  (P : GramCleanLongStripPivot p C) (W : GramPatternPairing p)
  (hmin : gramMinimalPattern W=p)
  (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
  (z : GramIntrinsicTaggedCorePort p)
  (hz : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCleanBlockEdges p P.N ∨
    gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z)=P.X)
local notation "R" => P.rootChart W hmin hfull z hz
local notation "hf" => P.erased_all_core_at W hmin R hfull
local notation "hc" => (P.lastRootPort W hmin hfull z hz).property

/-- The canonical state-level reader reverses this actual writer step. -/
theorem lastRootLowerState_reader
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last (n+2)) :
    gramCleanLastStateReader (P.lastRootLowerState W hmin hfull z hz) hf hc
      ((R).permutation W)=
        (⟨(⟨p,W,hmin⟩ : GramMinimalConfiguration ((n+1)+2)),⟨z,hzlast⟩⟩ :
          GramActualTaggedLastRootConfiguration (n+2)) := by
  exact (gramCleanLastStateReader_old ((R).erasedPattern W) ((R).erasedPairing W)
    ((P.taggedPortEquiv_at W hmin hfull R).symm z)
    (P.inverse_root_last W hmin hfull z hz) hf hc ((R).permutation W)).trans
      (P.last_root_state_roundtrip W hmin hfull z hz hzlast)

/-- Equality of genuine lower states can be used before substituting a
large concrete reader output into the actual chart expressions. -/
theorem lastRootLowerState_reader_of_eq
    (T : GramActualTaggedLastRootConfiguration n)
    (hstate : P.lastRootLowerState W hmin hfull z hz=T)
    (hfT : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern T.1.2.val),
      GramIntrinsicBridgeCore (gramMinimalPattern T.1.2.val) v)
    (hcT : (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot T)).1∈
      gramIntrinsicCoveredEdges (gramMinimalPattern T.1.2.val))
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last (n+2)) :
    gramCleanLastStateReader T hfT hcT ((R).permutation W)=
      (⟨(⟨p,W,hmin⟩ : GramMinimalConfiguration ((n+1)+2)),⟨z,hzlast⟩⟩ :
        GramActualTaggedLastRootConfiguration (n+2)) := by
  have h:=gramCleanLastStateReader_congr (P.lastRootLowerState W hmin hfull z hz) T
    hstate hf hfT hc hcT ((R).permutation W)
  exact h.symm.trans (P.lastRootLowerState_reader W hmin hfull z hz hzlast)

end
end GramCleanLongStripPivot

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))
  {C : GramIntrinsicCoreSegmentClass (gramCanonicalCleanLastReader p W z hfull hc π).1.1}
  (P : GramCleanLongStripPivot (gramCanonicalCleanLastReader p W z hfull hc π).1.1 C)
  (hdata :
    (P.s=gramIntrinsicTaggedCorePort_attachment (gramCanonicalCleanLastReader p W z hfull hc π).2.val ∧
      (gramIntrinsicTaggedCorePort_original (gramCanonicalCleanLastReader p W z hfull hc π).2.val).1∈
        gramIntrinsicCleanBlockEdges (gramCanonicalCleanLastReader p W z hfull hc π).1.1 P.N ∧
      gramSampleEndpointClass (gramCanonicalCleanLastReader p W z hfull hc π).1.1
        (gramIntrinsicTaggedCorePort_original (gramCanonicalCleanLastReader p W z hfull hc π).2.val)=P.S) ∨
    (P.b=gramIntrinsicTaggedCorePort_attachment (gramCanonicalCleanLastReader p W z hfull hc π).2.val ∧
      (gramIntrinsicTaggedCorePort_original (gramCanonicalCleanLastReader p W z hfull hc π).2.val).1∈
        gramIntrinsicCleanBlockEdges (gramCanonicalCleanLastReader p W z hfull hc π).1.1 P.B ∧
      gramSampleEndpointClass (gramCanonicalCleanLastReader p W z hfull hc π).1.1
        (gramIntrinsicTaggedCorePort_original (gramCanonicalCleanLastReader p W z hfull hc π).2.val)=P.X))
local notation "X" => gramCanonicalCleanLastReader p W z hfull hc π
local notation "hf" => gramCanonicalCleanLastReader_all_core p W z hfull hc π
local notation "hz" => gramCanonicalCleanLastReader_pivot_root_test p W z hfull hc π P hdata

local notation "R" => P.rootChart (X).1.2.val (X).1.2.property hf (X).2.val hz
local notation "Y" => P.lastRootLowerState (X).1.2.val (X).1.2.property hf (X).2.val hz
local notation "hfy" => P.erased_all_core_at (X).1.2.val (X).1.2.property R hf
local notation "hcy" => (P.lastRootPort (X).1.2.val (X).1.2.property hf (X).2.val hz).property

/-- The orientation is read from actual mates after the whole genuine
lower state has been recovered. -/
theorem gramCanonicalCleanLastReader_pivot_permutation
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    (R).permutation (X).1.2.val=π := by
  have hstate:=gramCanonicalCleanLastReader_pivot_lower_state p W z hfull hc π P hdata hzlast
  have hforward:=P.lastRootLowerState_reader_of_eq (X).1.2.val (X).1.2.property hf (X).2.val hz
    (gramCleanReaderOldLastState p W z hzlast) hstate hfull hc (X).2.property
  have houtputs : gramCanonicalCleanLastReader p W z hfull hc ((R).permutation (X).1.2.val)=X :=
    (gramCleanLastStateReader_old p W z hzlast hfull hc ((R).permutation (X).1.2.val)).symm.trans hforward
  apply gramCanonicalCleanLastReader_orientation_injective p W z hfull hc
  exact congrArg (fun T : GramActualTaggedLastRootConfiguration (n+2)=>T.1.2.val.val) houtputs

/-- This is a genuine reader-to-writer inverse: both finite orientation
and entire actual proper lower state are recovered. -/
theorem gramCanonicalCleanLastReader_pivot_joint_recovery
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    (R).permutation (X).1.2.val=π ∧
      Y=gramCleanReaderOldLastState p W z hzlast :=
  ⟨gramCanonicalCleanLastReader_pivot_permutation p W z hfull hc π P hdata hzlast,
    gramCanonicalCleanLastReader_pivot_lower_state p W z hfull hc π P hdata hzlast⟩

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_state_tags` -/

section

/-! # Genuine all-tag transport for the actual-state clean reader

Canonicalization uses the supplied minimum's equality proof only. The
reader then transports every actual attachment-tagged endpoint, preserving
the distinct sample/block tags over one original endpoint. This is a
local primitive map, not a multi-segment family equivalence.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanStateTagsQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanStateTagsCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section Root
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration n)

@[simp] theorem gramCleanLastStateCanonicalRoot_original :
    gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot X)=
      gramIntrinsicTaggedCorePort_original X.2.val :=
  GramSafePatternEq.taggedPortEquiv_original X.1.2.property.symm X.2.val

@[simp] theorem gramCleanLastStateCanonicalRoot_kind :
    gramIntrinsicTaggedCorePortKind (gramCleanLastStateCanonicalRoot X)=
      gramIntrinsicTaggedCorePortKind X.2.val :=
  gramSafePatternEq_taggedPort_kind X.1.2.property.symm X.2.val

theorem gramCleanLastStateCanonicalRoot_last :
    (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot X)).1=Fin.last n :=
  (congrArg Prod.fst (gramCleanLastStateCanonicalRoot_original X)).trans X.2.property

/-- Replacing an actual minimum by its generated presentation changes
neither its literal word nor its true last attachment tag. -/
theorem gramCleanReaderCanonicalOldLastState_eq :
    gramCleanReaderOldLastState X.1.1 X.1.2.val (gramCleanLastStateCanonicalRoot X)
      (gramCleanLastStateCanonicalRoot_last X)=X := by
  apply gramActualTaggedLastRootConfiguration_ext
  · rfl
  · exact congrArg Prod.snd (gramCleanLastStateCanonicalRoot_original X)
  · exact gramCleanLastStateCanonicalRoot_kind X
end Root

section Reader
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration n)
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern X.1.2.val),
    GramIntrinsicBridgeCore (gramMinimalPattern X.1.2.val) v)
  (hc : (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot X)).1∈
    gramIntrinsicCoveredEdges (gramMinimalPattern X.1.2.val))
  (π : Equiv.Perm (Fin 2))

/-- This transports ALL actual tags through the independent reader. -/
noncomputable def gramCleanLastStateReaderTaggedPortEquiv :
    GramIntrinsicTaggedCorePort X.1.1 ≃
      GramIntrinsicTaggedCorePort (gramCleanLastStateReader X hfull hc π).1.1 :=
  (GramSafePatternEq.taggedPortEquiv X.1.2.property.symm).trans
    (gramCanonicalCleanLastReaderTaggedPortEquiv X.1.1 X.1.2.val
      (gramCleanLastStateCanonicalRoot X) hfull hc π)

@[simp] theorem gramCleanLastStateReaderTaggedPortEquiv_root :
    gramCleanLastStateReaderTaggedPortEquiv X hfull hc π X.2.val=
      (gramCleanLastStateReader X hfull hc π).2.val :=
  gramCanonicalCleanLastReaderTaggedPortEquiv_root X.1.1 X.1.2.val
    (gramCleanLastStateCanonicalRoot X) hfull hc π

@[simp] theorem gramCleanLastStateReaderTaggedPortEquiv_side
    (z : GramIntrinsicTaggedCorePort X.1.1) :
    (gramIntrinsicTaggedCorePort_original (gramCleanLastStateReaderTaggedPortEquiv X hfull hc π z)).2=
      (gramIntrinsicTaggedCorePort_original z).2 :=
  (gramCanonicalCleanLastReaderTaggedPortEquiv_side X.1.1 X.1.2.val
    (gramCleanLastStateCanonicalRoot X) hfull hc π
    (GramSafePatternEq.taggedPortEquiv X.1.2.property.symm z)).trans
      (congrArg Prod.snd (GramSafePatternEq.taggedPortEquiv_original X.1.2.property.symm z))

@[simp] theorem gramCleanLastStateReaderTaggedPortEquiv_kind
    (z : GramIntrinsicTaggedCorePort X.1.1) :
    gramIntrinsicTaggedCorePortKind (gramCleanLastStateReaderTaggedPortEquiv X hfull hc π z)=
      gramIntrinsicTaggedCorePortKind z :=
  (gramCanonicalCleanLastReaderTaggedPortEquiv_kind X.1.1 X.1.2.val
    (gramCleanLastStateCanonicalRoot X) hfull hc π
    (GramSafePatternEq.taggedPortEquiv X.1.2.property.symm z)).trans
      (gramSafePatternEq_taggedPort_kind X.1.2.property.symm z)

/-- Every actual decoded state stays genuinely all-core. -/
theorem gramCleanLastStateReader_all_core :
    ∀v : GramIntrinsicDamagedVertex (gramCleanLastStateReader X hfull hc π).1.1,
      GramIntrinsicBridgeCore (gramCleanLastStateReader X hfull hc π).1.1 v :=
  gramCanonicalCleanLastReader_all_core X.1.1 X.1.2.val
    (gramCleanLastStateCanonicalRoot X) hfull hc π

/-- The actual generated deficit is unchanged. -/
theorem gramCleanLastStateReader_deficit :
    gramDimensionDeficit (gramCleanLastStateReader X hfull hc π).1.1=
      gramDimensionDeficit X.1.1 :=
  (gramCanonicalCleanLastReader_deficit X.1.1 X.1.2.val
    (gramCleanLastStateCanonicalRoot X) hfull hc π).trans
      (congrArg gramDimensionDeficit X.1.2.property)

/-- Exact original finite-color weight, before orientation summation. -/
theorem gramCleanLastStateReader_weight (d m : ℕ) :
    gramGeneratedColorWeight (gramCleanLastStateReader X hfull hc π).1.2.val.val d m=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        gramGeneratedColorWeight X.1.2.val.val d m :=
  gramCanonicalCleanLastReader_weight X.1.1 X.1.2.val
    (gramCleanLastStateCanonicalRoot X) hfull hc π d m

/-- No proof witness or pattern presentation adds an orientation symbol. -/
theorem gramCleanLastStateReader_orientation_injective :
    Function.Injective (fun σ : Equiv.Perm (Fin 2)=>
      (gramCleanLastStateReader X hfull hc σ).1.2.val.val) :=
  gramCanonicalCleanLastReader_orientation_injective X.1.1 X.1.2.val
    (gramCleanLastStateCanonicalRoot X) hfull hc
end Reader

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_writer` -/

section

/-! # A computed actual clean boundary writer

The actual long last-rooted clean tag chooses its genuine pivot and
counterpart chart. The writer returns only its orientation and complete
proper lower state. The independent reader has a clean output root, and
on the enabled domain both actual constructions are inverse.
-/

open scoped Classical
set_option quotPrecheck false
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanWriterQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanWriterCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section ReaderClean
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))
local notation "a" => (Subtype.mk (gramIntrinsicTaggedCorePort_original z) hc :
  GramCleanIncidencePort (gramMinimalPattern W))
local notation "B" => gramCleanIncidencePortBlock (gramMinimalPattern W) a
local notation "S" => gramSampleEndpointClass (gramMinimalPattern W) (Subtype.val a)
local notation "A" => gramCleanIncidencePortBoundary (gramMinimalPattern W) a
local notation "Q" => gramCorePathInsertedPattern p W B S A π
local notation "U" => gramCorePathInsertedPairing p W B S A π
local notation "T" => gramCorePathTaggedPortEquiv p W B S A π
  (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S))
local notation "i" => Prod.fst (gramIntrinsicTaggedCorePort_original (T z))
local notation "r" => gramSingletonRotation i
local notation "E" => gramIntrinsicTaggedCorePortCyclicEquiv Q U r (gramSingletonRotation_next i)
local notation "X" => gramCanonicalCleanLastReader p W z hfull hc π

/-- Cleanliness is a consequence of the actual selected port maps and
cyclic transport; it is not an independent reader output condition. -/
theorem gramCanonicalCleanLastReader_root_clean :
    (gramIntrinsicTaggedCorePort_original (X).2.val).1∈gramIntrinsicCoveredEdges (X).1.1 := by
  have hnot : (gramIntrinsicTaggedCorePort_original z).1∉gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W) :=
    fun h=>(Finset.mem_sdiff.mp h).2 hc
  have ht : (gramIntrinsicTaggedCorePort_original (T z)).1∉gramIntrinsicDirtyOriginalEdges Q :=
    fun h=>hnot ((gramCorePathTaggedPort_dirty_iff p W B S A π
      (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S)) z).mp h)
  have hx : (gramIntrinsicTaggedCorePort_original (X).2.val).1∉gramIntrinsicDirtyOriginalEdges (X).1.1 := by
    intro h
    apply ht
    have hh:=(gramIntrinsicTaggedCorePort_dirty_cyclic_iff Q U r
      (gramSingletonRotation_next i) (X).2.val).mpr h
    have he : E (X).2.val=T z:=(E).apply_symm_apply (T z)
    exact Eq.mp (congrArg (fun t =>
      (gramIntrinsicTaggedCorePort_original t).1∈gramIntrinsicDirtyOriginalEdges Q) he) hh
  by_contra h
  exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
end ReaderClean

section Writer
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration (n+2))
  (hfull : ∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v)
  (hc : (gramIntrinsicTaggedCorePort_original X.2.val).1∈gramIntrinsicCoveredEdges X.1.1)
  (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
    (gramIntrinsicCoreBoundarySegmentProjection X.1.1 (gramIntrinsicTaggedCorePortBoundary X.1.1 X.2.val))))
include hfull hc hlong

/-- Chosen only from the proved actual strengthened boundary fiber. -/
noncomputable def gramCanonicalCleanLastWriterPivot :
    GramCleanLongStripPivot X.1.1
      (gramIntrinsicCoreBoundarySegmentProjection X.1.1 (gramIntrinsicTaggedCorePortBoundary X.1.1 X.2.val)) :=
  Classical.choose (exists_gramMarkedCleanBoundaryPivot_data X.1.1 X.1.2.val hfull X.2.val hc hlong)

local notation "P" => gramCanonicalCleanLastWriterPivot X hfull hc hlong

theorem gramCanonicalCleanLastWriterPivot_data :
    ((P).s=gramIntrinsicTaggedCorePort_attachment X.2.val ∧
      (gramIntrinsicTaggedCorePort_original X.2.val).1∈gramIntrinsicCleanBlockEdges X.1.1 (P).N ∧
      gramSampleEndpointClass X.1.1 (gramIntrinsicTaggedCorePort_original X.2.val)=(P).S) ∨
    ((P).b=gramIntrinsicTaggedCorePort_attachment X.2.val ∧
      (gramIntrinsicTaggedCorePort_original X.2.val).1∈gramIntrinsicCleanBlockEdges X.1.1 (P).B ∧
      gramSampleEndpointClass X.1.1 (gramIntrinsicTaggedCorePort_original X.2.val)=(P).X) :=
  Classical.choose_spec (exists_gramMarkedCleanBoundaryPivot_data X.1.1 X.1.2.val hfull X.2.val hc hlong)

theorem gramCanonicalCleanLastWriterPivot_root_test :
    (gramIntrinsicTaggedCorePort_original X.2.val).1∈gramIntrinsicCleanBlockEdges X.1.1 (P).N ∨
      gramSampleEndpointClass X.1.1 (gramIntrinsicTaggedCorePort_original X.2.val)=(P).X := by
  rcases gramCanonicalCleanLastWriterPivot_data X hfull hc hlong with ⟨_,hm,_⟩|⟨_,_,hs⟩
  · exact Or.inl hm
  · exact Or.inr hs

local notation "hz" => gramCanonicalCleanLastWriterPivot_root_test X hfull hc hlong
local notation "R" => (P).rootChart X.1.2.val X.1.2.property hfull X.2.val hz

/-- Its only finite symbol is one orientation. The lower word and tag
are computed by actual restriction and attachment-dependent inversion. -/
noncomputable def gramCanonicalCleanLastWriter :
    Equiv.Perm (Fin 2) × GramActualTaggedLastRootConfiguration n :=
  ((R).permutation X.1.2.val,(P).lastRootLowerState X.1.2.val X.1.2.property hfull X.2.val hz)

/-- Package the actual two field equalities before specializing the
writer at a large independently constructed output. -/
theorem gramCanonicalCleanLastWriter_eq_of_pivot
    (σ : Equiv.Perm (Fin 2)) (T : GramActualTaggedLastRootConfiguration n)
    (hπ : (R).permutation X.1.2.val=σ)
    (hT : (P).lastRootLowerState X.1.2.val X.1.2.property hfull X.2.val hz=T) :
    gramCanonicalCleanLastWriter X hfull hc hlong=(σ,T) :=
  Prod.ext hπ hT

local notation "Y" => (gramCanonicalCleanLastWriter X hfull hc hlong).2

/-- The computed proper lower state remains all-core. -/
theorem gramCanonicalCleanLastWriter_lower_all_core :
    ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern (Y).1.2.val),
      GramIntrinsicBridgeCore (gramMinimalPattern (Y).1.2.val) v :=
  (P).erased_all_core_at X.1.2.val X.1.2.property R hfull

/-- The computed lower root is an actual covered incidence. -/
theorem gramCanonicalCleanLastWriter_lower_clean :
    (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot Y)).1∈
      gramIntrinsicCoveredEdges (gramMinimalPattern (Y).1.2.val) :=
  ((P).lastRootPort X.1.2.val X.1.2.property hfull X.2.val hz).property

/-- Reading the actual writer's independent record recovers its whole
original proper last-tagged state. -/
theorem gramCanonicalCleanLastWriter_reader :
    gramCleanLastStateReader Y
        (gramCanonicalCleanLastWriter_lower_all_core X hfull hc hlong)
        (gramCanonicalCleanLastWriter_lower_clean X hfull hc hlong)
        (gramCanonicalCleanLastWriter X hfull hc hlong).1=X :=
  (P).lastRootLowerState_reader X.1.2.val X.1.2.property hfull X.2.val hz X.2.property
end Writer

section ReaderWriter
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))
  (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n)
  (hl : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge (gramMinimalPattern W)
    (gramIntrinsicCoreBoundarySegmentProjection (gramMinimalPattern W)
      (gramIntrinsicTaggedCorePortBoundary (gramMinimalPattern W) z))))
local notation "X" => gramCanonicalCleanLastReader p W z hfull hc π
local notation "hf" => gramCanonicalCleanLastReader_all_core p W z hfull hc π
local notation "hco" => gramCanonicalCleanLastReader_root_clean p W z hfull hc π
local notation "hlo" => gramCanonicalCleanLastReader_root_long p W z hfull hc π hl
local notation "P" => gramCanonicalCleanLastWriterPivot X hf hco hlo

/-- Every independent enabled clean record is recovered by the canonical
actual boundary writer, with no supplied pivot, chart or root address. -/
theorem gramCanonicalCleanLastReader_writer :
    gramCanonicalCleanLastWriter X hf hco hlo=(π,gramCleanReaderOldLastState p W z hzlast) := by
  have h:=gramCanonicalCleanLastReader_pivot_joint_recovery p W z hfull hc π P
    (gramCanonicalCleanLastWriterPivot_data X hf hco hlo) hzlast
  exact gramCanonicalCleanLastWriter_eq_of_pivot X hf hco hlo π
    (gramCleanReaderOldLastState p W z hzlast) h.1 h.2
end ReaderWriter

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_primitive_equiv` -/

section

/-! # Genuine enabled clean primitive equivalence

The actual reader extends a true physical segment of length greater than
two. The actual boundary writer contracts a true segment of length greater
than four. Both directions construct proper minima and genuine roots;
the lower enabled-length fact follows from the exact +2 ledger and actual
readback, rather than a supplied endpoint, kernel or local-deficit premise.
-/

open scoped Classical
set_option quotPrecheck false
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanPrimitiveQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanPrimitiveCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

noncomputable abbrev gramCleanPrimitiveRootLength {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) : ℕ :=
  Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
    (gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val))

noncomputable abbrev gramCleanPrimitiveCanonicalLength {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) : ℕ :=
  Nat.card (GramIntrinsicSegmentPhysicalEdge (gramMinimalPattern X.1.2.val)
    (gramIntrinsicTaggedCorePortSegment (gramMinimalPattern X.1.2.val)
      (gramCleanLastStateCanonicalRoot X)))

noncomputable def GramCleanStateEnabled {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) : Prop :=
  (∀v : GramIntrinsicDamagedVertex (gramMinimalPattern X.1.2.val),
    GramIntrinsicBridgeCore (gramMinimalPattern X.1.2.val) v) ∧
  (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot X)).1∈
    gramIntrinsicCoveredEdges (gramMinimalPattern X.1.2.val) ∧
  2 < gramCleanPrimitiveCanonicalLength X

noncomputable def GramCleanStateLong {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) : Prop :=
  (∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v) ∧
  (gramIntrinsicTaggedCorePort_original X.2.val).1∈gramIntrinsicCoveredEdges X.1.1 ∧
  4 < gramCleanPrimitiveRootLength X

abbrev GramCleanEnabledLastState (n : ℕ) :=
  {X : GramActualTaggedLastRootConfiguration n // GramCleanStateEnabled X}

abbrev GramCleanLongLastState (n : ℕ) :=
  {X : GramActualTaggedLastRootConfiguration (n+2) // GramCleanStateLong X}

section ActualWriter
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration (n+2))
  (hfull : ∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v)
  (hc : (gramIntrinsicTaggedCorePort_original X.2.val).1∈gramIntrinsicCoveredEdges X.1.1)
  (hlong : 4 < gramCleanPrimitiveRootLength X)
local notation "code" => gramCanonicalCleanLastWriter X hfull hc hlong
local notation "Y" => Prod.snd code
local notation "hfY" => gramCanonicalCleanLastWriter_lower_all_core X hfull hc hlong
local notation "hcY" => gramCanonicalCleanLastWriter_lower_clean X hfull hc hlong

/-- The genuine lower root remains in the enabled domain. Its length
bound is forced by the actual reader's exact physical +2 identity. -/
theorem gramCanonicalCleanLastWriter_lower_enabled : GramCleanStateEnabled Y := by
  refine ⟨hfY,hcY,?_⟩
  have hlen:=gramCanonicalCleanLastReader_root_length (Y).1.1 (Y).1.2.val
    (gramCleanLastStateCanonicalRoot Y) hfY hcY (Prod.fst code)
  change gramCleanPrimitiveRootLength (gramCleanLastStateReader Y hfY hcY (Prod.fst code))=
    gramCleanPrimitiveCanonicalLength Y+2 at hlen
  have hread:=congrArg (fun T : GramActualTaggedLastRootConfiguration (n+2)=>
    gramCleanPrimitiveRootLength T) (gramCanonicalCleanLastWriter_reader X hfull hc hlong)
  have hh : gramCleanPrimitiveRootLength X=gramCleanPrimitiveCanonicalLength Y+2 :=
    hread.symm.trans hlen
  omega
end ActualWriter

section ActualReader
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration n)
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern X.1.2.val),
    GramIntrinsicBridgeCore (gramMinimalPattern X.1.2.val) v)
  (hc : (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot X)).1∈
    gramIntrinsicCoveredEdges (gramMinimalPattern X.1.2.val))
  (hl : 2 < gramCleanPrimitiveCanonicalLength X) (π : Equiv.Perm (Fin 2))
local notation "Y" => gramCleanLastStateReader X hfull hc π
local notation "hfY" => gramCleanLastStateReader_all_core X hfull hc π
local notation "hcY" => gramCanonicalCleanLastReader_root_clean X.1.1 X.1.2.val
  (gramCleanLastStateCanonicalRoot X) hfull hc π
local notation "hlY" => gramCanonicalCleanLastReader_root_long X.1.1 X.1.2.val
  (gramCleanLastStateCanonicalRoot X) hfull hc π hl

/-- Canonicalization of an actual minimum introduces no extra state:
the actual boundary writer recovers this very input and its orientation. -/
theorem gramCleanLastStateReader_writer :
    gramCanonicalCleanLastWriter Y hfY hcY hlY=(π,X) := by
  have h:=gramCanonicalCleanLastReader_writer X.1.1 X.1.2.val
    (gramCleanLastStateCanonicalRoot X) hfull hc π
    (gramCleanLastStateCanonicalRoot_last X) hl
  exact h.trans (congrArg (fun T : GramActualTaggedLastRootConfiguration n=>(π,T))
    (gramCleanReaderCanonicalOldLastState_eq X))
end ActualReader

noncomputable def gramCleanPrimitiveRead {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramCleanEnabledLastState n) : GramCleanLongLastState n :=
  let X:=u.2.val
  let hf:=u.2.property.1
  let hc:=u.2.property.2.1
  let hl:=u.2.property.2.2
  ⟨gramCleanLastStateReader X hf hc u.1,
    gramCleanLastStateReader_all_core X hf hc u.1,
    gramCanonicalCleanLastReader_root_clean X.1.1 X.1.2.val
      (gramCleanLastStateCanonicalRoot X) hf hc u.1,
    gramCanonicalCleanLastReader_root_long X.1.1 X.1.2.val
      (gramCleanLastStateCanonicalRoot X) hf hc u.1 hl⟩

noncomputable def gramCleanPrimitiveWrite {n : ℕ} (X : GramCleanLongLastState n) :
    Equiv.Perm (Fin 2) × GramCleanEnabledLastState n :=
  let code:=gramCanonicalCleanLastWriter X.val X.property.1 X.property.2.1 X.property.2.2
  ⟨code.1,⟨code.2,gramCanonicalCleanLastWriter_lower_enabled
    X.val X.property.1 X.property.2.1 X.property.2.2⟩⟩

private theorem cleanEnabledRecord_ext {n : ℕ}
    (a b : Equiv.Perm (Fin 2) × GramCleanEnabledLastState n)
    (hπ : a.1=b.1) (hX : a.2.val=b.2.val) : a=b :=
  Prod.ext hπ (Subtype.ext hX)

private theorem cleanPrimitiveWrite_eq_of_code {n : ℕ}
    (X : GramCleanLongLastState n) (u : Equiv.Perm (Fin 2) × GramCleanEnabledLastState n)
    (h : gramCanonicalCleanLastWriter X.val X.property.1 X.property.2.1 X.property.2.2=
      (u.1,u.2.val)) : gramCleanPrimitiveWrite X=u := by
  refine cleanEnabledRecord_ext (gramCleanPrimitiveWrite X) u ?_ ?_
  · exact congrArg (fun c : Equiv.Perm (Fin 2) × GramActualTaggedLastRootConfiguration n=>c.1) h
  · exact congrArg (fun c : Equiv.Perm (Fin 2) × GramActualTaggedLastRootConfiguration n=>c.2) h

/-- This is an actual local family equivalence, proved from the original
mate constructions and both genuine primitive inverses. -/
noncomputable def gramCleanLastPrimitiveEquiv (n : ℕ) :
    (Equiv.Perm (Fin 2) × GramCleanEnabledLastState n) ≃ GramCleanLongLastState n where
  toFun:=gramCleanPrimitiveRead
  invFun:=gramCleanPrimitiveWrite
  left_inv u:=by
    have h:=gramCleanLastStateReader_writer u.2.val u.2.property.1 u.2.property.2.1
      u.2.property.2.2 u.1
    exact cleanPrimitiveWrite_eq_of_code (gramCleanPrimitiveRead u) u h
  right_inv X:=by
    apply Subtype.ext
    exact gramCanonicalCleanLastWriter_reader X.val X.property.1 X.property.2.1 X.property.2.2

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_writer_tags` -/

section

/-! # Canonically reconstructed all-tag inverse of the clean writer

After actual restriction has computed the independent record, the writer
uses the canonical reader's true all-tag map and its proved state equality.
Thus all labels can be pulled back without an oracle chart map or an
unproved equality between independently chosen pivot charts.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanWriterTagsQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanWriterTagsCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

private theorem cleanStatePatternCast_root {n : ℕ}
    (X Y : GramActualTaggedLastRootConfiguration n) (h : X=Y) :
    GramSafePatternEq.taggedPortEquiv
      (congrArg (fun T : GramActualTaggedLastRootConfiguration n=>T.1.1) h) X.2.val=Y.2.val := by
  subst Y
  rfl

section
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration (n+2))
  (hfull : ∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v)
  (hc : (gramIntrinsicTaggedCorePort_original X.2.val).1∈gramIntrinsicCoveredEdges X.1.1)
  (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
    (gramIntrinsicCoreBoundarySegmentProjection X.1.1 (gramIntrinsicTaggedCorePortBoundary X.1.1 X.2.val))))
local notation "code" => gramCanonicalCleanLastWriter X hfull hc hlong
local notation "Y" => Prod.snd code
local notation "hfY" => gramCanonicalCleanLastWriter_lower_all_core X hfull hc hlong
local notation "hcY" => gramCanonicalCleanLastWriter_lower_clean X hfull hc hlong
local notation "Z" => gramCleanLastStateReader Y hfY hcY (Prod.fst code)
local notation "hrebuild" => gramCanonicalCleanLastWriter_reader X hfull hc hlong

/-- The map is constructed from the independent reader of the computed
record. Its inverse, rather than auxiliary pivot data, transports labels. -/
noncomputable def gramCanonicalCleanLastWriterTaggedPortEquiv :
    GramIntrinsicTaggedCorePort (Y).1.1 ≃ GramIntrinsicTaggedCorePort X.1.1 :=
  (gramCleanLastStateReaderTaggedPortEquiv Y hfY hcY (Prod.fst code)).trans
    (GramSafePatternEq.taggedPortEquiv
      (congrArg (fun T : GramActualTaggedLastRootConfiguration (n+2)=>T.1.1) hrebuild))

@[simp] theorem gramCanonicalCleanLastWriterTaggedPortEquiv_root :
    gramCanonicalCleanLastWriterTaggedPortEquiv X hfull hc hlong (Y).2.val=X.2.val := by
  change GramSafePatternEq.taggedPortEquiv
    (congrArg (fun T : GramActualTaggedLastRootConfiguration (n+2)=>T.1.1) hrebuild)
    (gramCleanLastStateReaderTaggedPortEquiv Y hfY hcY (Prod.fst code) (Y).2.val)=X.2.val
  rw [gramCleanLastStateReaderTaggedPortEquiv_root]
  exact cleanStatePatternCast_root Z X hrebuild

@[simp] theorem gramCanonicalCleanLastWriterTaggedPortEquiv_side
    (z : GramIntrinsicTaggedCorePort (Y).1.1) :
    (gramIntrinsicTaggedCorePort_original (gramCanonicalCleanLastWriterTaggedPortEquiv X hfull hc hlong z)).2=
      (gramIntrinsicTaggedCorePort_original z).2 := by
  exact (congrArg Prod.snd (GramSafePatternEq.taggedPortEquiv_original _
    (gramCleanLastStateReaderTaggedPortEquiv Y hfY hcY (Prod.fst code) z))).trans
      (gramCleanLastStateReaderTaggedPortEquiv_side Y hfY hcY (Prod.fst code) z)

@[simp] theorem gramCanonicalCleanLastWriterTaggedPortEquiv_kind
    (z : GramIntrinsicTaggedCorePort (Y).1.1) :
    gramIntrinsicTaggedCorePortKind (gramCanonicalCleanLastWriterTaggedPortEquiv X hfull hc hlong z)=
      gramIntrinsicTaggedCorePortKind z := by
  exact (gramSafePatternEq_taggedPort_kind _
    (gramCleanLastStateReaderTaggedPortEquiv Y hfY hcY (Prod.fst code) z)).trans
      (gramCleanLastStateReaderTaggedPortEquiv_kind Y hfY hcY (Prod.fst code) z)

/-- The computed lower word carries exactly the original deficit. -/
theorem gramCanonicalCleanLastWriter_deficit :
    gramDimensionDeficit X.1.1=gramDimensionDeficit (Y).1.1 :=
  (congrArg (fun T : GramActualTaggedLastRootConfiguration (n+2)=>gramDimensionDeficit T.1.1)
    hrebuild).symm.trans (gramCleanLastStateReader_deficit Y hfY hcY (Prod.fst code))

/-- Exact original finite-label weight of the actual writer step. -/
theorem gramCanonicalCleanLastWriter_weight (d m : ℕ) :
    gramGeneratedColorWeight X.1.2.val.val d m=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        gramGeneratedColorWeight (Y).1.2.val.val d m :=
  (congrArg (fun T : GramActualTaggedLastRootConfiguration (n+2)=>
    gramGeneratedColorWeight T.1.2.val.val d m) hrebuild).symm.trans
      (gramCleanLastStateReader_weight Y hfY hcY (Prod.fst code) d m)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
