import graph.offdiag.gram.dirty.source_last_writer
import graph.offdiag.gram.dirty.source_state_segments
import graph.numeric

/-!
# Primitive metadata

This module collects the following parts, each in its own section:

- `last_primitive_equiv`: A genuine enabled dirty primitive equivalence
- `primitive_label_equiv`: Every fixed external label of the genuine dirty primitive
- `primitive_metadata`: Computed true metadata of the independent dirty primitive
-/

/-! ## `last_primitive_equiv` -/

section

/-! # A genuine enabled dirty primitive equivalence

The actual root side selects the source or target reader. It is part of
the actual state, not a new record symbol. Real long-boundary erasures
prove coverage, and the preserved side plus joint raw/tag recovery prove
injectivity. No nonloop, chart, output image or cyclic address is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def GramDirtyStateEnabled {n : ℕ} (X : GramActualTaggedLastRootConfiguration n) : Prop :=
  (∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v) ∧
    Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1 ∧
      2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val

noncomputable def GramDirtyStateLong {n : ℕ} (X : GramActualTaggedLastRootConfiguration n) : Prop :=
  (∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v) ∧
    Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1 ∧
      4 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val

abbrev GramDirtyEnabledLastState (n : ℕ) :=
  {X : GramActualTaggedLastRootConfiguration n // GramDirtyStateEnabled X}

abbrev GramDirtyLongLastState (n : ℕ) :=
  {X : GramActualTaggedLastRootConfiguration (n+1) // GramDirtyStateLong X}

noncomputable def gramDirtyPrimitiveReadState {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n) :
    GramActualTaggedLastRootConfiguration (n+1) :=
  if (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0 then
    gramDirtyLastSourceStateReader u.2.val u.2.property.2.1 u.2.property.2.2 u.1
  else gramDirtyLastStateReader u.2.val u.2.property.2.1 u.2.property.2.2 u.1

theorem gramDirtyPrimitiveReadState_side {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n) :
    (gramIntrinsicTaggedCorePort_original (gramDirtyPrimitiveReadState u).2.val).2=
      (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2 := by
  let side : GramActualTaggedLastRootConfiguration (n+1)→ Fin 2 :=
    fun Z=>(gramIntrinsicTaggedCorePort_original Z.2.val).2
  by_cases h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0
  · have he : gramDirtyPrimitiveReadState u=
        gramDirtyLastSourceStateReader u.2.val u.2.property.2.1 u.2.property.2.2 u.1 := by
      unfold gramDirtyPrimitiveReadState
      exact ite_eq_left h
    exact (congrArg side he).trans
      (gramDirtyLastSourceStateReader_side u.2.val u.2.property.2.1 u.2.property.2.2 u.1)
  · have he : gramDirtyPrimitiveReadState u=
        gramDirtyLastStateReader u.2.val u.2.property.2.1 u.2.property.2.2 u.1 := by
      unfold gramDirtyPrimitiveReadState
      exact ite_eq_right h
    exact (congrArg side he).trans
      (gramDirtyLastStateReader_side u.2.val u.2.property.2.1 u.2.property.2.2 u.1)

theorem gramDirtyPrimitiveReadState_long {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n) :
    GramDirtyStateLong (gramDirtyPrimitiveReadState u) := by
  by_cases h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0
  · have hs : GramDirtyStateLong
        (gramDirtyLastSourceStateReader u.2.val u.2.property.2.1 u.2.property.2.2 u.1) :=
      ⟨gramDirtyLastSourceStateReader_all_core u.2.val u.2.property.2.1 u.2.property.2.2 u.1
        u.2.property.1,
        gramDirtyLastSourceStateReader_dirty u.2.val u.2.property.2.1 u.2.property.2.2 u.1,
        gramDirtyLastSourceStateReader_root_long u.2.val u.2.property.2.1 u.2.property.2.2 u.1⟩
    simpa only [gramDirtyPrimitiveReadState,ite_eq_left h] using hs
  · have ht : GramDirtyStateLong
        (gramDirtyLastStateReader u.2.val u.2.property.2.1 u.2.property.2.2 u.1) :=
      ⟨gramDirtyLastStateReader_all_core u.2.val u.2.property.2.1 u.2.property.2.2 u.1
        u.2.property.1,
        gramDirtyLastStateReader_dirty u.2.val u.2.property.2.1 u.2.property.2.2 u.1,
        gramDirtyLastStateReader_root_long u.2.val u.2.property.2.1 u.2.property.2.2 u.1⟩
    simpa only [gramDirtyPrimitiveReadState,ite_eq_right h] using ht

noncomputable def gramDirtyPrimitiveRead {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n) : GramDirtyLongLastState n :=
  ⟨gramDirtyPrimitiveReadState u,gramDirtyPrimitiveReadState_long u⟩

theorem gramDirtyPrimitiveRead_injective (n : ℕ) :
    Function.Injective (gramDirtyPrimitiveRead (n:=n)) := by
  intro a b h
  have hv : gramDirtyPrimitiveReadState a=gramDirtyPrimitiveReadState b := congrArg Subtype.val h
  have hs :
      (gramIntrinsicTaggedCorePort_original a.2.val.2.val).2=
        (gramIntrinsicTaggedCorePort_original b.2.val.2.val).2 :=
    (gramDirtyPrimitiveReadState_side a).symm.trans
      ((congrArg (fun Z : GramActualTaggedLastRootConfiguration (n+1)=>
        (gramIntrinsicTaggedCorePort_original Z.2.val).2) hv).trans
          (gramDirtyPrimitiveReadState_side b))
  by_cases ha : (gramIntrinsicTaggedCorePort_original a.2.val.2.val).2=0
  · have hb : (gramIntrinsicTaggedCorePort_original b.2.val.2.val).2=0 := hs.symm.trans ha
    have he : gramDirtyLastSourceStateReader a.2.val a.2.property.2.1 a.2.property.2.2 a.1=
        gramDirtyLastSourceStateReader b.2.val b.2.property.2.1 b.2.property.2.2 b.1 := by
      simpa only [gramDirtyPrimitiveReadState,ite_eq_left ha,ite_eq_left hb] using hv
    have hr := gramDirtyLastSourceStateReader_joint_injective a.2.val b.2.val
      a.2.property.2.1 b.2.property.2.1 a.2.property.2.2 b.2.property.2.2 a.1 b.1 he
    exact Prod.ext hr.1 (Subtype.ext hr.2)
  · have hb : (gramIntrinsicTaggedCorePort_original b.2.val.2.val).2≠0 := fun h=>ha (hs.trans h)
    have he : gramDirtyLastStateReader a.2.val a.2.property.2.1 a.2.property.2.2 a.1=
        gramDirtyLastStateReader b.2.val b.2.property.2.1 b.2.property.2.2 b.1 := by
      simpa only [gramDirtyPrimitiveReadState,ite_eq_right ha,ite_eq_right hb] using hv
    have hr := gramDirtyLastStateReader_joint_injective a.2.val b.2.val
      a.2.property.2.1 b.2.property.2.1 a.2.property.2.2 b.2.property.2.2 a.1 b.1 he
    exact Prod.ext hr.1 (Subtype.ext hr.2)

theorem gramDirtyPrimitiveRead_surjective (n : ℕ) :
    Function.Surjective (gramDirtyPrimitiveRead (n:=n)) := by
  intro X
  let hf := X.property.1
  let hd := X.property.2.1
  let hl := X.property.2.2
  by_cases hs : (gramIntrinsicTaggedCorePort_original X.val.2.val).2=0
  · let Y := gramDirtySourceLastLowerState X.val hf hd hl hs
    let π := gramDirtySourceLastOrientation X.val hf hd hl
    let U : GramDirtyEnabledLastState n := ⟨Y,
      gramDirtySourceLastLowerState_all_core X.val hf hd hl hs,
      gramDirtySourceLastLowerState_dirty X.val hf hd hl hs,
      gramDirtySourceLastLowerState_long X.val hf hd hl hs⟩
    refine ⟨(π,U),?_⟩
    apply Subtype.ext
    have hy : (gramIntrinsicTaggedCorePort_original U.val.2.val).2=0 :=
      gramDirtySourceLastLowerState_side X.val hf hd hl hs
    change gramDirtyPrimitiveReadState (π,U)=X.val
    rw [gramDirtyPrimitiveReadState,ite_eq_left hy]
    exact gramDirtySourceLast_reader_roundtrip X.val hf hd hl hs
  · have ht : (gramIntrinsicTaggedCorePort_original X.val.2.val).2=1 := by
      have hu := (gramIntrinsicTaggedCorePort_original X.val.2.val).2.isLt
      apply Fin.ext
      have hz : (gramIntrinsicTaggedCorePort_original X.val.2.val).2.val≠0 := fun h=>hs (Fin.ext h)
      omega
    let Y := gramDirtyTargetLastLowerState X.val hf hd hl ht
    let π := gramDirtyTargetLastOrientation X.val hf hd hl
    let U : GramDirtyEnabledLastState n := ⟨Y,
      gramDirtyTargetLastLowerState_all_core X.val hf hd hl ht,
      gramDirtyTargetLastLowerState_dirty X.val hf hd hl ht,
      gramDirtyTargetLastLowerState_long X.val hf hd hl ht⟩
    refine ⟨(π,U),?_⟩
    apply Subtype.ext
    have hy : (gramIntrinsicTaggedCorePort_original U.val.2.val).2≠0 := by
      have h := gramDirtyTargetLastLowerState_side X.val hf hd hl ht
      rw [h]
      decide
    change gramDirtyPrimitiveReadState (π,U)=X.val
    rw [gramDirtyPrimitiveReadState,ite_eq_right hy]
    exact gramDirtyTargetLast_reader_roundtrip X.val hf hd hl ht

/-- The two-orientation alphabet and actual lower state are a genuine
independent local family; source/target choice is computed from the state. -/
noncomputable def gramDirtyLastPrimitiveEquiv (n : ℕ) :
    (Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n) ≃ GramDirtyLongLastState n :=
  Equiv.ofBijective gramDirtyPrimitiveRead
    ⟨gramDirtyPrimitiveRead_injective n,gramDirtyPrimitiveRead_surjective n⟩

theorem gramDirtyLastPrimitiveEquiv_weight {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n) (d m : ℕ) :
    gramMinimalColorWeight (gramDirtyLastPrimitiveEquiv n u).val.1 d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight u.2.val.1 d m := by
  change gramMinimalColorWeight (gramDirtyPrimitiveReadState u).1 d m=_
  by_cases h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0
  · simpa only [gramDirtyPrimitiveReadState,ite_eq_left h] using
      (gramDirtyLastSourceStateReader_weight u.2.val u.2.property.2.1 u.2.property.2.2 u.1 d m)
  · simpa only [gramDirtyPrimitiveReadState,ite_eq_right h] using
      (gramDirtyLastStateReader_weight u.2.val u.2.property.2.1 u.2.property.2.2 u.1 d m)

theorem gramDirtyLastPrimitiveEquiv_deficit {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n) :
    gramDimensionDeficit (gramDirtyLastPrimitiveEquiv n u).val.1.1=
      gramDimensionDeficit u.2.val.1.1 := by
  change gramDimensionDeficit (gramDirtyPrimitiveReadState u).1.1=_
  by_cases h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0
  · simpa only [gramDirtyPrimitiveReadState,ite_eq_left h] using
      (gramDirtyLastSourceStateReader_deficit u.2.val u.2.property.2.1 u.2.property.2.2 u.1)
  · simpa only [gramDirtyPrimitiveReadState,ite_eq_right h] using
      (gramDirtyLastStateReader_deficit u.2.val u.2.property.2.1 u.2.property.2.2 u.1)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `primitive_label_equiv` -/

section

/-! # Every fixed external label of the genuine dirty primitive

The proved scalar equivalence and the actual source/target all-tag maps
lift to rooted label fibers over the same external Fin N. Every label is
transported, including duplicate attachment-tagged copies. No label
selector, cyclic address, or family reconstruction premise is added.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

namespace GramDirtyPrimitiveStateEq

noncomputable def tags {A : Type*} {m : ℕ}
    (P Q : GramActualTaggedLastRootConfiguration m) (h : P=Q)
    (E : A≃GramIntrinsicTaggedCorePort P.1.1) : A≃GramIntrinsicTaggedCorePort Q.1.1 :=
  E.trans (gramActualLastStateTagsOfEq P Q h)

theorem tags_root {A : Type*} {m : ℕ}
    (P Q : GramActualTaggedLastRootConfiguration m) (h : P=Q)
    (E : A≃GramIntrinsicTaggedCorePort P.1.1) (a : A) (hr : E a=P.2.val) :
    tags P Q h E a=Q.2.val :=
  (congrArg (gramActualLastStateTagsOfEq P Q h) hr).trans
    (gramActualLastStateTagsOfEq_root P Q h)

end GramDirtyPrimitiveStateEq

theorem gramDirtyLastPrimitive_source_state {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n)
    (h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0) :
    gramDirtyLastSourceStateReader u.2.val u.2.property.2.1 u.2.property.2.2 u.1=
      (gramDirtyLastPrimitiveEquiv n u).val := by
  change _=gramDirtyPrimitiveReadState u
  unfold gramDirtyPrimitiveReadState
  exact (ite_eq_left h).symm

theorem gramDirtyLastPrimitive_target_state {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n)
    (h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2≠0) :
    gramDirtyLastStateReader u.2.val u.2.property.2.1 u.2.property.2.2 u.1=
      (gramDirtyLastPrimitiveEquiv n u).val := by
  change _=gramDirtyPrimitiveReadState u
  unfold gramDirtyPrimitiveReadState
  exact (ite_eq_right h).symm

noncomputable def gramDirtyLastPrimitiveTags {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n) :
    GramIntrinsicTaggedCorePort u.2.val.1.1≃
      GramIntrinsicTaggedCorePort (gramDirtyLastPrimitiveEquiv n u).val.1.1 :=
  if h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0 then
    GramDirtyPrimitiveStateEq.tags _ _ (gramDirtyLastPrimitive_source_state u h)
      (gramDirtyLastSourceStateReaderTaggedPortEquiv u.2.val u.2.property.2.1 u.2.property.2.2 u.1)
  else GramDirtyPrimitiveStateEq.tags _ _ (gramDirtyLastPrimitive_target_state u h)
      (gramDirtyLastStateReaderTaggedPortEquiv u.2.val u.2.property.2.1 u.2.property.2.2 u.1)

theorem gramDirtyLastPrimitiveTags_root {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n) :
    gramDirtyLastPrimitiveTags u u.2.val.2.val=(gramDirtyLastPrimitiveEquiv n u).val.2.val := by
  by_cases h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0
  · simp only [gramDirtyLastPrimitiveTags,dite_eq_left h]
    exact GramDirtyPrimitiveStateEq.tags_root _ _ (gramDirtyLastPrimitive_source_state u h)
      _ _ (gramDirtyLastSourceStateReaderTaggedPortEquiv_root u.2.val
        u.2.property.2.1 u.2.property.2.2 u.1)
  · simp only [gramDirtyLastPrimitiveTags,dite_eq_right h]
    exact GramDirtyPrimitiveStateEq.tags_root _ _ (gramDirtyLastPrimitive_target_state u h)
      _ _ (gramDirtyLastStateReaderTaggedPortEquiv_root u.2.val
        u.2.property.2.1 u.2.property.2.2 u.1)

/-- This is a lift of the proved actual scalar family, not an assumed
reconstruction on independently supplied labeled outputs. -/
noncomputable def gramDirtyLastPrimitiveLabelsEquiv (n : ℕ) {N : ℕ} (i : Fin N) :
    (Σu : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n,
      NumericRootedLabels (GramIntrinsicTaggedCorePort u.2.val.1.1) i u.2.val.2.val) ≃
    (ΣX : GramDirtyLongLastState n,
      NumericRootedLabels (GramIntrinsicTaggedCorePort X.val.1.1) i X.val.2.val) :=
  numericRootedLabelSigmaEquiv i (gramDirtyLastPrimitiveEquiv n)
    (fun u=>GramIntrinsicTaggedCorePort u.2.val.1.1)
    (fun X=>GramIntrinsicTaggedCorePort X.val.1.1)
    (fun u=>u.2.val.2.val) (fun X=>X.val.2.val)
    (fun u=>gramDirtyLastPrimitiveTags u) (fun u=>gramDirtyLastPrimitiveTags_root u)

theorem gramDirtyLastPrimitiveLabelsEquiv_fst (n : ℕ) {N : ℕ} (i : Fin N)
    (u : Σa : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n,
      NumericRootedLabels (GramIntrinsicTaggedCorePort a.2.val.1.1) i a.2.val.2.val) :
    (gramDirtyLastPrimitiveLabelsEquiv n i u).1=gramDirtyLastPrimitiveEquiv n u.1 := rfl

theorem gramDirtyLastPrimitiveLabelsEquiv_label (n : ℕ) {N : ℕ} (i : Fin N)
    (u : Σa : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n,
      NumericRootedLabels (GramIntrinsicTaggedCorePort a.2.val.1.1) i a.2.val.2.val)
    (j : Fin N) :
    (gramDirtyLastPrimitiveLabelsEquiv n i u).2.val j=
      gramDirtyLastPrimitiveTags u.1 (u.2.val j) := rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `primitive_metadata` -/

section

/-! # Computed true metadata of the independent dirty primitive

The actual side of the retained root chooses the already proved source
or target map. Every tag and true physical component is transported by
that same choice. The actual active component gains two physical edges,
its base is preserved and its units increase by one.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

namespace GramDirtyPrimitiveStateEq

noncomputable def segments {B : Type*} {m : ℕ}
    (P Q : GramActualTaggedLastRootConfiguration m) (h : P=Q)
    (F : B≃GramIntrinsicCoreSegmentClass P.1.1) : B≃GramIntrinsicCoreSegmentClass Q.1.1 :=
  F.trans (GramDirtyPatternEq.segmentEquiv
    (congrArg (fun Z : GramActualTaggedLastRootConfiguration m=>Z.1.1) h))

theorem tags_segment {k m : ℕ} (p : GramWickPattern k)
    (P Q : GramActualTaggedLastRootConfiguration m) (h : P=Q)
    (E : GramIntrinsicTaggedCorePort p≃GramIntrinsicTaggedCorePort P.1.1)
    (F : GramIntrinsicCoreSegmentClass p≃GramIntrinsicCoreSegmentClass P.1.1)
    (hs : ∀z,gramIntrinsicTaggedCorePortSegment P.1.1 (E z)=F (gramIntrinsicTaggedCorePortSegment p z))
    (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePortSegment Q.1.1 (tags P Q h E z)=
      segments P Q h F (gramIntrinsicTaggedCorePortSegment p z) := by
  cases h
  exact hs z

theorem tags_dirty_iff {k m : ℕ} (p : GramWickPattern k)
    (P Q : GramActualTaggedLastRootConfiguration m) (h : P=Q)
    (E : GramIntrinsicTaggedCorePort p≃GramIntrinsicTaggedCorePort P.1.1)
    (hs : ∀z,(gramIntrinsicTaggedCorePort_original (E z)).1∈gramIntrinsicDirtyOriginalEdges P.1.1 ↔
      (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges p)
    (z : GramIntrinsicTaggedCorePort p) :
    (gramIntrinsicTaggedCorePort_original (tags P Q h E z)).1∈gramIntrinsicDirtyOriginalEdges Q.1.1 ↔
      (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges p := by
  cases h
  exact hs z

theorem segments_card {B : Type*} {m : ℕ}
    (P Q : GramActualTaggedLastRootConfiguration m) (h : P=Q)
    (F : B≃GramIntrinsicCoreSegmentClass P.1.1) (C : B) (r : ℕ)
    (hs : Nat.card (GramIntrinsicSegmentPhysicalEdge P.1.1 (F C))=r) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge Q.1.1 (segments P Q h F C))=r := by
  cases h
  exact hs

theorem segments_dirty_iff {B : Type*} {m : ℕ}
    (P Q : GramActualTaggedLastRootConfiguration m) (h : P=Q)
    (F : B≃GramIntrinsicCoreSegmentClass P.1.1) (C : B) (b : Prop)
    (hs : gramIntrinsicSegmentIsDirty P.1.1 P.1.2.val (F C)↔b) :
    gramIntrinsicSegmentIsDirty Q.1.1 Q.1.2.val (segments P Q h F C)↔b := by
  cases h
  exact hs

end GramDirtyPrimitiveStateEq

noncomputable def gramDirtyLastPrimitiveSegments {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n) :
    GramIntrinsicCoreSegmentClass u.2.val.1.1≃
      GramIntrinsicCoreSegmentClass (gramDirtyLastPrimitiveEquiv n u).val.1.1 :=
  if h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0 then
    GramDirtyPrimitiveStateEq.segments _ _ (gramDirtyLastPrimitive_source_state u h)
      (gramDirtyLastSourceStateReaderSegmentEquiv u.2.val u.2.property.2.1 u.2.property.2.2 u.1)
  else GramDirtyPrimitiveStateEq.segments _ _ (gramDirtyLastPrimitive_target_state u h)
      (gramDirtyLastStateReaderSegmentEquiv u.2.val u.2.property.2.1 u.2.property.2.2 u.1)

theorem gramDirtyLastPrimitiveTags_segment {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n)
    (w : GramIntrinsicTaggedCorePort u.2.val.1.1) :
    gramIntrinsicTaggedCorePortSegment (gramDirtyLastPrimitiveEquiv n u).val.1.1
        (gramDirtyLastPrimitiveTags u w)=
      gramDirtyLastPrimitiveSegments u (gramIntrinsicTaggedCorePortSegment u.2.val.1.1 w) := by
  by_cases h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0
  · simp only [gramDirtyLastPrimitiveTags,gramDirtyLastPrimitiveSegments,dite_eq_left h]
    exact GramDirtyPrimitiveStateEq.tags_segment u.2.val.1.1 _ _ (gramDirtyLastPrimitive_source_state u h)
      _ _
      (gramDirtyLastSourceStateReaderTaggedPortEquiv_segment u.2.val u.2.property.2.1 u.2.property.2.2 u.1) w
  · simp only [gramDirtyLastPrimitiveTags,gramDirtyLastPrimitiveSegments,dite_eq_right h]
    exact GramDirtyPrimitiveStateEq.tags_segment u.2.val.1.1 _ _ (gramDirtyLastPrimitive_target_state u h)
      _ _
      (gramDirtyLastStateReaderTaggedPortEquiv_segment u.2.val u.2.property.2.1 u.2.property.2.2 u.1) w

theorem gramDirtyLastPrimitiveTags_dirty_iff {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n)
    (w : GramIntrinsicTaggedCorePort u.2.val.1.1) :
    (gramIntrinsicTaggedCorePort_original (gramDirtyLastPrimitiveTags u w)).1∈
        gramIntrinsicDirtyOriginalEdges (gramDirtyLastPrimitiveEquiv n u).val.1.1 ↔
      (gramIntrinsicTaggedCorePort_original w).1∈gramIntrinsicDirtyOriginalEdges u.2.val.1.1 := by
  by_cases h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0
  · simp only [gramDirtyLastPrimitiveTags,dite_eq_left h]
    exact GramDirtyPrimitiveStateEq.tags_dirty_iff u.2.val.1.1 _ _ (gramDirtyLastPrimitive_source_state u h)
      _
      (gramDirtyLastSourceStateReaderTaggedPortEquiv_dirty_iff u.2.val u.2.property.2.1 u.2.property.2.2 u.1) w
  · simp only [gramDirtyLastPrimitiveTags,dite_eq_right h]
    exact GramDirtyPrimitiveStateEq.tags_dirty_iff u.2.val.1.1 _ _ (gramDirtyLastPrimitive_target_state u h)
      _
      (gramDirtyLastStateReaderTaggedPortEquiv_dirty_iff u.2.val u.2.property.2.1 u.2.property.2.2 u.1) w

theorem gramDirtyLastPrimitiveSegmentPhysicalEdge_card {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n)
    (C : GramIntrinsicCoreSegmentClass u.2.val.1.1) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge (gramDirtyLastPrimitiveEquiv n u).val.1.1
        (gramDirtyLastPrimitiveSegments u C))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge u.2.val.1.1 C)+
        if C=gramIntrinsicTaggedCorePortSegment u.2.val.1.1 u.2.val.2.val then 2 else 0 := by
  by_cases h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0
  · simp only [gramDirtyLastPrimitiveSegments,dite_eq_left h]
    exact GramDirtyPrimitiveStateEq.segments_card _ _ (gramDirtyLastPrimitive_source_state u h)
      _ C _
      (gramDirtyLastSourceStateReaderSegmentPhysicalEdge_card u.2.val u.2.property.2.1 u.2.property.2.2 u.1 C)
  · simp only [gramDirtyLastPrimitiveSegments,dite_eq_right h]
    exact GramDirtyPrimitiveStateEq.segments_card _ _ (gramDirtyLastPrimitive_target_state u h)
      _ C _
      (gramDirtyLastStateReaderSegmentPhysicalEdge_card u.2.val u.2.property.2.1 u.2.property.2.2 u.1 C)

theorem gramDirtyLastPrimitiveSegmentIsDirty_iff {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n)
    (C : GramIntrinsicCoreSegmentClass u.2.val.1.1) :
    gramIntrinsicSegmentIsDirty (gramDirtyLastPrimitiveEquiv n u).val.1.1
        (gramDirtyLastPrimitiveEquiv n u).val.1.2.val (gramDirtyLastPrimitiveSegments u C) ↔
      gramIntrinsicSegmentIsDirty u.2.val.1.1 u.2.val.1.2.val C := by
  by_cases h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0
  · simp only [gramDirtyLastPrimitiveSegments,dite_eq_left h]
    exact GramDirtyPrimitiveStateEq.segments_dirty_iff _ _ (gramDirtyLastPrimitive_source_state u h)
      _ C _
      (gramDirtyLastSourceStateReaderSegmentIsDirty_iff u.2.val u.2.property.2.1 u.2.property.2.2 u.1 C)
  · simp only [gramDirtyLastPrimitiveSegments,dite_eq_right h]
    exact GramDirtyPrimitiveStateEq.segments_dirty_iff _ _ (gramDirtyLastPrimitive_target_state u h)
      _ C _
      (gramDirtyLastStateReaderSegmentIsDirty_iff u.2.val u.2.property.2.1 u.2.property.2.2 u.1 C)

theorem gramDirtyLastPrimitiveSegmentStripLength_other {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n)
    (C : GramIntrinsicCoreSegmentClass u.2.val.1.1)
    (hC : C≠gramIntrinsicTaggedCorePortSegment u.2.val.1.1 u.2.val.2.val) :
    gramIntrinsicSegmentStripLength (gramDirtyLastPrimitiveEquiv n u).val.1.1
        (gramDirtyLastPrimitiveSegments u C)=
      gramIntrinsicSegmentStripLength u.2.val.1.1 C := by
  apply GramCanonicalStripLength.decode_injective
  rw [gramIntrinsicSegmentStripLength_decode,gramIntrinsicSegmentStripLength_decode,
    gramDirtyLastPrimitiveSegmentPhysicalEdge_card,ite_eq_right hC,Nat.add_zero]

theorem gramDirtyLastPrimitiveSegmentStripLength_selected {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n) :
    (gramIntrinsicSegmentStripLength (gramDirtyLastPrimitiveEquiv n u).val.1.1
      (gramDirtyLastPrimitiveSegments u
        (gramIntrinsicTaggedCorePortSegment u.2.val.1.1 u.2.val.2.val))).base=
        (gramIntrinsicSegmentStripLength u.2.val.1.1
          (gramIntrinsicTaggedCorePortSegment u.2.val.1.1 u.2.val.2.val)).base ∧
    (gramIntrinsicSegmentStripLength (gramDirtyLastPrimitiveEquiv n u).val.1.1
      (gramDirtyLastPrimitiveSegments u
        (gramIntrinsicTaggedCorePortSegment u.2.val.1.1 u.2.val.2.val))).units=
        (gramIntrinsicSegmentStripLength u.2.val.1.1
          (gramIntrinsicTaggedCorePortSegment u.2.val.1.1 u.2.val.2.val)).units+1 := by
  let C := gramIntrinsicTaggedCorePortSegment u.2.val.1.1 u.2.val.2.val
  have hcard := gramDirtyLastPrimitiveSegmentPhysicalEdge_card u C
  rw [ite_eq_left rfl] at hcard
  have hn : gramIntrinsicSegmentStripLength (gramDirtyLastPrimitiveEquiv n u).val.1.1
      (gramDirtyLastPrimitiveSegments u C)=
      gramCanonicalStripLengthOf (Nat.card (GramIntrinsicSegmentPhysicalEdge u.2.val.1.1 C)+2)
        (by omega) := by
    apply GramCanonicalStripLength.decode_injective
    rw [gramIntrinsicSegmentStripLength_decode,gramCanonicalStripLengthOf_decode]
    exact hcard
  rw [hn]
  exact gramCanonicalStripLengthOf_add_two _
    (gramIntrinsicSegmentPhysicalEdge_card_pos u.2.val.1.1 C) u.2.property.2.2


theorem gramDirtyLastPrimitiveTag_normalForm_other {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n)
    (w : GramIntrinsicTaggedCorePort u.2.val.1.1)
    (hC : gramIntrinsicTaggedCorePortSegment u.2.val.1.1 u.2.val.2.val≠
      gramIntrinsicTaggedCorePortSegment u.2.val.1.1 w) :
    gramIntrinsicSegmentStripLength (gramDirtyLastPrimitiveEquiv n u).val.1.1
        (gramIntrinsicTaggedCorePortSegment (gramDirtyLastPrimitiveEquiv n u).val.1.1
          (gramDirtyLastPrimitiveTags u w))=
      gramIntrinsicSegmentStripLength u.2.val.1.1
        (gramIntrinsicTaggedCorePortSegment u.2.val.1.1 w) := by
  rw [gramDirtyLastPrimitiveTags_segment]
  exact gramDirtyLastPrimitiveSegmentStripLength_other u _ (Ne.symm hC)

theorem gramDirtyLastPrimitiveTag_normalForm_selected {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n)
    (w : GramIntrinsicTaggedCorePort u.2.val.1.1)
    (hC : gramIntrinsicTaggedCorePortSegment u.2.val.1.1 u.2.val.2.val=
      gramIntrinsicTaggedCorePortSegment u.2.val.1.1 w) :
    (gramIntrinsicSegmentStripLength (gramDirtyLastPrimitiveEquiv n u).val.1.1
        (gramIntrinsicTaggedCorePortSegment (gramDirtyLastPrimitiveEquiv n u).val.1.1
          (gramDirtyLastPrimitiveTags u w))).base=
      (gramIntrinsicSegmentStripLength u.2.val.1.1
        (gramIntrinsicTaggedCorePortSegment u.2.val.1.1 w)).base ∧
    (gramIntrinsicSegmentStripLength (gramDirtyLastPrimitiveEquiv n u).val.1.1
        (gramIntrinsicTaggedCorePortSegment (gramDirtyLastPrimitiveEquiv n u).val.1.1
          (gramDirtyLastPrimitiveTags u w))).units=
      (gramIntrinsicSegmentStripLength u.2.val.1.1
        (gramIntrinsicTaggedCorePortSegment u.2.val.1.1 w)).units+1 := by
  rw [gramDirtyLastPrimitiveTags_segment,←hC]
  exact gramDirtyLastPrimitiveSegmentStripLength_selected u

end EllipsoidFitting.Graph.CompressedLiftGram

end
