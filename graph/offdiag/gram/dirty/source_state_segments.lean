import graph.offdiag.gram.actual.strip_source_counts
import graph.offdiag.gram.dirty.last_state_segments
import graph.offdiag.gram.numeric.labeled
import graph.offdiag.gram.last.short_terminal_equiv
import graph.offdiag.gram.numeric.strip_state

/-!
# Source state segments

This module collects the following parts, each in its own section:

- `last_reader_source_counts`: Actual original counts of both dirty reader directions
- `source_state_segments`: Source dirty reader: all actual tags and true segment metadata
-/

/-! ## `last_reader_source_counts` -/

section

/-! # Actual original counts of both dirty reader directions

The fresh original source is dirty. The fixed reflection and computed
root rotations preserve literal coverage, so both real dirty primitives
retain covered count and add exactly one dirty original edge.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section Canonical
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
  (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
    Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
  (π : Equiv.Perm (Fin 2))
  (hz : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n)
local notation "Q" => gramFreshInsertedPattern p W π
local notation "T" => gramFreshDirtyTaggedCorePortEquiv p W π hd hne
local notation "j" => Prod.fst (gramIntrinsicTaggedCorePort_original (T z))
local notation "r" => gramSingletonRotation j

 theorem gramCanonicalDirtyLastReader_covered_card :
    (gramIntrinsicCoveredEdges (gramCanonicalDirtyLastReader p W z hd hne π hz).1.1).card=
      (gramIntrinsicCoveredEdges (gramMinimalPattern W)).card:=by
  change (gramIntrinsicCoveredEdges ((Q).cyclicReindex r)).card=_
  rw [gramIntrinsicCoveredEdges_card_cyclic Q r (gramSingletonRotation_next j),
    gramFreshDirtyCoveredEdges_card p W π hd]

 theorem gramCanonicalDirtyLastReader_dirty_card :
    (gramIntrinsicDirtyOriginalEdges (gramCanonicalDirtyLastReader p W z hd hne π hz).1.1).card=
      (gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)).card+1:=by
  change (gramIntrinsicDirtyOriginalEdges ((Q).cyclicReindex r)).card=_
  rw [gramIntrinsicDirtyOriginalEdges_card_cyclic Q r (gramSingletonRotation_next j),
    gramFreshDirtyOriginalEdges_card p W π hd]
end Canonical

section Actual
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration n)
  (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
  (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
  (π : Equiv.Perm (Fin 2))

 theorem gramDirtyLastStateReader_covered_card :
    (gramIntrinsicCoveredEdges (gramDirtyLastStateReader X hd hl π).1.1).card=
      (gramIntrinsicCoveredEdges X.1.1).card:=
  (gramCanonicalDirtyLastReader_covered_card X.1.1 X.1.2.val
    (gramDirtyLastStateCanonicalRoot X) (gramDirtyLastStateCanonicalRoot_dirty X hd)
    (gramDirtyLastState_nonloop X hd hl) π (gramDirtyLastStateCanonicalRoot_last X)).trans
      (congrArg (fun p : GramWickPattern (n+1)=>(gramIntrinsicCoveredEdges p).card) X.1.2.property)

 theorem gramDirtyLastStateReader_dirty_card :
    (gramIntrinsicDirtyOriginalEdges (gramDirtyLastStateReader X hd hl π).1.1).card=
      (gramIntrinsicDirtyOriginalEdges X.1.1).card+1:=
  (gramCanonicalDirtyLastReader_dirty_card X.1.1 X.1.2.val
    (gramDirtyLastStateCanonicalRoot X) (gramDirtyLastStateCanonicalRoot_dirty X hd)
    (gramDirtyLastState_nonloop X hd hl) π (gramDirtyLastStateCanonicalRoot_last X)).trans
      (congrArg (fun p : GramWickPattern (n+1)=>(gramIntrinsicDirtyOriginalEdges p).card+1) X.1.2.property)
end Actual

 theorem gramActualTaggedLastSideReflection_covered_card (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    (gramIntrinsicCoveredEdges (gramActualTaggedLastSideReflection n X).1.1).card=
      (gramIntrinsicCoveredEdges X.1.1).card:=by
  change (gramIntrinsicCoveredEdges (X.1.1.reflected.cyclicReindex (finCycle (Fin.last n)).symm)).card=_
  rw [gramIntrinsicCoveredEdges_card_cyclic _ _
    (gramReindex_symm_next _ (finCycle_nextIndex (Fin.last n))),gramIntrinsicCoveredEdges_card_reflected]

 theorem gramActualTaggedLastSideReflection_symm_covered_card (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    (gramIntrinsicCoveredEdges ((gramActualTaggedLastSideReflection n).symm X).1.1).card=
      (gramIntrinsicCoveredEdges X.1.1).card:=by
  have h:=gramActualTaggedLastSideReflection_covered_card n ((gramActualTaggedLastSideReflection n).symm X)
  rw [(gramActualTaggedLastSideReflection n).apply_symm_apply X] at h
  exact h.symm

 theorem gramDirtyLastSourceStateReader_covered_card {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
    (π : Equiv.Perm (Fin 2)) :
    (gramIntrinsicCoveredEdges (gramDirtyLastSourceStateReader X hd hl π).1.1).card=
      (gramIntrinsicCoveredEdges X.1.1).card:=by
  unfold gramDirtyLastSourceStateReader
  rw [gramActualTaggedLastSideReflection_symm_covered_card,gramDirtyLastStateReader_covered_card,
    gramActualTaggedLastSideReflection_covered_card]

 theorem gramDirtyLastSourceStateReader_dirty_card {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
    (π : Equiv.Perm (Fin 2)) :
    (gramIntrinsicDirtyOriginalEdges (gramDirtyLastSourceStateReader X hd hl π).1.1).card=
      (gramIntrinsicDirtyOriginalEdges X.1.1).card+1:=by
  have h:=gramDirtyLastSourceStateReader_covered_card X hd hl π
  have hn:=gramIntrinsicDirtyOriginalEdges_card_add_covered (gramDirtyLastSourceStateReader X hd hl π).1.1
  have ho:=gramIntrinsicDirtyOriginalEdges_card_add_covered X.1.1
  omega

 theorem gramNumericLabeledNormalize_covered_card {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) :
    (gramIntrinsicCoveredEdges (gramNumericLabeledNormalize X i).val.1.1).card=
      (gramIntrinsicCoveredEdges X.1.1).card:=
  gramIntrinsicCoveredEdges_card_cyclic _ _ (gramActualLastRotation_next _)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_state_segments` -/

section

/-! # Source dirty reader: all actual tags and true segment metadata

The full source map is the computed reflection conjugate of the target
map. Its real active physical fiber gains two, all other fibers remain
unchanged, and every true clean/dirty kind and numeric base is recovered
from the actual word. No independently supplied mask or label is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private noncomputable def inverseReflectionTagsTo {m : ℕ}
    (A B : GramActualTaggedLastRootConfiguration m)
    (h : (gramActualTaggedLastSideReflection m).symm A=B) :
    GramIntrinsicTaggedCorePort A.1.1≃GramIntrinsicTaggedCorePort B.1.1 :=
  (gramActualTaggedLastSideReflectionInverseTags A).trans
    (gramActualLastStateTagsOfEq ((gramActualTaggedLastSideReflection m).symm A) B h)

private theorem inverseReflectionTagsTo_root {m : ℕ}
    (A B : GramActualTaggedLastRootConfiguration m)
    (h : (gramActualTaggedLastSideReflection m).symm A=B) :
    inverseReflectionTagsTo A B h A.2.val=B.2.val := by
  unfold inverseReflectionTagsTo
  simp only [Equiv.trans_apply]
  rw [gramActualTaggedLastSideReflectionInverseTags_root A]
  exact gramActualLastStateTagsOfEq_root _ B h

private theorem fourEquiv_root {A B C D E : Type*}
    (f : A≃B) (g : B≃C) (h : C≃D) (j : D≃E)
    (a : A) (b : B) (c : C) (d : D) (e : E)
    (hf : f a=b) (hg : g b=c) (hh : h c=d) (hj : j d=e) :
    j (h (g (f a)))=e := by
  rw [hf,hg,hh,hj]

private theorem fourEquiv_predicate {A B C D E : Type*}
    (f : A≃B) (g : B≃C) (h : C≃D) (j : D≃E)
    (PA : A→ Prop) (PB : B→ Prop) (PC : C→ Prop) (PD : D→ Prop) (PE : E→ Prop)
    (hf : ∀a,PB (f a)↔PA a) (hg : ∀b,PC (g b)↔PB b)
    (hh : ∀c,PD (h c)↔PC c) (hj : ∀d,PE (j d)↔PD d) (a : A) :
    PE (j (h (g (f a))))↔PA a :=
  (hj _).trans ((hh _).trans ((hg _).trans (hf _)))

private theorem fourEquiv_natural
    {A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 : Type*}
    (t0 : A0≃A1) (t1 : A1≃A2) (t2 : A2≃A3) (t3 : A3≃A4)
    (s0 : B0≃B1) (s1 : B1≃B2) (s2 : B2≃B3) (s3 : B3≃B4)
    (p0 : A0→ B0) (p1 : A1→ B1) (p2 : A2→ B2) (p3 : A3→ B3) (p4 : A4→ B4)
    (h0 : ∀a,p1 (t0 a)=s0 (p0 a)) (h1 : ∀a,p2 (t1 a)=s1 (p1 a))
    (h2 : ∀a,p3 (t2 a)=s2 (p2 a)) (h3 : ∀a,p4 (t3 a)=s3 (p3 a))
    (a : A0) : p4 (t3 (t2 (t1 (t0 a))))=s3 (s2 (s1 (s0 (p0 a)))) := by
  rw [h3,h2,h1,h0]

section
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration n)
  (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
  (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
  (π : Equiv.Perm (Fin 2))
local notation "FX" => gramActualTaggedLastSideReflection n X
local notation "hdF" => Iff.mpr (gramActualTaggedLastSideReflection_dirty n X) hd
local notation "hlF" => gramDirtyLastSourceState_reflected_long X hl
local notation "Y" => gramDirtyLastStateReader FX hdF hlF π
local notation "Z" => gramDirtyLastSourceStateReader X hd hl π
local notation "TF" => gramActualTaggedLastSideReflectionTags X
local notation "SF" => gramActualTaggedLastSideReflectionSegments X
local notation "TD" => gramDirtyLastStateReaderTaggedPortEquiv FX hdF hlF π
local notation "SD" => gramDirtyLastStateReaderSegmentEquiv FX hdF hlF π
local notation "TI" => gramActualTaggedLastSideReflectionInverseTags Y
local notation "SI" => gramActualTaggedLastSideReflectionInverseSegments Y

/-- The reader is this actual reflected state; an explicit equality
cast keeps dependent tags opaque when using this definitional identity. -/
theorem gramDirtyLastSourceStateReader_reflected_eq :
    (gramActualTaggedLastSideReflection (n+1)).symm Y=Z := by
  unfold gramDirtyLastSourceStateReader
  rfl

local notation "Z0" => Equiv.symm (gramActualTaggedLastSideReflection (n+1)) Y
local notation "hZ" => gramDirtyLastSourceStateReader_reflected_eq X hd hl π
local notation "hpZ" => congrArg
  (fun A : GramActualTaggedLastRootConfiguration (n+1)=>Sigma.fst (Sigma.fst A)) hZ
local notation "TC" => gramActualLastStateTagsOfEq Z0 Z hZ
local notation "SC" => GramDirtyPatternEq.segmentEquiv hpZ

noncomputable def gramDirtyLastSourceStateReaderTaggedPortEquiv :
    GramIntrinsicTaggedCorePort X.1.1≃GramIntrinsicTaggedCorePort (Z).1.1 :=
  (TF).trans ((TD).trans (@inverseReflectionTagsTo (n+1) Y Z hZ))

theorem gramDirtyLastSourceStateReaderTaggedPortEquiv_root :
    gramDirtyLastSourceStateReaderTaggedPortEquiv X hd hl π X.2.val=(Z).2.val := by
  unfold gramDirtyLastSourceStateReaderTaggedPortEquiv
  simp only [Equiv.trans_apply]
  have hr : TD (TF X.2.val)=(Y).2.val :=
    (congrArg TD (gramActualTaggedLastSideReflectionTags_root X)).trans
      (gramDirtyLastStateReaderTaggedPortEquiv_root FX hdF hlF π)
  exact (congrArg (@inverseReflectionTagsTo (n+1) Y Z hZ) hr).trans
    (@inverseReflectionTagsTo_root (n+1) Y Z hZ)

theorem gramDirtyLastSourceStateReaderTaggedPortEquiv_side
    (w : GramIntrinsicTaggedCorePort X.1.1) :
    (gramIntrinsicTaggedCorePort_original (gramDirtyLastSourceStateReaderTaggedPortEquiv X hd hl π w)).2=
      (gramIntrinsicTaggedCorePort_original w).2 := by
  calc
    _=(gramIntrinsicTaggedCorePort_original (TI (TD (TF w)))).2 :=
      congrArg Prod.snd (gramActualLastStateTagsOfEq_original Z0 Z hZ (TI (TD (TF w))))
    _=Fin.rev (gramIntrinsicTaggedCorePort_original (TD (TF w))).2 :=
      gramActualTaggedLastSideReflectionInverseTags_side Y (TD (TF w))
    _=Fin.rev (gramIntrinsicTaggedCorePort_original (TF w)).2 :=
      congrArg (Fin.rev : Fin 2→ Fin 2) (gramDirtyLastStateReaderTaggedPortEquiv_side FX hdF hlF π (TF w))
    _=_ := by rw [gramActualTaggedLastSideReflectionTags_side,Fin.rev_rev]

theorem gramDirtyLastSourceStateReaderTaggedPortEquiv_kind
    (w : GramIntrinsicTaggedCorePort X.1.1) :
    gramIntrinsicTaggedCorePortKind (gramDirtyLastSourceStateReaderTaggedPortEquiv X hd hl π w)=
      gramIntrinsicTaggedCorePortKind w := by
  calc
    _=gramIntrinsicTaggedCorePortKind (TI (TD (TF w))) :=
      gramActualLastStateTagsOfEq_kind Z0 Z hZ (TI (TD (TF w)))
    _=gramIntrinsicTaggedCorePortKind (TD (TF w)) :=
      gramActualTaggedLastSideReflectionInverseTags_kind Y (TD (TF w))
    _=gramIntrinsicTaggedCorePortKind (TF w) :=
      gramDirtyLastStateReaderTaggedPortEquiv_kind FX hdF hlF π (TF w)
    _=_ := gramActualTaggedLastSideReflectionTags_kind X w

theorem gramDirtyLastSourceStateReaderTaggedPortEquiv_dirty_iff
    (w : GramIntrinsicTaggedCorePort X.1.1) :
    (gramIntrinsicTaggedCorePort_original (gramDirtyLastSourceStateReaderTaggedPortEquiv X hd hl π w)).1∈
        gramIntrinsicDirtyOriginalEdges (Z).1.1 ↔
      (gramIntrinsicTaggedCorePort_original w).1∈gramIntrinsicDirtyOriginalEdges X.1.1 := by
  exact fourEquiv_predicate TF TD TI TC
    (fun a=>(gramIntrinsicTaggedCorePort_original a).1∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (fun a=>(gramIntrinsicTaggedCorePort_original a).1∈gramIntrinsicDirtyOriginalEdges (FX).1.1)
    (fun a=>(gramIntrinsicTaggedCorePort_original a).1∈gramIntrinsicDirtyOriginalEdges (Y).1.1)
    (fun a=>(gramIntrinsicTaggedCorePort_original a).1∈gramIntrinsicDirtyOriginalEdges (Z0).1.1)
    (fun a=>(gramIntrinsicTaggedCorePort_original a).1∈gramIntrinsicDirtyOriginalEdges (Z).1.1)
    (gramActualTaggedLastSideReflectionTags_dirty_iff X)
    (gramDirtyLastStateReaderTaggedPortEquiv_dirty_iff FX hdF hlF π)
    (gramActualTaggedLastSideReflectionInverseTags_dirty_iff Y)
    (GramDirtyPatternEq.tagged_dirty_iff hpZ) w

theorem gramDirtyLastSourceStateReader_dirty :
    Fin.last (n+1)∈gramIntrinsicDirtyOriginalEdges (Z).1.1 := by
  have hi : (gramIntrinsicTaggedCorePort_original X.2.val).1∈gramIntrinsicDirtyOriginalEdges X.1.1 := by
    rw [X.2.property]
    exact hd
  have h := (gramDirtyLastSourceStateReaderTaggedPortEquiv_dirty_iff X hd hl π X.2.val).mpr hi
  rw [gramDirtyLastSourceStateReaderTaggedPortEquiv_root,(Z).2.property] at h
  exact h

noncomputable def gramDirtyLastSourceStateReaderSegmentEquiv :
    GramIntrinsicCoreSegmentClass X.1.1≃GramIntrinsicCoreSegmentClass (Z).1.1 :=
  (SF).trans ((SD).trans ((SI).trans SC))

theorem gramDirtyLastSourceStateReaderTaggedPortEquiv_segment
    (w : GramIntrinsicTaggedCorePort X.1.1) :
    gramIntrinsicTaggedCorePortSegment (Z).1.1 (gramDirtyLastSourceStateReaderTaggedPortEquiv X hd hl π w)=
      gramDirtyLastSourceStateReaderSegmentEquiv X hd hl π (gramIntrinsicTaggedCorePortSegment X.1.1 w) := by
  exact fourEquiv_natural TF TD TI TC SF SD SI SC
    (gramIntrinsicTaggedCorePortSegment X.1.1) (gramIntrinsicTaggedCorePortSegment (FX).1.1)
    (gramIntrinsicTaggedCorePortSegment (Y).1.1) (gramIntrinsicTaggedCorePortSegment (Z0).1.1)
    (gramIntrinsicTaggedCorePortSegment (Z).1.1)
    (gramActualTaggedLastSideReflectionTags_segment X)
    (gramDirtyLastStateReaderTaggedPortEquiv_segment FX hdF hlF π)
    (gramActualTaggedLastSideReflectionInverseTags_segment Y)
    (fun a=>(GramDirtyPatternEq.segmentEquiv_tag hpZ a).symm) w

theorem gramDirtyLastSourceStateReaderSegmentPhysicalEdge_card (C : GramIntrinsicCoreSegmentClass X.1.1) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge (Z).1.1
        (gramDirtyLastSourceStateReaderSegmentEquiv X hd hl π C))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1 C)+
        if C=gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val then 2 else 0 := by
  have hi := gramActualTaggedLastSideReflectionInverseSegments_card Y (SD (SF C))
  have hd0 := gramDirtyLastStateReaderSegmentPhysicalEdge_card FX hdF hlF π (SF C)
  have hr : SF (gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val)=
      gramIntrinsicTaggedCorePortSegment (FX).1.1 (FX).2.val :=
    (gramActualTaggedLastSideReflectionTags_segment X X.2.val).symm.trans
      (congrArg (gramIntrinsicTaggedCorePortSegment (FX).1.1)
        (gramActualTaggedLastSideReflectionTags_root X))
  have hiff : SF C=gramIntrinsicTaggedCorePortSegment (FX).1.1 (FX).2.val ↔
      C=gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val := by
    rw [←hr]
    exact (SF).injective.eq_iff
  rw [gramActualTaggedLastSideReflectionSegments_card X C] at hd0
  have hh : Nat.card (GramIntrinsicSegmentPhysicalEdge (Y).1.1 (SD (SF C)))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1 C)+
        if C=gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val then 2 else 0 := by
    simpa only [hiff] using hd0
  exact (GramDirtyPatternEq.segmentPhysicalEdge_card hpZ (SI (SD (SF C)))).trans
    (hi.trans hh)

theorem gramDirtyLastSourceStateReaderSegmentStripLength_other (C : GramIntrinsicCoreSegmentClass X.1.1)
    (hC : C≠gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val) :
    gramIntrinsicSegmentStripLength (Z).1.1 (gramDirtyLastSourceStateReaderSegmentEquiv X hd hl π C)=
      gramIntrinsicSegmentStripLength X.1.1 C := by
  apply GramCanonicalStripLength.decode_injective
  rw [gramIntrinsicSegmentStripLength_decode,gramIntrinsicSegmentStripLength_decode,
    gramDirtyLastSourceStateReaderSegmentPhysicalEdge_card,ite_eq_right hC,Nat.add_zero]

theorem gramDirtyLastSourceStateReaderSegmentStripLength_selected :
    (gramIntrinsicSegmentStripLength (Z).1.1
        (gramDirtyLastSourceStateReaderSegmentEquiv X hd hl π
          (gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val))).base=
        (gramIntrinsicSegmentStripLength X.1.1 (gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val)).base ∧
      (gramIntrinsicSegmentStripLength (Z).1.1
        (gramDirtyLastSourceStateReaderSegmentEquiv X hd hl π
          (gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val))).units=
        (gramIntrinsicSegmentStripLength X.1.1 (gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val)).units+1 := by
  let C := gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val
  have hcard := gramDirtyLastSourceStateReaderSegmentPhysicalEdge_card X hd hl π C
  rw [ite_eq_left rfl] at hcard
  have hn : gramIntrinsicSegmentStripLength (Z).1.1 (gramDirtyLastSourceStateReaderSegmentEquiv X hd hl π C)=
      gramCanonicalStripLengthOf (Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1 C)+2) (by omega) := by
    apply GramCanonicalStripLength.decode_injective
    rw [gramIntrinsicSegmentStripLength_decode,gramCanonicalStripLengthOf_decode]
    exact hcard
  rw [hn]
  exact gramCanonicalStripLengthOf_add_two _
    (gramIntrinsicSegmentPhysicalEdge_card_pos X.1.1 C) hl

theorem gramDirtyLastSourceStateReaderSegmentIsDirty_iff (C : GramIntrinsicCoreSegmentClass X.1.1) :
    gramIntrinsicSegmentIsDirty (Z).1.1 (Z).1.2.val (gramDirtyLastSourceStateReaderSegmentEquiv X hd hl π C) ↔
      gramIntrinsicSegmentIsDirty X.1.1 X.1.2.val C := by
  have hA : (gramIntrinsicCoreAttachments X.1.1).Nonempty :=
    ⟨X.2.val.1.val,X.2.val.1.property⟩
  exact gramIntrinsicSegmentKind_transport_of_tagged X.1.1 (Z).1.1 X.1.2.val (Z).1.2.val
    (by omega) hA (gramDirtyLastSourceStateReaderTaggedPortEquiv X hd hl π)
    (gramDirtyLastSourceStateReaderSegmentEquiv X hd hl π)
    (fun w=>gramDirtyLastSourceStateReaderTaggedPortEquiv_segment X hd hl π w)
    (fun w=>gramDirtyLastSourceStateReaderTaggedPortEquiv_dirty_iff X hd hl π w) C

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
