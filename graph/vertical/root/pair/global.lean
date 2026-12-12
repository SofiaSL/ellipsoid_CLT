import graph.vertical.root.pair.intrinsic.global_extension_maps
import graph.vertical.root.pair.source.marker
import graph.vertical.root.pair.intrinsic.terminal_global_witness
import graph.vertical.root.pair.clean.source
import graph.vertical.root.pair.source.hit_marker_tags

/-!
# Global

This module collects the following parts, each in its own section:

- `source_marker_fibers`: Every coherent joint witness identifies the actual original source marker carriers with terminal markers and the full fresh physical source fibers. Both endpoint occurrences are retained. The circle c
- `normalized_source_markers`: Actual source-marker normalization through the chosen coherent terminal witness. Structural source injectivity is used only to forget the uniquely determined physical endpoint. Full-circle coordinates
- `retained_source_markers`: Genuine retained marker carriers use the increasing actual hit indices on the same external run labels. Their target types and class endpoint formulas depend only on the true terminal and hit counts. 
-/

/-! ## `source_marker_fibers` -/

section

/-! Every coherent joint witness identifies the actual original source
marker carriers with terminal markers and the full fresh physical source
fibers. Both endpoint occurrences are retained. The circle coordinate is
already the witness's normalized primary coordinate; no second gauge is
applied, and no source-injectivity or global-existence premise is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}

section Witness
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
  (t X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (W : GlobalCleanWitness σ κ next t X) (a : B)

/-- The fresh summand retains the unit and its actual physical endpoint. -/
noncomputable def globalSourceRowMarkerEquiv :
    SourceRowMarker (σ a) (X.length (.inr a)) ≃
      SourceRowMarker (σ a) (t.length (.inr a)) ⊕
        {z : IntrinsicUnit X×Fin 2 //
          sourceWalkCopy (if z.2=0 then X.source z.1.1 else X.target z.1.1)=some a} := by
  let p : MultiWalkSource.Row (SourceRows σ) (B⊕B) t.length ⊕ (IntrinsicUnit X×Fin 2) → Prop :=
    Sum.elim (fun x=>sourceRowCopyAt σ t.length x=some a)
      (fun z=>sourceWalkCopy (if z.2=0 then X.source z.1.1 else X.target z.1.1)=some a)
  let E := W.rowPhysical.subtypeEquiv (p:=p)
    (q:=fun x=>sourceRowCopyAt σ X.length x=some a) (by
      intro z
      cases z with
      | inl x =>
        change sourceRowCopyAt σ t.length x=some a ↔
          sourceRowCopyAt σ X.length (W.rowPhysical (.inl x))=some a
        rw [W.row_copy_old]
      | inr z =>
        change sourceWalkCopy (if z.2=0 then X.source z.1.1 else X.target z.1.1)=some a ↔
          sourceRowCopyAt σ X.length (W.rowPhysical (.inr z))=some a
        rw [W.row_copy_fresh])
  exact (sourceRowMarkerFiberEquiv σ X.length a).trans
    (E.symm.trans (Equiv.subtypeSum.trans
      (Equiv.sumCongr (sourceRowMarkerFiberEquiv σ t.length a).symm (Equiv.refl _))))

/-- The fresh circle fiber retains both endpoint sides and the normalized
primary coordinate. In particular it does not forget either occurrence. -/
noncomputable def globalSourceCircleMarkerEquiv :
    SourceCircleMarker (σ a) (X.length (.inr a)) ≃
      SourceCircleMarker (σ a) (t.length (.inr a)) ⊕
        {z : IntrinsicUnit X×(Fin 2×Fin 2) //
          sourceWalkCopy (if z.2.1=0 then X.source z.1.1 else X.target z.1.1)=some a} := by
  let p : CircleAt σ t.length ⊕ (IntrinsicUnit X×(Fin 2×Fin 2)) → Prop :=
    Sum.elim (fun x=>sourceCircleCopyAt σ t.length x=some a)
      (fun z=>sourceWalkCopy (if z.2.1=0 then X.source z.1.1 else X.target z.1.1)=some a)
  let E := W.circlePhysical.subtypeEquiv (p:=p)
    (q:=fun x=>sourceCircleCopyAt σ X.length x=some a) (by
      intro z
      cases z with
      | inl x =>
        change sourceCircleCopyAt σ t.length x=some a ↔
          sourceCircleCopyAt σ X.length (W.circlePhysical (.inl x))=some a
        rw [W.circle_copy_old]
      | inr z =>
        change sourceWalkCopy (if z.2.1=0 then X.source z.1.1 else X.target z.1.1)=some a ↔
          sourceCircleCopyAt σ X.length (W.circlePhysical (.inr z))=some a
        rw [W.circle_copy_fresh])
  exact (sourceCircleMarkerFiberEquiv σ X.length a).trans
    (E.symm.trans (Equiv.subtypeSum.trans
      (Equiv.sumCongr (sourceCircleMarkerFiberEquiv σ t.length a).symm (Equiv.refl _))))

@[simp] theorem globalSourceRowMarkerEquiv_symm_old
    (z : SourceRowMarker (σ a) (t.length (.inr a))) :
    sourceRowMarkerAt σ X.length a ((globalSourceRowMarkerEquiv σ κ next t X W a).symm (.inl z))=
      W.rowPhysical (.inl (sourceRowMarkerAt σ t.length a z)) := by
  exact sourceRowMarkerFiberEquiv_symm_val σ X.length a _

@[simp] theorem globalSourceRowMarkerEquiv_symm_fresh
    (z : {z : IntrinsicUnit X×Fin 2 //
      sourceWalkCopy (if z.2=0 then X.source z.1.1 else X.target z.1.1)=some a}) :
    sourceRowMarkerAt σ X.length a ((globalSourceRowMarkerEquiv σ κ next t X W a).symm (.inr z))=
      W.rowPhysical (.inr z.val) := by
  exact sourceRowMarkerFiberEquiv_symm_val σ X.length a _

@[simp] theorem globalSourceCircleMarkerEquiv_symm_old
    (z : SourceCircleMarker (σ a) (t.length (.inr a))) :
    sourceCircleMarkerAt σ X.length a ((globalSourceCircleMarkerEquiv σ κ next t X W a).symm (.inl z))=
      W.circlePhysical (.inl (sourceCircleMarkerAt σ t.length a z)) := by
  exact sourceCircleMarkerFiberEquiv_symm_val σ X.length a _

@[simp] theorem globalSourceCircleMarkerEquiv_symm_fresh
    (z : {z : IntrinsicUnit X×(Fin 2×Fin 2) //
      sourceWalkCopy (if z.2.1=0 then X.source z.1.1 else X.target z.1.1)=some a}) :
    sourceCircleMarkerAt σ X.length a ((globalSourceCircleMarkerEquiv σ κ next t X W a).symm (.inr z))=
      W.circlePhysical (.inr z.val) := by
  exact sourceCircleMarkerFiberEquiv_symm_val σ X.length a _
end Witness
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `normalized_source_markers` -/

section

/-! Actual source-marker normalization through the chosen coherent
terminal witness. Structural source injectivity is used only to forget
the uniquely determined physical endpoint. Full-circle coordinates are
already normalized by that witness, so no receiver gauge is applied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}

noncomputable def normalizedSourceEndpointCircleEquiv
    (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (hX : StructurallyAdmissibleAt σ κ X.length next X.raw) (a : B) :
    {w : IntrinsicUnit X×(Fin 2×Fin 2) //
      sourceWalkCopy (cleanRunEndpoint X w.1.1 w.2.1)=some a} ≃
    {w : IntrinsicUnit X×Fin 2 //cleanRunSourceOccurs X w.1.1 a} :=
  Equiv.ofBijective (fun w=>⟨(w.val.1,w.val.2.2),
    (cleanRunSourceOccurs_iff_exists_endpoint X w.val.1.1 a).mpr
      ⟨w.val.2.1,(sourceWalkCopy_eq_some_iff _ a).mp w.property⟩⟩) (by
    constructor
    · intro z w he
      have hv : (z.val.1,z.val.2.2)=(w.val.1,w.val.2.2):=congrArg Subtype.val he
      have hz : z.val.1=w.val.1:=congrArg (fun v : IntrinsicUnit X×Fin 2=>v.1) hv
      have hu : z.val.2.2=w.val.2.2:=congrArg (fun v : IntrinsicUnit X×Fin 2=>v.2) hv
      have hw:=(sourceWalkCopy_eq_some_iff _ a).mp w.property
      rw [←hz] at hw
      have hj : z.val.2.1=w.val.2.1:=cleanRunEndpoint_source_unique σ κ next X hX
        z.val.1.1 a z.val.2.1 w.val.2.1 ((sourceWalkCopy_eq_some_iff _ a).mp z.property) hw
      exact Subtype.ext (Prod.ext hz (Prod.ext hj hu))
    · intro w
      obtain ⟨j,hj⟩:=(cleanRunSourceOccurs_iff_exists_endpoint X w.val.1.1 a).mp w.property
      exact ⟨⟨(w.val.1,(j,w.val.2)),(sourceWalkCopy_eq_some_iff _ a).mpr hj⟩,Subtype.ext rfl⟩)

@[simp] theorem normalizedSourceEndpointCircleEquiv_symm_tag
    (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (hX : StructurallyAdmissibleAt σ κ X.length next X.raw) (a : B)
    (w : {w : IntrinsicUnit X×Fin 2 //cleanRunSourceOccurs X w.1.1 a}) :
    (((normalizedSourceEndpointCircleEquiv σ κ next X hX a).symm w).val.1,
      ((normalizedSourceEndpointCircleEquiv σ κ next X hX a).symm w).val.2.2)=w.val :=
  congrArg Subtype.val ((normalizedSourceEndpointCircleEquiv σ κ next X hX a).apply_symm_apply w)

section Actual
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (hX : StructurallyAdmissibleAt σ κ X.length next X.raw) (a : B)

noncomputable def normalizedSourceRowMarkerEquiv :
    SourceRowMarker (σ a) (X.length (.inr a)) ≃
      SourceRowMarker (σ a) (((cleanStreamEquiv X).1.val).length (.inr a)) ⊕
        {z : IntrinsicUnit X //cleanRunSourceOccurs X z.1 a} :=
  (globalSourceRowMarkerEquiv σ κ next ((cleanStreamEquiv X).1.val) X (terminalGlobalWitness σ κ next X) a).trans
    (Equiv.sumCongr (Equiv.refl _) (sourceEndpointUnitEquiv σ κ next X hX a))

noncomputable def normalizedSourceCircleMarkerEquiv :
    SourceCircleMarker (σ a) (X.length (.inr a)) ≃
      SourceCircleMarker (σ a) (((cleanStreamEquiv X).1.val).length (.inr a)) ⊕
        {z : IntrinsicUnit X×Fin 2 //cleanRunSourceOccurs X z.1.1 a} :=
  (globalSourceCircleMarkerEquiv σ κ next ((cleanStreamEquiv X).1.val) X (terminalGlobalWitness σ κ next X) a).trans
    (Equiv.sumCongr (Equiv.refl _) (normalizedSourceEndpointCircleEquiv σ κ next X hX a))

@[simp] theorem normalizedSourceRowMarkerEquiv_class_old
    (z : SourceRowMarker (σ a) (((cleanStreamEquiv X).1.val).length (.inr a))) :
    terminalRowQuotientEquiv σ κ next X (Quotient.mk _
      (sourceRowMarkerAt σ X.length a ((normalizedSourceRowMarkerEquiv σ κ next X hX a).symm (.inl z))))=
      Sum.inl (Quotient.mk _ (sourceRowMarkerAt σ ((cleanStreamEquiv X).1.val).length a z)) := by
  change (terminalGlobalWitness σ κ next X).rowClass (Quotient.mk _ (sourceRowMarkerAt σ X.length a
    ((globalSourceRowMarkerEquiv σ κ next ((cleanStreamEquiv X).1.val) X (terminalGlobalWitness σ κ next X) a).symm (.inl z))))=_
  rw [globalSourceRowMarkerEquiv_symm_old,(terminalGlobalWitness σ κ next X).row_mk_old]

@[simp] theorem normalizedSourceRowMarkerEquiv_class_fresh
    (z : {z : IntrinsicUnit X //cleanRunSourceOccurs X z.1 a}) :
    terminalRowQuotientEquiv σ κ next X (Quotient.mk _
      (sourceRowMarkerAt σ X.length a ((normalizedSourceRowMarkerEquiv σ κ next X hX a).symm (.inr z))))=
      Sum.inr z.val := by
  change (terminalGlobalWitness σ κ next X).rowClass (Quotient.mk _ (sourceRowMarkerAt σ X.length a
    ((globalSourceRowMarkerEquiv σ κ next ((cleanStreamEquiv X).1.val) X (terminalGlobalWitness σ κ next X) a).symm
      (.inr ((sourceEndpointUnitEquiv σ κ next X hX a).symm z)))))=_
  erw [globalSourceRowMarkerEquiv_symm_fresh,(terminalGlobalWitness σ κ next X).row_mk_fresh,sourceEndpointUnitEquiv_symm_unit]

@[simp] theorem normalizedSourceCircleMarkerEquiv_class_old
    (z : SourceCircleMarker (σ a) (((cleanStreamEquiv X).1.val).length (.inr a))) :
    terminalCircleQuotientEquiv σ κ next X (Quotient.mk _
      (sourceCircleMarkerAt σ X.length a ((normalizedSourceCircleMarkerEquiv σ κ next X hX a).symm (.inl z))))=
      Sum.inl (Quotient.mk _ (sourceCircleMarkerAt σ ((cleanStreamEquiv X).1.val).length a z)) := by
  change (terminalGlobalWitness σ κ next X).circleClass (Quotient.mk _ (sourceCircleMarkerAt σ X.length a
    ((globalSourceCircleMarkerEquiv σ κ next ((cleanStreamEquiv X).1.val) X (terminalGlobalWitness σ κ next X) a).symm (.inl z))))=_
  rw [globalSourceCircleMarkerEquiv_symm_old,(terminalGlobalWitness σ κ next X).circle_mk_old]

@[simp] theorem normalizedSourceCircleMarkerEquiv_class_fresh
    (z : {z : IntrinsicUnit X×Fin 2 //cleanRunSourceOccurs X z.1.1 a}) :
    terminalCircleQuotientEquiv σ κ next X (Quotient.mk _
      (sourceCircleMarkerAt σ X.length a ((normalizedSourceCircleMarkerEquiv σ κ next X hX a).symm (.inr z))))=
      Sum.inr z.val := by
  change (terminalGlobalWitness σ κ next X).circleClass (Quotient.mk _ (sourceCircleMarkerAt σ X.length a
    ((globalSourceCircleMarkerEquiv σ κ next ((cleanStreamEquiv X).1.val) X (terminalGlobalWitness σ κ next X) a).symm
      (.inr ((normalizedSourceEndpointCircleEquiv σ κ next X hX a).symm z)))))=_
  erw [globalSourceCircleMarkerEquiv_symm_fresh,(terminalGlobalWitness σ κ next X).circle_mk_fresh]
  exact congrArg Sum.inr (normalizedSourceEndpointCircleEquiv_symm_tag σ κ next X hX a z)
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `retained_source_markers` -/

section

/-! Genuine retained marker carriers use the increasing actual hit
indices on the same external run labels. Their target types and class
endpoint formulas depend only on the true terminal and hit counts.
Original source-copy occurrences remain indexed separately. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}

abbrev NormalizedHitRowMarker (σ : B→ FramedShape) (κ : B→ Fin 3)
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : Fin N→ℕ) (a : B) :=
  SourceRowMarker (σ a) (T.length (.inr a)) ⊕
    {z : (Σi : Fin N,Fin (h i)) //cleanRunSourceOccurs T z.1 a}
abbrev NormalizedHitCircleMarker (σ : B→ FramedShape) (κ : B→ Fin 3)
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : Fin N→ℕ) (a : B) :=
  SourceCircleMarker (σ a) (T.length (.inr a)) ⊕
    {z : (Σi : Fin N,Fin (h i))×Fin 2 //cleanRunSourceOccurs T z.1.1 a}

section Actual
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (hX : StructurallyAdmissibleAt σ κ X.length next X.raw)
  (H : Finset (IntrinsicUnit X)) (a : B)

noncomputable def sourceRowMarkerRetained
    (m : SourceRowMarker (σ a) (X.length (.inr a))) : Prop :=
  Sum.elim (fun _=>True) (fun z=>z.val∈H) (normalizedSourceRowMarkerEquiv σ κ next X hX a m)
noncomputable def sourceCircleMarkerRetained
    (m : SourceCircleMarker (σ a) (X.length (.inr a))) : Prop :=
  Sum.elim (fun _=>True) (fun z=>z.val.1∈H) (normalizedSourceCircleMarkerEquiv σ κ next X hX a m)

noncomputable def retainedSourceRowMarkerEquiv :
    {m : SourceRowMarker (σ a) (X.length (.inr a)) //sourceRowMarkerRetained σ κ next X hX H a m} ≃
      NormalizedHitRowMarker σ κ (cleanStreamEquiv X).1.val (hitUnitCount X H) a := by
  let E := (normalizedSourceRowMarkerEquiv σ κ next X hX a).subtypeEquiv
    (p:=sourceRowMarkerRetained σ κ next X hX H a)
    (q:=Sum.elim (fun _=>True) (fun z=>z.val∈H)) (fun _=>Iff.rfl)
  let R : {z : {z : IntrinsicUnit X //cleanRunSourceOccurs X z.1 a} //z.val∈H} ≃
      {z : IntrinsicUnit X //z∈H∧cleanRunSourceOccurs X z.1 a} :=
    {toFun:=fun z=>⟨z.val.val,⟨z.property,z.val.property⟩⟩
     invFun:=fun z=>⟨⟨z.val,z.property.2⟩,z.property.1⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  exact E.trans (Equiv.subtypeSum.trans (Equiv.sumCongr
    (Equiv.subtypeUnivEquiv (fun _=>True.intro)) (R.trans (sourceHitUnitEquiv X H a))))

noncomputable def retainedSourceCircleMarkerEquiv :
    {m : SourceCircleMarker (σ a) (X.length (.inr a)) //sourceCircleMarkerRetained σ κ next X hX H a m} ≃
      NormalizedHitCircleMarker σ κ (cleanStreamEquiv X).1.val (hitUnitCount X H) a := by
  let E := (normalizedSourceCircleMarkerEquiv σ κ next X hX a).subtypeEquiv
    (p:=sourceCircleMarkerRetained σ κ next X hX H a)
    (q:=Sum.elim (fun _=>True) (fun z=>z.val.1∈H)) (fun _=>Iff.rfl)
  let R : {z : {z : IntrinsicUnit X×Fin 2 //cleanRunSourceOccurs X z.1.1 a} //z.val.1∈H} ≃
      {z : IntrinsicUnit X×Fin 2 //z.1∈H∧cleanRunSourceOccurs X z.1.1 a} :=
    {toFun:=fun z=>⟨z.val.val,⟨z.property,z.val.property⟩⟩
     invFun:=fun z=>⟨⟨z.val,z.property.2⟩,z.property.1⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  exact E.trans (Equiv.subtypeSum.trans (Equiv.sumCongr
    (Equiv.subtypeUnivEquiv (fun _=>True.intro)) (R.trans (sourceHitCircleEquiv X H a))))

@[simp] theorem retainedSourceRowMarkerEquiv_class_old
    (z : SourceRowMarker (σ a) ((cleanStreamEquiv X).1.val.length (.inr a))) :
    terminalRowQuotientEquiv σ κ next X (Quotient.mk _ (sourceRowMarkerAt σ X.length a
      ((retainedSourceRowMarkerEquiv σ κ next X hX H a).symm (.inl z)).val))=
      Sum.inl (Quotient.mk _ (sourceRowMarkerAt σ (cleanStreamEquiv X).1.val.length a z)) := by
  exact normalizedSourceRowMarkerEquiv_class_old σ κ next X hX a z

@[simp] theorem retainedSourceRowMarkerEquiv_class_fresh
    (z : {z : HitUnitIndex X H //cleanRunSourceOccurs (cleanStreamEquiv X).1.val z.1 a}) :
    terminalRowQuotientEquiv σ κ next X (Quotient.mk _ (sourceRowMarkerAt σ X.length a
      ((retainedSourceRowMarkerEquiv σ κ next X hX H a).symm (.inr z)).val))=
      Sum.inr (hitUnitIndexEquiv X H z.val).val := by
  exact normalizedSourceRowMarkerEquiv_class_fresh σ κ next X hX a
    ⟨((sourceHitUnitEquiv X H a).symm z).val,((sourceHitUnitEquiv X H a).symm z).property.2⟩

@[simp] theorem retainedSourceCircleMarkerEquiv_class_old
    (z : SourceCircleMarker (σ a) ((cleanStreamEquiv X).1.val.length (.inr a))) :
    terminalCircleQuotientEquiv σ κ next X (Quotient.mk _ (sourceCircleMarkerAt σ X.length a
      ((retainedSourceCircleMarkerEquiv σ κ next X hX H a).symm (.inl z)).val))=
      Sum.inl (Quotient.mk _ (sourceCircleMarkerAt σ (cleanStreamEquiv X).1.val.length a z)) := by
  exact normalizedSourceCircleMarkerEquiv_class_old σ κ next X hX a z

@[simp] theorem retainedSourceCircleMarkerEquiv_class_fresh
    (z : {z : HitUnitIndex X H×Fin 2 //cleanRunSourceOccurs (cleanStreamEquiv X).1.val z.1.1 a}) :
    terminalCircleQuotientEquiv σ κ next X (Quotient.mk _ (sourceCircleMarkerAt σ X.length a
      ((retainedSourceCircleMarkerEquiv σ κ next X hX H a).symm (.inr z)).val))=
      Sum.inr ((hitUnitIndexEquiv X H z.val.1).val,z.val.2) := by
  exact normalizedSourceCircleMarkerEquiv_class_fresh σ κ next X hX a
    ⟨((sourceHitCircleEquiv X H a).symm z).val,((sourceHitCircleEquiv X H a).symm z).property.2⟩
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
