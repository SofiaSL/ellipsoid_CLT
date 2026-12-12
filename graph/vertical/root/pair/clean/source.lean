import graph.vertical.root.pair.structural.source_at_length
import graph.multi.walk.clean.edge_cast_algebra
import graph.vertical.root.pair.source.marker
import graph.multi.walk.clean.hit_index

/-!
# Source

This module collects the following parts, each in its own section:

- `source_walk_exclusion`: An actual structurally injected source walk cannot contain both members of a clean pair. This uses original source-row class injection, not numerical independence or a supplied no-source-loop conditio
- `source_endpoint_tags`: The actual structural source injection gives each original source copy at most one endpoint of an ALL-labeled clean run. Consequently its fresh endpoint tags are exactly its incident intrinsic-unit ta
- `source_circle_tags`: Source-circle coordinates are normalized by the permutation read from the actual original clean cell. The receiver coordinate is therefore pi(u), with no independent orientation datum.
-/

/-! ## `source_walk_exclusion` -/

section

/-! An actual structurally injected source walk cannot contain both
members of a clean pair. This uses original source-row class injection,
not numerical independence or a supplied no-source-loop condition. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource

private theorem sourceExclusion_finTwo_cases (u : Fin 2) : u=0 ∨ u=1 := by
  fin_cases u <;> simp

private theorem sourceExclusion_walk_injective {F R I : Type}
    (ρ : F→ℕ) (α : F→ Attachment R I) (L : I→ℕ) (P : MultiWalkSource.RawPairing ρ L)
    (b : I)
    (hrow : Function.Injective (fun i : Fin (L b+1) =>
      Quotient.mk (MultiWalkSource.rowSetoid ρ α L P) (.inr ⟨b,i⟩)))
    (e f : Fin (L b)) :
    ¬ CleanPartner ρ L P ⟨b,e⟩ ⟨b,f⟩ := by
  rintro ⟨hne,π,η,hm⟩
  have hidx (t : Fin 2) :
      (if t=0 then e.castSucc else e.succ)=
        (if η t=0 then f.castSucc else f.succ) := by
    apply hrow
    have hh := Quotient.sound (MultiWalkSource.rowSetoid_mate ρ α L P
      (gramSlot ρ L ⟨b,e⟩ 0 t))
    rw [hm 0 t, gramSlot_row, gramSlot_row] at hh
    exact hh.symm
  rcases sourceExclusion_finTwo_cases (η 0) with h0 | h0
  · have he := hidx 0
    simp only [h0 , ite_true ] at he
    have hef : e=f := Fin.ext (congrArg (fun z : Fin (L b+1) => z.val) he)
    exact hne (congrArg (Sigma.mk b) hef)
  · have h1 : η 1=0 := by
      rcases sourceExclusion_finTwo_cases (η 1) with h1 | h1
      · exact h1
      · have he : η 0=η 1 := h0.trans h1.symm
        exact False.elim ((by decide : (0 : Fin 2)≠1) (η.injective he))
    have ha : e.val=f.val+1 := by
      simpa only [h0, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2)≠0),
        ite_true, ite_false, Fin.val_castSucc, Fin.val_succ] using
        congrArg (fun z : Fin (L b+1) => z.val) (hidx 0)
    have hb : e.val+1=f.val := by
      simpa only [h1, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2)≠0),
        ite_true, ite_false, Fin.val_castSucc, Fin.val_succ] using
        congrArg (fun z : Fin (L b+1) => z.val) (hidx 1)
    omega

private theorem sourceExclusion_edge_copy {I : Type} (L : I→ℕ)
    (a : MultiWalkSource.Edge L) (b : I) (h : a.1=b) :
    a=⟨b,Fin.cast (congrArg L h) a.2⟩ := by
  rcases a with ⟨j,e⟩
  change j=b at h
  subst b
  rfl

variable {B : Type} [Fintype B]

omit [Fintype B] in
/-- Both genuine source-row endpoint classes are preserved in the
original source-injection domain, so distinct clean partners cannot lie
on the same source walk. No row-support-size assumption is needed. -/
theorem cleanPartner_sourceWalk_false
    (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (h : StructurallyAdmissibleAt σ κ L next P) (b : B)
    (e f : Fin (L (.inr b))) :
    ¬ CleanPartner (retainedDegree σ κ) L P ⟨.inr b,e⟩ ⟨.inr b,f⟩ := by
  apply sourceExclusion_walk_injective (retainedDegree σ κ) (retainedAttachment σ) L P (.inr b)
  intro i j hij
  have he : (some (.inl i) : SourceRowMarker (σ b) (L (.inr b)))=some (.inl j) :=
    h.1 b hij
  exact Sum.inl.inj (Option.some.inj he)

omit [Fintype B] in
/-- Actual clean-mate copy exclusion, with the original edges retained. -/
theorem cleanMate_copy_ne_same_sourceWalk
    (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (h : StructurallyAdmissibleAt σ κ L next P)
    (a : CleanEdge (retainedDegree σ κ) L P) (b : B)
    (ha : a.val.1=.inr b) :
    (cleanMate (retainedDegree σ κ) L P a).val.1≠.inr b := by
  intro hb
  have hcell := cleanMate_relation (retainedDegree σ κ) L P a
  rw [sourceExclusion_edge_copy L a.val (.inr b) ha,
    sourceExclusion_edge_copy L (cleanMate (retainedDegree σ κ) L P a).val (.inr b) hb] at hcell
  exact cleanPartner_sourceWalk_false σ κ L next P h b _ _ hcell

/-- The incidence of each ALL-labeled actual run contains any one
original source copy at most once. Same-copy OPEN runs are responses. -/
theorem cleanRun_same_source_false
    (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : StructurallyAdmissibleAt σ κ X.length next X.raw) (i : Fin N) (b : B)
    (hs : X.source i=.inr b) : X.target i≠.inr b := by
  intro ht
  exact cleanMate_copy_ne_same_sourceWalk σ κ X.length next X.raw h (X.last i) b
    ((X.last_source i).trans hs) ((X.mate_target i).trans ht)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `source_endpoint_tags` -/

section

/-! The actual structural source injection gives each original source
copy at most one endpoint of an ALL-labeled clean run. Consequently its
fresh endpoint tags are exactly its incident intrinsic-unit tags. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B]

noncomputable def cleanRunEndpoint {σ : B→ FramedShape} {κ : B→ Fin 3} {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (j : Fin 2) : B⊕B :=
  if j=0 then X.source i else X.target i

noncomputable def cleanRunSourceOccurs {σ : B→ FramedShape} {κ : B→ Fin 3} {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (b : B) : Prop :=
  X.source i=.inr b ∨ X.target i=.inr b

@[simp] theorem cleanRunEndpoint_zero {σ : B→ FramedShape} {κ : B→ Fin 3} {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) (i : Fin N) :
    cleanRunEndpoint X i 0=X.source i := by simp [cleanRunEndpoint]

@[simp] theorem cleanRunEndpoint_one {σ : B→ FramedShape} {κ : B→ Fin 3} {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) (i : Fin N) :
    cleanRunEndpoint X i 1=X.target i := by simp [cleanRunEndpoint]

theorem cleanRunSourceOccurs_iff_exists_endpoint
    {σ : B→ FramedShape} {κ : B→ Fin 3} {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (b : B) :
    cleanRunSourceOccurs X i b ↔ ∃j : Fin 2,cleanRunEndpoint X i j=.inr b := by
  constructor
  · rintro (hs|ht)
    · exact ⟨0,(cleanRunEndpoint_zero X i).trans hs⟩
    · exact ⟨1,(cleanRunEndpoint_one X i).trans ht⟩
  · rintro ⟨j,hj⟩
    fin_cases j
    · exact Or.inl ((cleanRunEndpoint_zero X i).symm.trans hj)
    · exact Or.inr ((cleanRunEndpoint_one X i).symm.trans hj)

/-- Uniqueness comes from the same original source-row injection, not
from a separate no-source-loop assumption. -/
theorem cleanRunEndpoint_source_unique
    (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (i : Fin N) (b : B) (j k : Fin 2)
    (hj : cleanRunEndpoint X i j=.inr b) (hk : cleanRunEndpoint X i k=.inr b) : j=k := by
  fin_cases j <;> fin_cases k
  · rfl
  · exact False.elim (cleanRun_same_source_false σ κ next X h i b
      ((cleanRunEndpoint_zero X i).symm.trans hj)
      ((cleanRunEndpoint_one X i).symm.trans hk))
  · exact False.elim (cleanRun_same_source_false σ κ next X h i b
      ((cleanRunEndpoint_zero X i).symm.trans hk)
      ((cleanRunEndpoint_one X i).symm.trans hj))
  · rfl

/-- This is the literal source-copy fiber of the two endpoint tags. It
forgets only the uniquely determined endpoint and keeps the original unit. -/
noncomputable def sourceEndpointUnitEquiv
    (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : StructurallyAdmissibleAt σ κ X.length next X.raw) (b : B) :
    {z : IntrinsicUnit X×Fin 2 //
      sourceWalkCopy (cleanRunEndpoint X z.1.1 z.2)=some b} ≃
    {z : IntrinsicUnit X // cleanRunSourceOccurs X z.1 b} :=
  Equiv.ofBijective (fun z => ⟨z.val.1,
    (cleanRunSourceOccurs_iff_exists_endpoint X z.val.1.1 b).mpr
      ⟨z.val.2,(sourceWalkCopy_eq_some_iff _ b).mp z.property⟩⟩) (by
    constructor
    · intro z w he
      have hz : z.val.1=w.val.1 := congrArg Subtype.val he
      apply Subtype.ext
      apply Prod.ext hz
      have hw := (sourceWalkCopy_eq_some_iff _ b).mp w.property
      rw [←hz] at hw
      exact cleanRunEndpoint_source_unique σ κ next X h z.val.1.1 b z.val.2 w.val.2
        ((sourceWalkCopy_eq_some_iff _ b).mp z.property) hw
    · intro z
      obtain ⟨j,hj⟩ := (cleanRunSourceOccurs_iff_exists_endpoint X z.val.1 b).mp z.property
      exact ⟨⟨(z.val,j),(sourceWalkCopy_eq_some_iff _ b).mpr hj⟩,Subtype.ext rfl⟩)

@[simp] theorem sourceEndpointUnitEquiv_val
    (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : StructurallyAdmissibleAt σ κ X.length next X.raw) (b : B)
    (z : {z : IntrinsicUnit X×Fin 2 //
      sourceWalkCopy (cleanRunEndpoint X z.1.1 z.2)=some b}) :
    (sourceEndpointUnitEquiv σ κ next X h b z).val=z.val.1 := rfl

@[simp] theorem sourceEndpointUnitEquiv_symm_unit
    (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : StructurallyAdmissibleAt σ κ X.length next X.raw) (b : B)
    (z : {z : IntrinsicUnit X // cleanRunSourceOccurs X z.1 b}) :
    ((sourceEndpointUnitEquiv σ κ next X h b).symm z).val.1=z.val :=
  congrArg Subtype.val ((sourceEndpointUnitEquiv σ κ next X h b).apply_symm_apply z)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `source_circle_tags` -/

section

/-! Source-circle coordinates are normalized by the permutation read
from the actual original clean cell. The receiver coordinate is therefore
pi(u), with no independent orientation datum. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState CompressedLiftGram
variable {B : Type} [Fintype B]

noncomputable def intrinsicSourcePortEquiv {σ : B→ FramedShape} {κ : B→ Fin 3} {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (z : IntrinsicUnit X) (j : Fin 2) : Equiv.Perm (Fin 2) :=
  if j=0 then Equiv.refl _ else
    (cleanCellData (retainedDegree σ κ) X.length X.raw (unitCell X z)).1.symm

@[simp] theorem intrinsicSourcePortEquiv_primary {σ : B→ FramedShape} {κ : B→ Fin 3} {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (z : IntrinsicUnit X) (u : Fin 2) : intrinsicSourcePortEquiv X z 0 u=u := by
  simp [intrinsicSourcePortEquiv]

@[simp] theorem intrinsicSourcePortEquiv_receiver {σ : B→ FramedShape} {κ : B→ Fin 3} {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (z : IntrinsicUnit X) (u : Fin 2) :
    intrinsicSourcePortEquiv X z 1
      ((cleanCellData (retainedDegree σ κ) X.length X.raw (unitCell X z)).1 u)=u := by
  simp [intrinsicSourcePortEquiv]

theorem intrinsicSourcePortEquiv_coordinateLabel {σ : B→ FramedShape} {κ : B→ Fin 3} {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (z : IntrinsicUnit X) (j u : Fin 2) :
    intrinsicSourcePortEquiv X z j u=gramCorePathNewCoordinateLabel
      (cleanCellData (retainedDegree σ κ) X.length X.raw (unitCell X z)).1 (j,u) := by
  fin_cases j <;> rfl

noncomputable def sourceEndpointCircleEquiv
    (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : StructurallyAdmissibleAt σ κ X.length next X.raw) (b : B) :
    {w : IntrinsicUnit X×(Fin 2×Fin 2) //
      sourceWalkCopy (cleanRunEndpoint X w.1.1 w.2.1)=some b} ≃
    {w : IntrinsicUnit X×Fin 2 //cleanRunSourceOccurs X w.1.1 b} :=
  Equiv.ofBijective (fun w => ⟨(w.val.1,intrinsicSourcePortEquiv X w.val.1 w.val.2.1 w.val.2.2),
    (cleanRunSourceOccurs_iff_exists_endpoint X w.val.1.1 b).mpr
      ⟨w.val.2.1,(sourceWalkCopy_eq_some_iff _ b).mp w.property⟩⟩) (by
    constructor
    · intro z w he
      have hv : (z.val.1,intrinsicSourcePortEquiv X z.val.1 z.val.2.1 z.val.2.2)=
          (w.val.1,intrinsicSourcePortEquiv X w.val.1 w.val.2.1 w.val.2.2) :=
        congrArg Subtype.val he
      have hz : z.val.1=w.val.1 := congrArg (fun v : IntrinsicUnit X×Fin 2=>v.1) hv
      have hp := congrArg (fun v : IntrinsicUnit X×Fin 2=>v.2) hv
      have hw := (sourceWalkCopy_eq_some_iff _ b).mp w.property
      rw [←hz] at hw
      have hj : z.val.2.1=w.val.2.1 :=
        cleanRunEndpoint_source_unique σ κ next X h z.val.1.1 b z.val.2.1 w.val.2.1
          ((sourceWalkCopy_eq_some_iff _ b).mp z.property) hw
      rw [←hz,←hj] at hp
      have hu : z.val.2.2=w.val.2.2 := (intrinsicSourcePortEquiv X z.val.1 z.val.2.1).injective hp
      exact Subtype.ext (Prod.ext hz (Prod.ext hj hu))
    · intro w
      obtain ⟨j,hj⟩ := (cleanRunSourceOccurs_iff_exists_endpoint X w.val.1.1 b).mp w.property
      refine ⟨⟨(w.val.1,(j,(intrinsicSourcePortEquiv X w.val.1 j).symm w.val.2)),
        (sourceWalkCopy_eq_some_iff _ b).mpr hj⟩,?_⟩
      apply Subtype.ext
      exact Prod.ext rfl ((intrinsicSourcePortEquiv X w.val.1 j).apply_symm_apply w.val.2))

@[simp] theorem sourceEndpointCircleEquiv_val
    (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : StructurallyAdmissibleAt σ κ X.length next X.raw) (b : B)
    (w : {w : IntrinsicUnit X×(Fin 2×Fin 2) //
      sourceWalkCopy (cleanRunEndpoint X w.1.1 w.2.1)=some b}) :
    (sourceEndpointCircleEquiv σ κ next X h b w).val=
      (w.val.1,intrinsicSourcePortEquiv X w.val.1 w.val.2.1 w.val.2.2) := rfl

@[simp] theorem sourceEndpointCircleEquiv_symm_tag
    (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : StructurallyAdmissibleAt σ κ X.length next X.raw) (b : B)
    (w : {w : IntrinsicUnit X×Fin 2 //cleanRunSourceOccurs X w.1.1 b}) :
    (((sourceEndpointCircleEquiv σ κ next X h b).symm w).val.1,
      intrinsicSourcePortEquiv X ((sourceEndpointCircleEquiv σ κ next X h b).symm w).val.1
        ((sourceEndpointCircleEquiv σ κ next X h b).symm w).val.2.1
        ((sourceEndpointCircleEquiv σ κ next X h b).symm w).val.2.2)=w.val :=
  congrArg Subtype.val ((sourceEndpointCircleEquiv σ κ next X h b).apply_symm_apply w)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
