import graph.vertical.root.pair.intrinsic.writer
import graph.multi.walk.clean.intrinsic
import graph.vertical.root.pair.clean.source

/-!
# Writer normalized circles

This module collects the following parts, each in its own section:

- `writer_physical_charts`: The actual last writer has a full old/fresh physical carrier cover. The OPEN fresh side order is the computed original-label order, including its primary side. These charts carry all source and ghost 
- `writer_mk_eval`: The actual last-writer physical and quotient charts commute. Every old physical value is retained; fresh coordinates use the computed permutation of the true branch.
- `writer_primary_rows`: Primary row evaluations for the actual last writer.  The original incoming endpoint is not a selected outgoing anchor; this is proved from the actual oriented strand label, and not assumed as a chart 
- `writer_source_copy`: Source-copy incidence of the actual complete physical old/fresh writer charts. Both source and ordinary response walk tags are retained.
- `writer_normalized_circles`: Normalize each actual fresh physical endpoint to its primary class coordinate. The receiver uses the computed port permutation, while both sides commute with the same genuine circle quotient chart.
-/

/-! ## `writer_physical_charts` -/

section

/-! The actual last writer has a full old/fresh physical carrier cover.
The OPEN fresh side order is the computed original-label order, including
its primary side. These charts carry all source and ghost metadata. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}

section Distinct
variable (σ : B→ FramedShape) (κ : B→ Fin 3)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (hne : X.DistinctAt i) (π : Equiv.Perm (Fin 2))
local notation "b" => distinctSource X i
local notation "c" => distinctTarget X i
local notation "hbc" => distinctCopies_ne X i hne
local notation "e" => distinctSourceEdge X i
local notation "f" => distinctTargetEdge X i
local notation "side" => distinctBaseSide X i hne
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)

noncomputable def distinctWriterPhysicalRowEquiv :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length ⊕ Fin 2 ≃
      MultiWalkSource.Row (SourceRows σ) (B⊕B) (distinctWrite X i hne π).length :=
  (Equiv.sumCongr
    (writerRowLengthPhysicalEquiv σ (distinctBaseLength_eq X i).symm)
    (Equiv.refl _)).trans
      (SelectedCircles.cleanPhysicalRowEquiv σ X.length b c hbc e f)

noncomputable def distinctWriterPhysicalCircleEquiv :
    CircleAt σ X.length ⊕ (Fin 2×Fin 2) ≃
      CircleAt σ (distinctWrite X i hne π).length :=
  (Equiv.sumCongr
    (writerCircleLengthPhysicalEquiv σ (distinctBaseLength_eq X i).symm)
    (Equiv.refl _)).trans
      (SelectedCircles.cleanPhysicalCircleEquiv σ X.length b c hbc p q)

theorem distinctWriterPhysicalRowEquiv_old
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length) :
    distinctWriterPhysicalRowEquiv σ κ X i hne π (.inl x)=
      SelectedCircles.cleanOldRow σ X.length b c hbc e f
        (writerRowLengthPhysicalEquiv σ (distinctBaseLength_eq X i).symm x) := rfl

theorem distinctWriterPhysicalRowEquiv_fresh (j : Fin 2) :
    distinctWriterPhysicalRowEquiv σ κ X i hne π (.inr j)=
      SelectedCircles.cleanFreshRow σ X.length b c hbc e f j := rfl

theorem distinctWriterPhysicalCircleEquiv_old (x : CircleAt σ X.length) :
    distinctWriterPhysicalCircleEquiv σ κ X i hne π (.inl x)=
      SelectedCircles.cleanOldCircle σ X.length b c hbc p q
        (writerCircleLengthPhysicalEquiv σ (distinctBaseLength_eq X i).symm x) := rfl

theorem distinctWriterPhysicalCircleEquiv_fresh (j u : Fin 2) :
    distinctWriterPhysicalCircleEquiv σ κ X i hne π (.inr (j,u))=
      SelectedCircles.cleanFreshCircle σ X.length b c hbc p q j u := rfl
end Distinct

section Open
variable (σ : B→ FramedShape) (κ : B→ Fin 3)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (hs : X.source i=X.target i) (π : Equiv.Perm (Fin 2))
local notation "b" => openWriterCopy X i
local notation "A" => cleanActiveOpenWriterBoundary (retainedDegree σ κ) (retainedAttachment σ)
  X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "o" => cleanActiveOpenWriterOrder (retainedDegree σ κ) (retainedAttachment σ)
  X.length X.raw X.labels i (openWriterCopyEq X i hs)

noncomputable def openWriterPhysicalRowEquiv :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length ⊕ Fin 2 ≃
      MultiWalkSource.Row (SourceRows σ) (B⊕B) (writeOpen X i hs π).length :=
  (Equiv.sumCongr
    (writerRowLengthPhysicalEquiv σ (setLength_current X.length b))
    (o).symm).trans (OpenCircles.cleanPhysicalRowEquiv σ X.length b A)

noncomputable def openWriterPhysicalCircleEquiv :
    CircleAt σ X.length ⊕ (Fin 2×Fin 2) ≃
      CircleAt σ (writeOpen X i hs π).length :=
  (Equiv.sumCongr
    (writerCircleLengthPhysicalEquiv σ (setLength_current X.length b))
    (Equiv.prodCongr (o).symm (Equiv.refl _))).trans
      (OpenCircles.cleanPhysicalCircleEquiv σ X.length b (A).layout)

theorem openWriterPhysicalRowEquiv_old
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length) :
    openWriterPhysicalRowEquiv σ κ X i hs π (.inl x)=
      OpenCircles.cleanOldRow σ X.length b A
        (writerRowLengthPhysicalEquiv σ (setLength_current X.length b) x) := rfl

theorem openWriterPhysicalRowEquiv_fresh (j : Fin 2) :
    openWriterPhysicalRowEquiv σ κ X i hs π (.inr j)=
      OpenCircles.cleanFreshRow σ X.length b A ((o).symm j) := rfl

theorem openWriterPhysicalCircleEquiv_old (x : CircleAt σ X.length) :
    openWriterPhysicalCircleEquiv σ κ X i hs π (.inl x)=
      OpenCircles.cleanOldCircle σ X.length b (A).layout
        (writerCircleLengthPhysicalEquiv σ (setLength_current X.length b) x) := rfl

theorem openWriterPhysicalCircleEquiv_fresh (j u : Fin 2) :
    openWriterPhysicalCircleEquiv σ κ X i hs π (.inr (j,u))=
      OpenCircles.cleanFreshCircle σ X.length b (A).layout ((o).symm j) u := rfl
end Open

noncomputable def unitWriterPhysicalRowEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length ⊕ Fin 2 ≃
      MultiWalkSource.Row (SourceRows σ) (B⊕B) (unitWritten X i π).length :=
  if h : X.DistinctAt i then
    (distinctWriterPhysicalRowEquiv σ κ X i h π).trans
      (writerStateRowPhysicalEquiv σ κ (unitEquiv_apply_distinct i π X h).symm)
  else
    (openWriterPhysicalRowEquiv σ κ X i (not_not.mp h) π).trans
      (writerStateRowPhysicalEquiv σ κ (unitEquiv_apply_same i π X (not_not.mp h)).symm)

noncomputable def unitWriterPhysicalCircleEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    CircleAt σ X.length ⊕ (Fin 2×Fin 2) ≃ CircleAt σ (unitWritten X i π).length :=
  if h : X.DistinctAt i then
    (distinctWriterPhysicalCircleEquiv σ κ X i h π).trans
      (writerStateCirclePhysicalEquiv σ κ (unitEquiv_apply_distinct i π X h).symm)
  else
    (openWriterPhysicalCircleEquiv σ κ X i (not_not.mp h) π).trans
      (writerStateCirclePhysicalEquiv σ κ (unitEquiv_apply_same i π X (not_not.mp h)).symm)

noncomputable def writerOldPhysicalRow (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2))
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length) :=
  unitWriterPhysicalRowEquiv σ κ X i π (.inl x)
noncomputable def writerFreshPhysicalRow (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (j : Fin 2) :=
  unitWriterPhysicalRowEquiv σ κ X i π (.inr j)
noncomputable def writerOldPhysicalCircle (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (x : CircleAt σ X.length) :=
  unitWriterPhysicalCircleEquiv σ κ X i π (.inl x)
noncomputable def writerFreshPhysicalCircle (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (j u : Fin 2) :=
  unitWriterPhysicalCircleEquiv σ κ X i π (.inr (j,u))

theorem writerPhysicalRow_cases (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2))
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) (unitWritten X i π).length) :
    (∃z,writerOldPhysicalRow σ κ X i π z=x) ∨
      ∃j,writerFreshPhysicalRow σ κ X i π j=x := by
  obtain ⟨z,rfl⟩ := (unitWriterPhysicalRowEquiv σ κ X i π).surjective x
  cases z with
  | inl z => exact Or.inl ⟨z,rfl⟩
  | inr j => exact Or.inr ⟨j,rfl⟩

theorem writerPhysicalCircle_cases (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2))
    (x : CircleAt σ (unitWritten X i π).length) :
    (∃z,writerOldPhysicalCircle σ κ X i π z=x) ∨
      ∃j u,writerFreshPhysicalCircle σ κ X i π j u=x := by
  obtain ⟨z,rfl⟩ := (unitWriterPhysicalCircleEquiv σ κ X i π).surjective x
  cases z with
  | inl z => exact Or.inl ⟨z,rfl⟩
  | inr j => exact Or.inr ⟨j.1,j.2,rfl⟩

/- The genuine ALL-edge cover retains the same edge/coordinate grouping
as the FULL physical-circle chart. Dirty old edges are retained as well. -/
noncomputable def writerStateEdgeEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y) :
    MultiWalkSource.Edge X.length ≃ MultiWalkSource.Edge Y.length := by
  cases h
  exact Equiv.refl _

noncomputable def distinctWriterEdgeEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (hne : X.DistinctAt i) (π : Equiv.Perm (Fin 2)) :
    MultiWalkSource.Edge X.length ⊕ Fin 2 ≃
      MultiWalkSource.Edge (distinctWrite X i hne π).length :=
  (Equiv.sumCongr (edgeLengthCast (distinctBaseLength_eq X i).symm) (Equiv.refl _)).trans
    (CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOriginalEdgeEquiv X.length
      (distinctSource X i) (distinctTarget X i) (distinctCopies_ne X i hne)
      (StationaryTwoWalkSource.endpointIndex (distinctSourceEdge X i) (distinctBaseSide X i hne 0))
      (StationaryTwoWalkSource.endpointIndex (distinctTargetEdge X i) (distinctBaseSide X i hne 1)))

noncomputable def openWriterEdgeEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (hs : X.source i=X.target i) (π : Equiv.Perm (Fin 2)) :
    MultiWalkSource.Edge X.length ⊕ Fin 2 ≃
      MultiWalkSource.Edge (writeOpen X i hs π).length :=
  (Equiv.sumCongr (edgeLengthCast (setLength_current X.length (openWriterCopy X i)))
    (cleanActiveOpenWriterOrder (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (openWriterCopyEq X i hs)).symm).trans
    (CompressedLiftGram.SchurSourcePhysical.Stationary.openCleanOriginalEdgeEquiv X.length
      (openWriterCopy X i)
      (cleanActiveOpenWriterBoundary (retainedDegree σ κ) (retainedAttachment σ)
        X.length X.raw X.labels i (openWriterCopyEq X i hs)).layout)

noncomputable def unitWriterEdgeEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    MultiWalkSource.Edge X.length ⊕ Fin 2 ≃ MultiWalkSource.Edge (unitWritten X i π).length :=
  if h : X.DistinctAt i then
    (distinctWriterEdgeEquiv σ κ X i h π).trans
      (writerStateEdgeEquiv σ κ (unitEquiv_apply_distinct i π X h).symm)
  else
    (openWriterEdgeEquiv σ κ X i (not_not.mp h) π).trans
      (writerStateEdgeEquiv σ κ (unitEquiv_apply_same i π X (not_not.mp h)).symm)

noncomputable def writerOldEdge (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (a : MultiWalkSource.Edge X.length) :=
  unitWriterEdgeEquiv σ κ X i π (.inl a)
noncomputable def writerFreshEdge (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (j : Fin 2) :=
  unitWriterEdgeEquiv σ κ X i π (.inr j)

theorem writerEdge_cases (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2))
    (a : MultiWalkSource.Edge (unitWritten X i π).length) :
    (∃e,writerOldEdge σ κ X i π e=a) ∨ ∃j,writerFreshEdge σ κ X i π j=a := by
  obtain ⟨e,rfl⟩ := (unitWriterEdgeEquiv σ κ X i π).surjective a
  cases e with
  | inl e => exact Or.inl ⟨e,rfl⟩
  | inr j => exact Or.inr ⟨j,rfl⟩
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `writer_mk_eval` -/

section

/-! The actual last-writer physical and quotient charts commute.
Every old physical value is retained; fresh coordinates use the computed
permutation of the true branch. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}

private theorem stateRow_mk_cancel (σ : B→ FramedShape) (κ : B→ Fin 3)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y)
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) Y.length) :
    writerStateRowClassEquiv σ κ h
      (Quotient.mk _ (writerStateRowPhysicalEquiv σ κ h.symm x))=Quotient.mk _ x := by
  cases h
  rfl

private theorem stateCircle_mk_cancel (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y)
    (x : CircleAt σ Y.length) :
    writerStateCircleClassEquiv σ κ next h
      (Quotient.mk _ (writerStateCirclePhysicalEquiv σ κ h.symm x))=Quotient.mk _ x := by
  cases h
  rfl

section Writer
variable (σ : B→ FramedShape) (κ : B→ Fin 3)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (π : Equiv.Perm (Fin 2))

private theorem rowClass_open (hn : ¬X.DistinctAt i) :
    unitWriterRowQuotientEquiv σ κ X i π=
      (writerStateRowClassEquiv σ κ (unitEquiv_apply_same i π X (not_not.mp hn))).trans
        (openWriterRowQuotientEquiv σ κ X i (not_not.mp hn) π) := by
  unfold unitWriterRowQuotientEquiv
  exact dite_eq_right hn

private theorem circleClass_open (next : B→ B) (hn : ¬X.DistinctAt i) :
    unitWriterCircleQuotientEquiv σ κ next X i π=
      (writerStateCircleClassEquiv σ κ next (unitEquiv_apply_same i π X (not_not.mp hn))).trans
        (openWriterCircleQuotientEquiv σ κ X i (not_not.mp hn) π next) := by
  unfold unitWriterCircleQuotientEquiv
  exact dite_eq_right hn

private theorem rowPhysical_open (hn : ¬X.DistinctAt i) :
    unitWriterPhysicalRowEquiv σ κ X i π=
      (openWriterPhysicalRowEquiv σ κ X i (not_not.mp hn) π).trans
        (writerStateRowPhysicalEquiv σ κ (unitEquiv_apply_same i π X (not_not.mp hn)).symm) := by
  unfold unitWriterPhysicalRowEquiv
  exact dite_eq_right hn

private theorem circlePhysical_open (hn : ¬X.DistinctAt i) :
    unitWriterPhysicalCircleEquiv σ κ X i π=
      (openWriterPhysicalCircleEquiv σ κ X i (not_not.mp hn) π).trans
        (writerStateCirclePhysicalEquiv σ κ (unitEquiv_apply_same i π X (not_not.mp hn)).symm) := by
  unfold unitWriterPhysicalCircleEquiv
  exact dite_eq_right hn

private theorem rowClass_distinct (h : X.DistinctAt i) :
    unitWriterRowQuotientEquiv σ κ X i π=
      (writerStateRowClassEquiv σ κ (unitEquiv_apply_distinct i π X h)).trans
        (distinctWriterRowQuotientEquiv σ κ X i h π) := by
  unfold unitWriterRowQuotientEquiv
  exact dite_eq_left h

private theorem circleClass_distinct (next : B→ B) (h : X.DistinctAt i) :
    unitWriterCircleQuotientEquiv σ κ next X i π=
      (writerStateCircleClassEquiv σ κ next (unitEquiv_apply_distinct i π X h)).trans
        (distinctWriterCircleQuotientEquiv σ κ X i h π next) := by
  unfold unitWriterCircleQuotientEquiv
  exact dite_eq_left h

private theorem rowPhysical_distinct (h : X.DistinctAt i) :
    unitWriterPhysicalRowEquiv σ κ X i π=
      (distinctWriterPhysicalRowEquiv σ κ X i h π).trans
        (writerStateRowPhysicalEquiv σ κ (unitEquiv_apply_distinct i π X h).symm) := by
  unfold unitWriterPhysicalRowEquiv
  exact dite_eq_left h

private theorem circlePhysical_distinct (h : X.DistinctAt i) :
    unitWriterPhysicalCircleEquiv σ κ X i π=
      (distinctWriterPhysicalCircleEquiv σ κ X i h π).trans
        (writerStateCirclePhysicalEquiv σ κ (unitEquiv_apply_distinct i π X h).symm) := by
  unfold unitWriterPhysicalCircleEquiv
  exact dite_eq_left h

private theorem composite_mk_value {A A' Q Q' S Z : Type*}
    (mk : A→ Q) (mk' : A'→ Q') (C : Q≃Q') (P : A'≃A)
    (E : Q'≃Z) (F : S≃A') (s : S) (v : Z)
    (hm : ∀x,C (mk (P x))=mk' x) (hv : E (mk' (F s))=v) :
    (C.trans E) (mk ((F.trans P) s))=v :=
  (congrArg E (hm (F s))).trans hv

set_option maxHeartbeats 400000 in
theorem unitWriterRowQuotientEquiv_old
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length) :
    unitWriterRowQuotientEquiv σ κ X i π
      (Quotient.mk _ (writerOldPhysicalRow σ κ X i π x))=.inl (Quotient.mk _ x) := by
  unfold writerOldPhysicalRow
  by_cases h : X.DistinctAt i
  · rw [rowClass_distinct σ κ X i π h,rowPhysical_distinct σ κ X i π h]
    let he := unitEquiv_apply_distinct i π X h
    exact composite_mk_value _ _ _ _ _ _ _ _ (stateRow_mk_cancel σ κ he)
      ((congrArg (fun y=>distinctWriterRowQuotientEquiv σ κ X i h π (Quotient.mk _ y))
        (distinctWriterPhysicalRowEquiv_old σ κ X i h π x)).trans
          (distinctWriterRowQuotientEquiv_old σ κ X i h π x))
  · rw [rowClass_open σ κ X i π h,rowPhysical_open σ κ X i π h]
    let hs := not_not.mp h
    let he := unitEquiv_apply_same i π X hs
    exact composite_mk_value _ _ _ _ _ _ _ _ (stateRow_mk_cancel σ κ he)
      ((congrArg (fun y=>openWriterRowQuotientEquiv σ κ X i hs π (Quotient.mk _ y))
        (openWriterPhysicalRowEquiv_old σ κ X i hs π x)).trans
          (openWriterRowQuotientEquiv_old σ κ X i hs π x))

set_option maxHeartbeats 400000 in
theorem unitWriterRowQuotientEquiv_fresh (j : Fin 2) :
    unitWriterRowQuotientEquiv σ κ X i π
      (Quotient.mk _ (writerFreshPhysicalRow σ κ X i π j))=.inr 0 := by
  unfold writerFreshPhysicalRow
  by_cases h : X.DistinctAt i
  · rw [rowClass_distinct σ κ X i π h,rowPhysical_distinct σ κ X i π h]
    let he := unitEquiv_apply_distinct i π X h
    exact composite_mk_value _ _ _ _ _ _ _ _ (stateRow_mk_cancel σ κ he)
      ((congrArg (fun y=>distinctWriterRowQuotientEquiv σ κ X i h π (Quotient.mk _ y))
        (distinctWriterPhysicalRowEquiv_fresh σ κ X i h π j)).trans
          (distinctWriterRowQuotientEquiv_fresh σ κ X i h π j))
  · rw [rowClass_open σ κ X i π h,rowPhysical_open σ κ X i π h]
    let hs := not_not.mp h
    let he := unitEquiv_apply_same i π X hs
    let o := cleanActiveOpenWriterOrder (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (openWriterCopyEq X i hs)
    exact composite_mk_value _ _ _ _ _ _ _ _ (stateRow_mk_cancel σ κ he)
      ((congrArg (fun y=>openWriterRowQuotientEquiv σ κ X i hs π (Quotient.mk _ y))
        (openWriterPhysicalRowEquiv_fresh σ κ X i hs π j)).trans
          (openWriterRowQuotientEquiv_fresh σ κ X i hs π (o.symm j)))

set_option maxHeartbeats 400000 in
theorem unitWriterCircleQuotientEquiv_old (next : B→ B) (x : CircleAt σ X.length) :
    unitWriterCircleQuotientEquiv σ κ next X i π
      (Quotient.mk _ (writerOldPhysicalCircle σ κ X i π x))=.inl (Quotient.mk _ x) := by
  unfold writerOldPhysicalCircle
  by_cases h : X.DistinctAt i
  · rw [circleClass_distinct σ κ X i π next h,circlePhysical_distinct σ κ X i π h]
    let he := unitEquiv_apply_distinct i π X h
    exact composite_mk_value _ _ _ _ _ _ _ _ (stateCircle_mk_cancel σ κ next he)
      ((congrArg (fun y=>distinctWriterCircleQuotientEquiv σ κ X i h π next (Quotient.mk _ y))
        (distinctWriterPhysicalCircleEquiv_old σ κ X i h π x)).trans
          (distinctWriterCircleQuotientEquiv_old σ κ X i h π next x))
  · rw [circleClass_open σ κ X i π next h,circlePhysical_open σ κ X i π h]
    let hs := not_not.mp h
    let he := unitEquiv_apply_same i π X hs
    exact composite_mk_value _ _ _ _ _ _ _ _ (stateCircle_mk_cancel σ κ next he)
      ((congrArg (fun y=>openWriterCircleQuotientEquiv σ κ X i hs π next (Quotient.mk _ y))
        (openWriterPhysicalCircleEquiv_old σ κ X i hs π x)).trans
          (openWriterCircleQuotientEquiv_old σ κ X i hs π next x))

set_option maxHeartbeats 400000 in
theorem unitWriterCircleQuotientEquiv_fresh (next : B→ B) (j u : Fin 2) :
    unitWriterCircleQuotientEquiv σ κ next X i π
      (Quotient.mk _ (writerFreshPhysicalCircle σ κ X i π j u))=
      .inr (writerFreshPortEquiv σ κ X i π j u) := by
  unfold writerFreshPhysicalCircle
  by_cases h : X.DistinctAt i
  · rw [circleClass_distinct σ κ X i π next h,circlePhysical_distinct σ κ X i π h]
    let he := unitEquiv_apply_distinct i π X h
    have hp : writerFreshPortEquiv σ κ X i π j u=
        CompressedLiftGram.gramCorePathNewCoordinateLabel π (j,u) :=
      (congrArg (fun e : Equiv.Perm (Fin 2)=>e u)
        (writerFreshPortEquiv_distinct σ κ X i π j h)).trans
          (primaryCirclePortEquiv_apply π j u)
    exact composite_mk_value _ _ _ _ _ _ _ _ (stateCircle_mk_cancel σ κ next he)
      (((congrArg (fun y=>distinctWriterCircleQuotientEquiv σ κ X i h π next (Quotient.mk _ y))
        (distinctWriterPhysicalCircleEquiv_fresh σ κ X i h π j u)).trans
          (distinctWriterCircleQuotientEquiv_fresh σ κ X i h π next j u)).trans
            (congrArg Sum.inr hp.symm))
  · rw [circleClass_open σ κ X i π next h,circlePhysical_open σ κ X i π h]
    let hs := not_not.mp h
    let he := unitEquiv_apply_same i π X hs
    let o := cleanActiveOpenWriterOrder (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (openWriterCopyEq X i hs)
    have hp : writerFreshPortEquiv σ κ X i π j u=
        (primaryCirclePortEquiv π (writeOpenPrimary X i hs)).symm
          (CompressedLiftGram.gramCorePathNewCoordinateLabel π (o.symm j,u)) :=
      (congrArg (fun e : Equiv.Perm (Fin 2)=>e u)
        (writerFreshPortEquiv_open σ κ X i π j hs)).trans
          (congrArg (primaryCirclePortEquiv π (writeOpenPrimary X i hs)).symm
            (primaryCirclePortEquiv_apply π (o.symm j) u))
    exact composite_mk_value _ _ _ _ _ _ _ _ (stateCircle_mk_cancel σ κ next he)
      (((congrArg (fun y=>openWriterCircleQuotientEquiv σ κ X i hs π next (Quotient.mk _ y))
        (openWriterPhysicalCircleEquiv_fresh σ κ X i hs π j u)).trans
          (openWriterCircleQuotientEquiv_fresh σ κ X i hs π next (o.symm j) u)).trans
            (congrArg Sum.inr hp.symm))
end Writer
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `writer_primary_rows` -/

section

/-! Primary row evaluations for the actual last writer.  The original
incoming endpoint is not a selected outgoing anchor; this is proved from
the actual oriented strand label, and not assumed as a chart field. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource CompressedLiftGram
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}

omit [Fintype B] in
private theorem rowLength_endpoint (σ : B→ FramedShape)
    {L M : B⊕B→ℕ} (h : L=M) (a : MultiWalkSource.Edge L) :
    writerRowLengthPhysicalEquiv σ h (endpointRow L a 0)=
      endpointRow M (edgeLengthCast h a) 0 := by
  cases h
  rfl

section Branches
variable (σ : B→ FramedShape) (κ : B→ Fin 3)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (π : Equiv.Perm (Fin 2))

theorem distinctUnitRow_old (h : X.DistinctAt i) (z : IntrinsicUnit X) :
    unitRow (distinctWrite X i h π)
      ⟨z.1,⟨z.2.val,by have hz:=z.2.isLt;rw [distinctWrite_units];omega⟩⟩=
      distinctWriterPhysicalRowEquiv σ κ X i h π (.inl (unitRow X z)) := by
  change endpointRow _ (unitCell (distinctWrite X i h π) _).val 0=_
  rw [unitCell_distinctWrite_old,distinctWriteOldEdge_val,distinctWriterPhysicalRowEquiv_old]
  have he : (distinctWriteBaseEdgeEquiv X i h (unitCell X z)).val=
      edgeLengthCast (distinctBaseLength_eq X i).symm (unitCell X z).val :=
    (cleanEdgeRawEqEquiv_val (retainedDegree σ κ) (distinctBaseLength X i)
      (distinctBaseRaw_eq X i h).symm _).trans
        (cleanEdgeLengthCast_val (retainedDegree σ κ) (distinctBaseLength_eq X i).symm
          X.raw (unitCell X z))
  have hr := MultiWalkSource.TwoWalk.old_incoming_endpoint (retainedDegree σ κ)
    (retainedAttachment σ) X.length (distinctSource X i) (distinctTarget X i)
    (distinctCopies_ne X i h) (distinctSourceEdge X i) (distinctTargetEdge X i)
    (distinctBaseSide X i h) (distinctWriteBaseEdgeEquiv X i h (unitCell X z)).val
    (unitCell_distinct_incoming_not_selected X i h z)
  rw [he] at hr
  change _=MultiWalkSource.TwoWalk.oldRowMap (R:=SourceRows σ) X.length
    (distinctSource X i) (distinctTarget X i) (distinctCopies_ne X i h)
    (distinctSourceEdge X i) (distinctTargetEdge X i)
    (writerRowLengthPhysicalEquiv σ (distinctBaseLength_eq X i).symm
      (endpointRow X.length (unitCell X z).val 0))
  rw [rowLength_endpoint]
  exact hr

theorem openUnitRow_old (h : X.source i=X.target i) (z : IntrinsicUnit X) :
    unitRow (writeOpen X i h π)
      ⟨z.1,⟨z.2.val,by have hz:=z.2.isLt;rw [writeOpen_units];omega⟩⟩=
      openWriterPhysicalRowEquiv σ κ X i h π (.inl (unitRow X z)) := by
  change endpointRow _ (unitCell (writeOpen X i h π) _).val 0=_
  rw [unitCell_writeOpen_old,writeOpenOldEdge_val,openWriterPhysicalRowEquiv_old]
  have he : (cleanActiveOpenWriterCleanEquiv (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (unitCell X z)).val=
      edgeLengthCast (MultiWalkSource.setLength_current X.length (openWriterCopy X i))
        (unitCell X z).val := by
    simp only [cleanActiveOpenWriterCleanEquiv,Equiv.trans_apply,cleanEdgeRawEqEquiv_val,cleanEdgeLengthCast_val]
    rfl
  have hr := MultiWalkSource.OpenClean.old_incoming_endpoint (retainedDegree σ κ)
    (retainedAttachment σ) X.length (openWriterCopy X i)
    (cleanActiveOpenWriterBoundary (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (openWriterCopyEq X i h))
    ((cleanActiveOpenWriterCleanEquiv (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i) (unitCell X z)).val
    (unitCell_open_incoming_not_selected X i h z)
  rw [he] at hr ⊢
  change _=MultiWalkSource.OpenClean.oldRowMap (R:=SourceRows σ) X.length
    (openWriterCopy X i) (cleanActiveOpenWriterBoundary (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (openWriterCopyEq X i h))
    (writerRowLengthPhysicalEquiv σ
      (MultiWalkSource.setLength_current X.length (openWriterCopy X i))
      (endpointRow X.length (unitCell X z).val 0))
  rw [rowLength_endpoint]
  exact hr

theorem distinctUnitRow_new (h : X.DistinctAt i) :
    endpointRow (distinctWrite X i h π).length ((distinctWrite X i h π).last i).val 0=
      distinctWriterPhysicalRowEquiv σ κ X i h π (.inr 0) := by
  rw [distinctWrite_last,distinctWriterPhysicalRowEquiv_fresh]
  exact (MultiWalkSource.TwoWalk.fresh_incoming_endpoint (retainedDegree σ κ)
    (retainedAttachment σ) X.length (distinctSource X i) (distinctTarget X i)
    (distinctCopies_ne X i h) (distinctSourceEdge X i) (distinctTargetEdge X i)
    (distinctBaseSide X i h) 0 (congrFun (distinctBaseSide_actual X i h) 0)).symm

theorem openUnitRow_new (h : X.source i=X.target i) :
    endpointRow (writeOpen X i h π).length ((writeOpen X i h π).last i).val 0=
      openWriterPhysicalRowEquiv σ κ X i h π (.inr 0) := by
  rw [writeOpen_last,openWriterPhysicalRowEquiv_fresh]
  exact (MultiWalkSource.OpenClean.fresh_incoming_endpoint (retainedDegree σ κ)
    (retainedAttachment σ) X.length (openWriterCopy X i)
    (cleanActiveOpenWriterBoundary (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (openWriterCopyEq X i h))
    (writeOpenPrimary X i h)
    (cleanActiveOpenWriterBoundary_primary_side (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (openWriterCopyEq X i h))).symm
end Branches
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `writer_source_copy` -/

section

/-! Source-copy incidence of the actual complete physical old/fresh
writer charts. Both source and ordinary response walk tags are retained. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}

omit [Fintype B] in
private theorem lengthRowCopy (σ : B→ FramedShape) {L M : B⊕B→ℕ}
    (h : L=M) (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) L) :
    sourceRowCopyAt σ M (writerRowLengthPhysicalEquiv σ h x)=sourceRowCopyAt σ L x := by
  cases h
  rfl

private theorem stateRowCopy (σ : B→ FramedShape) (κ : B→ Fin 3)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y)
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length) :
    sourceRowCopyAt σ Y.length (writerStateRowPhysicalEquiv σ κ h x)=
      sourceRowCopyAt σ X.length x := by
  cases h
  rfl

omit [Fintype B] in
private theorem lengthCircleCopy (σ : B→ FramedShape) {L M : B⊕B→ℕ}
    (h : L=M) (x : CircleAt σ L) :
    sourceCircleCopyAt σ M (writerCircleLengthPhysicalEquiv σ h x)=sourceCircleCopyAt σ L x := by
  cases h
  rfl

private theorem stateCircleCopy (σ : B→ FramedShape) (κ : B→ Fin 3)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y)
    (x : CircleAt σ X.length) :
    sourceCircleCopyAt σ Y.length (writerStateCirclePhysicalEquiv σ κ h x)=
      sourceCircleCopyAt σ X.length x := by
  cases h
  rfl

section Writer
variable (σ : B→ FramedShape) (κ : B→ Fin 3)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (π : Equiv.Perm (Fin 2))

theorem writerOldPhysicalRow_sourceCopy (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length) :
    sourceRowCopyAt σ (unitWritten X i π).length (writerOldPhysicalRow σ κ X i π x)=
      sourceRowCopyAt σ X.length x := by
  unfold writerOldPhysicalRow unitWriterPhysicalRowEquiv
  split_ifs with h
  · let he := unitEquiv_apply_distinct i π X h
    change sourceRowCopyAt σ (unitWritten X i π).length
      (writerStateRowPhysicalEquiv σ κ he.symm
        (distinctWriterPhysicalRowEquiv σ κ X i h π (.inl x)))=_
    exact (stateRowCopy σ κ he.symm _).trans
      ((SelectedCircles.cleanOldRow_sourceCopy σ X.length
        (distinctSource X i) (distinctTarget X i) (distinctCopies_ne X i h)
        (distinctSourceEdge X i) (distinctTargetEdge X i) _).trans
          (lengthRowCopy σ (distinctBaseLength_eq X i).symm x))
  · let hs := not_not.mp h
    let he := unitEquiv_apply_same i π X hs
    let A := cleanActiveOpenWriterBoundary (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (openWriterCopyEq X i hs)
    change sourceRowCopyAt σ (unitWritten X i π).length
      (writerStateRowPhysicalEquiv σ κ he.symm
        (openWriterPhysicalRowEquiv σ κ X i hs π (.inl x)))=_
    exact (stateRowCopy σ κ he.symm _).trans
      ((OpenCircles.cleanOldRow_sourceCopy σ X.length (openWriterCopy X i) A _).trans
        (lengthRowCopy σ (setLength_current X.length (openWriterCopy X i)) x))

theorem writerFreshPhysicalRow_sourceCopy (j : Fin 2) :
    sourceRowCopyAt σ (unitWritten X i π).length (writerFreshPhysicalRow σ κ X i π j)=
      sourceWalkCopy (cleanRunEndpoint X i j) := by
  unfold writerFreshPhysicalRow unitWriterPhysicalRowEquiv
  split_ifs with h
  · let he := unitEquiv_apply_distinct i π X h
    change sourceRowCopyAt σ (unitWritten X i π).length
      (writerStateRowPhysicalEquiv σ κ he.symm
        (distinctWriterPhysicalRowEquiv σ κ X i h π (.inr j)))=_
    have hp : (if j=0 then distinctSource X i else distinctTarget X i)=cleanRunEndpoint X i j := by
      by_cases hj : j=0
      · subst j
        exact X.last_source i
      · change (if j=0 then distinctSource X i else distinctTarget X i)=(if j=0 then X.source i else X.target i)
        rw [ite_eq_right hj,ite_eq_right hj]
        exact X.mate_target i
    exact ((stateRowCopy σ κ he.symm _).trans
      (SelectedCircles.cleanFreshRow_sourceCopy σ X.length
        (distinctSource X i) (distinctTarget X i) (distinctCopies_ne X i h)
        (distinctSourceEdge X i) (distinctTargetEdge X i) j)).trans (congrArg sourceWalkCopy hp)
  · let hs := not_not.mp h
    let he := unitEquiv_apply_same i π X hs
    let A := cleanActiveOpenWriterBoundary (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (openWriterCopyEq X i hs)
    change sourceRowCopyAt σ (unitWritten X i π).length
      (writerStateRowPhysicalEquiv σ κ he.symm
        (openWriterPhysicalRowEquiv σ κ X i hs π (.inr j)))=_
    have hp : openWriterCopy X i=cleanRunEndpoint X i j := by
      by_cases hj : j=0
      · subst j
        exact X.last_source i
      · change openWriterCopy X i=(if j=0 then X.source i else X.target i)
        rw [ite_eq_right hj]
        exact (X.last_source i).trans hs
    exact ((stateRowCopy σ κ he.symm _).trans
      (OpenCircles.cleanFreshRow_sourceCopy σ X.length (openWriterCopy X i) A
        ((cleanActiveOpenWriterOrder (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw X.labels i (openWriterCopyEq X i hs)).symm j))).trans
          (congrArg sourceWalkCopy hp)

theorem writerOldPhysicalCircle_sourceCopy (x : CircleAt σ X.length) :
    sourceCircleCopyAt σ (unitWritten X i π).length (writerOldPhysicalCircle σ κ X i π x)=
      sourceCircleCopyAt σ X.length x := by
  unfold writerOldPhysicalCircle unitWriterPhysicalCircleEquiv
  split_ifs with h
  · let he := unitEquiv_apply_distinct i π X h
    change sourceCircleCopyAt σ (unitWritten X i π).length
      (writerStateCirclePhysicalEquiv σ κ he.symm
        (distinctWriterPhysicalCircleEquiv σ κ X i h π (.inl x)))=_
    exact (stateCircleCopy σ κ he.symm _).trans
      ((SelectedCircles.cleanOldCircle_sourceCopy σ X.length
        (distinctSource X i) (distinctTarget X i) (distinctCopies_ne X i h)
        (StationaryTwoWalkSource.endpointIndex (distinctSourceEdge X i) (distinctBaseSide X i h 0)) (StationaryTwoWalkSource.endpointIndex (distinctTargetEdge X i) (distinctBaseSide X i h 1)) _).trans
          (lengthCircleCopy σ (distinctBaseLength_eq X i).symm x))
  · let hs := not_not.mp h
    let he := unitEquiv_apply_same i π X hs
    let A := cleanActiveOpenWriterBoundary (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (openWriterCopyEq X i hs)
    change sourceCircleCopyAt σ (unitWritten X i π).length
      (writerStateCirclePhysicalEquiv σ κ he.symm
        (openWriterPhysicalCircleEquiv σ κ X i hs π (.inl x)))=_
    exact (stateCircleCopy σ κ he.symm _).trans
      ((OpenCircles.cleanOldCircle_sourceCopy σ X.length (openWriterCopy X i) A.layout _).trans
        (lengthCircleCopy σ (setLength_current X.length (openWriterCopy X i)) x))

theorem writerFreshPhysicalCircle_sourceCopy (j : Fin 2) (u : Fin 2) :
    sourceCircleCopyAt σ (unitWritten X i π).length (writerFreshPhysicalCircle σ κ X i π j u)=
      sourceWalkCopy (cleanRunEndpoint X i j) := by
  unfold writerFreshPhysicalCircle unitWriterPhysicalCircleEquiv
  split_ifs with h
  · let he := unitEquiv_apply_distinct i π X h
    change sourceCircleCopyAt σ (unitWritten X i π).length
      (writerStateCirclePhysicalEquiv σ κ he.symm
        (distinctWriterPhysicalCircleEquiv σ κ X i h π (.inr (j,u))))=_
    have hp : (if j=0 then distinctSource X i else distinctTarget X i)=cleanRunEndpoint X i j := by
      by_cases hj : j=0
      · subst j
        exact X.last_source i
      · change (if j=0 then distinctSource X i else distinctTarget X i)=(if j=0 then X.source i else X.target i)
        rw [ite_eq_right hj,ite_eq_right hj]
        exact X.mate_target i
    exact ((stateCircleCopy σ κ he.symm _).trans
      (SelectedCircles.cleanFreshCircle_sourceCopy σ X.length
        (distinctSource X i) (distinctTarget X i) (distinctCopies_ne X i h)
        (StationaryTwoWalkSource.endpointIndex (distinctSourceEdge X i) (distinctBaseSide X i h 0)) (StationaryTwoWalkSource.endpointIndex (distinctTargetEdge X i) (distinctBaseSide X i h 1)) j u)).trans (congrArg sourceWalkCopy hp)
  · let hs := not_not.mp h
    let he := unitEquiv_apply_same i π X hs
    let A := cleanActiveOpenWriterBoundary (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (openWriterCopyEq X i hs)
    change sourceCircleCopyAt σ (unitWritten X i π).length
      (writerStateCirclePhysicalEquiv σ κ he.symm
        (openWriterPhysicalCircleEquiv σ κ X i hs π (.inr (j,u))))=_
    have hp : openWriterCopy X i=cleanRunEndpoint X i j := by
      by_cases hj : j=0
      · subst j
        exact X.last_source i
      · change openWriterCopy X i=(if j=0 then X.source i else X.target i)
        rw [ite_eq_right hj]
        exact (X.last_source i).trans hs
    exact ((stateCircleCopy σ κ he.symm _).trans
      (OpenCircles.cleanFreshCircle_sourceCopy σ X.length (openWriterCopy X i) A.layout
        ((cleanActiveOpenWriterOrder (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw X.labels i (openWriterCopyEq X i hs)).symm j) u)).trans
          (congrArg sourceWalkCopy hp)
end Writer
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `writer_normalized_circles` -/

section

/-! Normalize each actual fresh physical endpoint to its primary class
coordinate. The receiver uses the computed port permutation, while both
sides commute with the same genuine circle quotient chart. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}
variable (σ : B → FramedShape) (κ : B → Fin 3)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (π : Equiv.Perm (Fin 2))

noncomputable def writerFreshCoordinateGauge : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 where
  toFun z := (z.1,(writerFreshPortEquiv σ κ X i π z.1).symm z.2)
  invFun z := (z.1,writerFreshPortEquiv σ κ X i π z.1 z.2)
  left_inv := by rintro ⟨j,u⟩; simp only [Equiv.apply_symm_apply]
  right_inv := by rintro ⟨j,u⟩; simp only [Equiv.symm_apply_apply]

noncomputable def unitWriterNormalizedPhysicalCircleEquiv :
    CircleAt σ X.length ⊕ (Fin 2 × Fin 2) ≃ CircleAt σ (unitWritten X i π).length :=
  (Equiv.sumCongr (Equiv.refl _) (writerFreshCoordinateGauge σ κ X i π)).trans
    (unitWriterPhysicalCircleEquiv σ κ X i π)

noncomputable def writerNormalizedFreshPhysicalCircle (j u : Fin 2) :
    CircleAt σ (unitWritten X i π).length :=
  unitWriterNormalizedPhysicalCircleEquiv σ κ X i π (.inr (j,u))

@[simp] theorem unitWriterNormalizedPhysicalCircleEquiv_old (c : CircleAt σ X.length) :
    unitWriterNormalizedPhysicalCircleEquiv σ κ X i π (.inl c) =
      writerOldPhysicalCircle σ κ X i π c := rfl

@[simp] theorem unitWriterNormalizedPhysicalCircleEquiv_fresh (j u : Fin 2) :
    unitWriterNormalizedPhysicalCircleEquiv σ κ X i π (.inr (j,u)) =
      writerFreshPhysicalCircle σ κ X i π j
        ((writerFreshPortEquiv σ κ X i π j).symm u) := rfl

@[simp] theorem writerFreshPortEquiv_primary_symm (u : Fin 2) :
    (writerFreshPortEquiv σ κ X i π 0).symm u = u := by
  have h := writerFreshPortEquiv_primary σ κ X i π
    ((writerFreshPortEquiv σ κ X i π 0).symm u)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

@[simp] theorem writerNormalizedFreshPhysicalCircle_primary (u : Fin 2) :
    writerNormalizedFreshPhysicalCircle σ κ X i π 0 u =
      writerFreshPhysicalCircle σ κ X i π 0 u := by
  change writerFreshPhysicalCircle σ κ X i π 0
    ((writerFreshPortEquiv σ κ X i π 0).symm u) = _
  rw [writerFreshPortEquiv_primary_symm]

theorem unitWriterCircleQuotientEquiv_normalized_old (next : B → B)
    (c : CircleAt σ X.length) :
    unitWriterCircleQuotientEquiv σ κ next X i π
      (Quotient.mk _ (unitWriterNormalizedPhysicalCircleEquiv σ κ X i π (.inl c))) =
      .inl (Quotient.mk _ c) :=
  unitWriterCircleQuotientEquiv_old σ κ X i π next c

theorem unitWriterCircleQuotientEquiv_normalized_fresh (next : B → B) (j u : Fin 2) :
    unitWriterCircleQuotientEquiv σ κ next X i π
      (Quotient.mk _ (writerNormalizedFreshPhysicalCircle σ κ X i π j u)) = .inr u := by
  change unitWriterCircleQuotientEquiv σ κ next X i π
    (Quotient.mk _ (writerFreshPhysicalCircle σ κ X i π j
      ((writerFreshPortEquiv σ κ X i π j).symm u))) = _
  rw [unitWriterCircleQuotientEquiv_fresh,Equiv.apply_symm_apply]

theorem writerNormalizedPhysicalCircle_old_sourceCopy (c : CircleAt σ X.length) :
    sourceCircleCopyAt σ (unitWritten X i π).length
      (unitWriterNormalizedPhysicalCircleEquiv σ κ X i π (.inl c)) =
      sourceCircleCopyAt σ X.length c :=
  writerOldPhysicalCircle_sourceCopy σ κ X i π c

theorem writerNormalizedFreshPhysicalCircle_sourceCopy (j u : Fin 2) :
    sourceCircleCopyAt σ (unitWritten X i π).length
      (writerNormalizedFreshPhysicalCircle σ κ X i π j u) =
      sourceWalkCopy (cleanRunEndpoint X i j) := by
  exact writerFreshPhysicalCircle_sourceCopy σ κ X i π j
    ((writerFreshPortEquiv σ κ X i π j).symm u)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
