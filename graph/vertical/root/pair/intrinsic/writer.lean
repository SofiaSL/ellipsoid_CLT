import graph.multi.walk.clean.intrinsic
import graph.vertical.root.pair.structural.clean_stream_equiv
import graph.vertical.root.pair.clean.compact_port_transport
import graph.vertical.root.pair.open.clean_compact_port_transport

/-!
# Writer

This module collects the following parts, each in its own section:

- `writer_class_charts`: Actual last-writer row and FULL circle quotient charts. The maps retain the true protected source/root and ghost/outer trace metadata. No numerical-domain or global decomposition premise is introduced
- `writer_class_evals`: Literal old/fresh mk evaluations of the genuine last-writer charts; no cardinal shortcut.
- `writer_compact_proper`: Full numerical Gram/outer properness through the SAME genuine intrinsic writer circle chart used by the global reconstruction. Only old numeric labels and one injective fresh pair remain.
- `writer_fresh_ports`: The fresh physical coordinate gauge is computed from the true last writer, including deterministic OPEN endpoint sorting.
-/

/-! ## `writer_class_charts` -/

section

/-! Actual last-writer row and FULL circle quotient charts. The maps
retain the true protected source/root and ghost/outer trace metadata.
No numerical-domain or global decomposition premise is introduced. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}

abbrev WriterRowClass (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) :=
  Quotient (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw)
abbrev WriterCircleClass (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) :=
  Quotient (circleSetoidAt σ κ X.length next X.raw)

noncomputable def writerRowRawClassEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    (L : B⊕B→ℕ) {P Q : MultiWalkSource.RawPairing (retainedDegree σ κ) L} (h : P=Q) :
    Quotient (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P) ≃
      Quotient (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L Q) := by
  cases h
  exact Equiv.refl _

noncomputable def writerCircleRawClassEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    (L : B⊕B→ℕ) (next : B→ B)
    {P Q : MultiWalkSource.RawPairing (retainedDegree σ κ) L} (h : P=Q) :
    Quotient (circleSetoidAt σ κ L next P) ≃ Quotient (circleSetoidAt σ κ L next Q) := by
  cases h
  exact Equiv.refl _

noncomputable def writerRowLengthClassEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    {L M : B⊕B→ℕ} (h : L=M) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) :
    Quotient (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) M
      (rawLengthCast (retainedDegree σ κ) h P)) ≃
      Quotient (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P) := by
  cases h
  exact Equiv.refl _

noncomputable def writerCircleLengthClassEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    {L M : B⊕B→ℕ} (h : L=M) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) :
    Quotient (circleSetoidAt σ κ M next (rawLengthCast (retainedDegree σ κ) h P)) ≃
      Quotient (circleSetoidAt σ κ L next P) := by
  cases h
  exact Equiv.refl _

noncomputable def writerRowLengthPhysicalEquiv (σ : B→ FramedShape)
    {L M : B⊕B→ℕ} (h : L=M) :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) L ≃ MultiWalkSource.Row (SourceRows σ) (B⊕B) M := by
  cases h
  exact Equiv.refl _

noncomputable def writerCircleLengthPhysicalEquiv (σ : B→ FramedShape)
    {L M : B⊕B→ℕ} (h : L=M) : CircleAt σ L ≃ CircleAt σ M := by
  cases h
  exact Equiv.refl _

omit [Fintype B] in
theorem writerRowRawClassEquiv_mk (σ : B→ FramedShape) (κ : B→ Fin 3)
    (L : B⊕B→ℕ) {P Q : MultiWalkSource.RawPairing (retainedDegree σ κ) L} (h : P=Q)
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) L) :
    writerRowRawClassEquiv σ κ L h (Quotient.mk _ x)=Quotient.mk _ x := by
  cases h
  rfl

omit [Fintype B] in
theorem writerCircleRawClassEquiv_mk (σ : B→ FramedShape) (κ : B→ Fin 3)
    (L : B⊕B→ℕ) (next : B→ B)
    {P Q : MultiWalkSource.RawPairing (retainedDegree σ κ) L} (h : P=Q) (x : CircleAt σ L) :
    writerCircleRawClassEquiv σ κ L next h (Quotient.mk _ x)=Quotient.mk _ x := by
  cases h
  rfl

omit [Fintype B] in
theorem writerRowLengthClassEquiv_mk (σ : B→ FramedShape) (κ : B→ Fin 3)
    {L M : B⊕B→ℕ} (h : L=M) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) M) :
    writerRowLengthClassEquiv σ κ h P (Quotient.mk _ x)=
      Quotient.mk _ ((writerRowLengthPhysicalEquiv σ h).symm x) := by
  cases h
  rfl

omit [Fintype B] in
theorem writerCircleLengthClassEquiv_mk (σ : B→ FramedShape) (κ : B→ Fin 3)
    {L M : B⊕B→ℕ} (h : L=M) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) (x : CircleAt σ M) :
    writerCircleLengthClassEquiv σ κ h next P (Quotient.mk _ x)=
      Quotient.mk _ ((writerCircleLengthPhysicalEquiv σ h).symm x) := by
  cases h
  rfl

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
local notation "P" => distinctStationaryRaw X i hne

private theorem distinctWriterRaw_chart : (distinctWrite X i hne π).raw=
    MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) X.length b c hbc
      (X.length b+1) (X.length c+1)
      (StationaryTwoWalkSource.rawInsert
        (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) X.length b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) := by
  change distinctWriteRaw X i hne π=_
  unfold distinctWriteRaw MultiWalkSource.TwoWalk.rawInsert distinctBaseRaw
  rw [Equiv.symm_apply_apply]

noncomputable def distinctWriterRowQuotientEquiv :
    WriterRowClass σ κ (distinctWrite X i hne π) ≃ WriterRowClass σ κ X ⊕ Fin 1 :=
  (writerRowRawClassEquiv σ κ _ (distinctWriterRaw_chart σ κ X i hne π)).trans
    ((SelectedCircles.insertedRowQuotientEquiv σ κ X.length b c hbc e f side π P
      (distinctBase_crossMates X i hne)).trans
      (Equiv.sumCongr
        ((writerRowRawClassEquiv σ κ (distinctBaseLength X i) (distinctBaseRaw_eq X i hne)).trans
          (writerRowLengthClassEquiv σ κ (distinctBaseLength_eq X i).symm X.raw))
        (Equiv.refl _)))

noncomputable def distinctWriterCircleQuotientEquiv (next : B→ B) :
    WriterCircleClass σ κ next (distinctWrite X i hne π) ≃ WriterCircleClass σ κ next X ⊕ Fin 2 :=
  (writerCircleRawClassEquiv σ κ _ next (distinctWriterRaw_chart σ κ X i hne π)).trans
    ((SelectedCircles.insertedCircleQuotientEquiv σ κ X.length b c hbc next
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P).trans
      (Equiv.sumCongr
        ((writerCircleRawClassEquiv σ κ (distinctBaseLength X i) next (distinctBaseRaw_eq X i hne)).trans
          (writerCircleLengthClassEquiv σ κ (distinctBaseLength_eq X i).symm next X.raw))
        (Equiv.refl _)))
end Distinct

section Open
variable (σ : B→ FramedShape) (κ : B→ Fin 3)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (hs : X.source i=X.target i) (π : Equiv.Perm (Fin 2))
local notation "b" => openWriterCopy X i
local notation "n" => X.length b
local notation "A" => cleanActiveOpenWriterBoundary (retainedDegree σ κ) (retainedAttachment σ)
  X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "P" => cleanActiveOpenWriterRaw (retainedDegree σ κ) (retainedAttachment σ)
  X.length X.raw X.labels i

private theorem openWriterRaw_chart : (writeOpen X i hs π).raw=
    MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) X.length b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert
        (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) X.length b)
        (A).layout (A).side π P) := by
  change MultiWalkSource.OpenClean.rawInsert (retainedDegree σ κ) X.length b
    (A).layout (A).side π
    (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) X.length b n P)=_
  unfold MultiWalkSource.OpenClean.rawInsert
  exact congrArg
    (fun P₀ : StationaryGramSource.RawPairing
        (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) X.length b) n =>
      MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) X.length b (n+2)
        (StationaryGramSource.OpenClean.cleanRawInsert
          (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) X.length b)
          (A).layout (A).side π P₀))
    ((MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) X.length b n).symm_apply_apply P)

noncomputable def openWriterRowQuotientEquiv :
    WriterRowClass σ κ (writeOpen X i hs π) ≃ WriterRowClass σ κ X ⊕ Fin 1 :=
  (writerRowRawClassEquiv σ κ _ (openWriterRaw_chart σ κ X i hs π)).trans
    ((OpenCircles.insertedRowQuotientEquiv σ κ X.length b A π P
      (cleanActiveOpenWriter_crossing (retainedDegree σ κ) (retainedAttachment σ)
        X.length X.raw X.labels i (openWriterCopyEq X i hs))).trans
      (Equiv.sumCongr
        ((writerRowRawClassEquiv σ κ _
          (cleanActiveOpenWriterRaw_eq (retainedDegree σ κ) (retainedAttachment σ)
            X.length X.raw X.labels i).symm).trans
          (writerRowLengthClassEquiv σ κ (setLength_current X.length b) X.raw))
        (Equiv.refl _)))

noncomputable def primaryCirclePortEquiv (π : Equiv.Perm (Fin 2)) (j : Fin 2) :
    Equiv.Perm (Fin 2) := if j=0 then Equiv.refl _ else π.symm

theorem primaryCirclePortEquiv_apply (π : Equiv.Perm (Fin 2)) (j u : Fin 2) :
    primaryCirclePortEquiv π j u=CompressedLiftGram.gramCorePathNewCoordinateLabel π (j,u) := by
  by_cases hj : j=0 <;> simp [primaryCirclePortEquiv,CompressedLiftGram.gramCorePathNewCoordinateLabel,hj]

noncomputable def openWriterCircleQuotientEquiv (next : B→ B) :
    WriterCircleClass σ κ next (writeOpen X i hs π) ≃ WriterCircleClass σ κ next X ⊕ Fin 2 :=
  (writerCircleRawClassEquiv σ κ _ next (openWriterRaw_chart σ κ X i hs π)).trans
    (((OpenCircles.insertedCircleQuotientEquiv σ κ X.length b next (A).layout (A).side π P).trans
      (Equiv.sumCongr
        ((writerCircleRawClassEquiv σ κ _ next
          (cleanActiveOpenWriterRaw_eq (retainedDegree σ κ) (retainedAttachment σ)
            X.length X.raw X.labels i).symm).trans
          (writerCircleLengthClassEquiv σ κ (setLength_current X.length b) next X.raw))
        (Equiv.refl _))).trans
      (Equiv.sumCongr (Equiv.refl _) (primaryCirclePortEquiv π (writeOpenPrimary X i hs)).symm))
end Open

noncomputable def writerStateRowClassEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y) :
    WriterRowClass σ κ X ≃ WriterRowClass σ κ Y := by
  cases h
  exact Equiv.refl _

noncomputable def writerStateCircleClassEquiv (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y) :
    WriterCircleClass σ κ next X ≃ WriterCircleClass σ κ next Y := by
  cases h
  exact Equiv.refl _

noncomputable def writerStateRowPhysicalEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y) :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length ≃
      MultiWalkSource.Row (SourceRows σ) (B⊕B) Y.length := by
  cases h
  exact Equiv.refl _

noncomputable def writerStateCirclePhysicalEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y) :
    CircleAt σ X.length ≃ CircleAt σ Y.length := by
  cases h
  exact Equiv.refl _

theorem writerStateRowClassEquiv_mk (σ : B→ FramedShape) (κ : B→ Fin 3)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y)
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length) :
    writerStateRowClassEquiv σ κ h (Quotient.mk _ x)=
      Quotient.mk _ (writerStateRowPhysicalEquiv σ κ h x) := by
  cases h
  rfl

theorem writerStateCircleClassEquiv_mk (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y)
    (x : CircleAt σ X.length) :
    writerStateCircleClassEquiv σ κ next h (Quotient.mk _ x)=
      Quotient.mk _ (writerStateCirclePhysicalEquiv σ κ h x) := by
  cases h
  rfl

noncomputable def unitWriterRowQuotientEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    WriterRowClass σ κ (unitWritten X i π) ≃ WriterRowClass σ κ X ⊕ Fin 1 :=
  if h : X.DistinctAt i then
    (writerStateRowClassEquiv σ κ (unitEquiv_apply_distinct i π X h)).trans
      (distinctWriterRowQuotientEquiv σ κ X i h π)
  else
    (writerStateRowClassEquiv σ κ (unitEquiv_apply_same i π X (not_not.mp h))).trans
      (openWriterRowQuotientEquiv σ κ X i (not_not.mp h) π)

noncomputable def unitWriterCircleQuotientEquiv (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    WriterCircleClass σ κ next (unitWritten X i π) ≃ WriterCircleClass σ κ next X ⊕ Fin 2 :=
  if h : X.DistinctAt i then
    (writerStateCircleClassEquiv σ κ next (unitEquiv_apply_distinct i π X h)).trans
      (distinctWriterCircleQuotientEquiv σ κ X i h π next)
  else
    (writerStateCircleClassEquiv σ κ next (unitEquiv_apply_same i π X (not_not.mp h))).trans
      (openWriterCircleQuotientEquiv σ κ X i (not_not.mp h) π next)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `writer_class_evals` -/

section

/-! Literal old/fresh
mk evaluations of the genuine last-writer charts; no cardinal shortcut. -/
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

theorem distinctWriterRowQuotientEquiv_old
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length) :
    distinctWriterRowQuotientEquiv σ κ X i hne π
      (Quotient.mk _ (SelectedCircles.cleanOldRow σ X.length b c hbc e f
        (writerRowLengthPhysicalEquiv σ (distinctBaseLength_eq X i).symm x)))=
      .inl (Quotient.mk _ x) := by
  unfold distinctWriterRowQuotientEquiv
  erw [Equiv.trans_apply,writerRowRawClassEquiv_mk]
  erw [Equiv.trans_apply,SelectedCircles.insertedRowQuotientEquiv_old]
  let z := writerRowLengthPhysicalEquiv σ (distinctBaseLength_eq X i).symm x
  let E := writerRowLengthClassEquiv σ κ (distinctBaseLength_eq X i).symm X.raw
  let D := writerRowRawClassEquiv σ κ (distinctBaseLength X i) (distinctBaseRaw_eq X i hne)
  change Sum.inl (E (D (Quotient.mk _ z)))=Sum.inl (Quotient.mk _ x)
  have hD : D (Quotient.mk _ z)=Quotient.mk _ z :=
    writerRowRawClassEquiv_mk σ κ (distinctBaseLength X i) (distinctBaseRaw_eq X i hne) z
  have hE : E (Quotient.mk _ z)=Quotient.mk _ x :=
    (writerRowLengthClassEquiv_mk σ κ (distinctBaseLength_eq X i).symm X.raw z).trans
      (congrArg (Quotient.mk _) ((writerRowLengthPhysicalEquiv σ (distinctBaseLength_eq X i).symm).symm_apply_apply x))
  exact congrArg Sum.inl ((congrArg E hD).trans hE)


theorem distinctWriterRowQuotientEquiv_fresh (j : Fin 2) :
    distinctWriterRowQuotientEquiv σ κ X i hne π
      (Quotient.mk _ (SelectedCircles.cleanFreshRow σ X.length b c hbc e f j))=
      .inr 0 := by
  unfold distinctWriterRowQuotientEquiv
  erw [Equiv.trans_apply,writerRowRawClassEquiv_mk]
  erw [Equiv.trans_apply,SelectedCircles.insertedRowQuotientEquiv_fresh]
  rfl


theorem distinctWriterCircleQuotientEquiv_old (next : B→ B) (x : CircleAt σ X.length) :
    distinctWriterCircleQuotientEquiv σ κ X i hne π next
      (Quotient.mk _ (SelectedCircles.cleanOldCircle σ X.length b c hbc p q
        (writerCircleLengthPhysicalEquiv σ (distinctBaseLength_eq X i).symm x)))=
      .inl (Quotient.mk _ x) := by
  unfold distinctWriterCircleQuotientEquiv
  erw [Equiv.trans_apply,writerCircleRawClassEquiv_mk]
  erw [Equiv.trans_apply,SelectedCircles.insertedCircleQuotientEquiv_old]
  let z := writerCircleLengthPhysicalEquiv σ (distinctBaseLength_eq X i).symm x
  let E := writerCircleLengthClassEquiv σ κ (distinctBaseLength_eq X i).symm next X.raw
  let D := writerCircleRawClassEquiv σ κ (distinctBaseLength X i) next (distinctBaseRaw_eq X i hne)
  change Sum.inl (E (D (Quotient.mk _ z)))=Sum.inl (Quotient.mk _ x)
  have hD : D (Quotient.mk _ z)=Quotient.mk _ z :=
    writerCircleRawClassEquiv_mk σ κ (distinctBaseLength X i) next (distinctBaseRaw_eq X i hne) z
  have hE : E (Quotient.mk _ z)=Quotient.mk _ x :=
    (writerCircleLengthClassEquiv_mk σ κ (distinctBaseLength_eq X i).symm next X.raw z).trans
      (congrArg (Quotient.mk _) ((writerCircleLengthPhysicalEquiv σ (distinctBaseLength_eq X i).symm).symm_apply_apply x))
  exact congrArg Sum.inl ((congrArg E hD).trans hE)


theorem distinctWriterCircleQuotientEquiv_fresh (next : B→ B) (j u : Fin 2) :
    distinctWriterCircleQuotientEquiv σ κ X i hne π next
      (Quotient.mk _ (SelectedCircles.cleanFreshCircle σ X.length b c hbc p q j u))=
      .inr (CompressedLiftGram.gramCorePathNewCoordinateLabel π (j,u)) := by
  unfold distinctWriterCircleQuotientEquiv
  erw [Equiv.trans_apply,writerCircleRawClassEquiv_mk]
  erw [Equiv.trans_apply,SelectedCircles.insertedCircleQuotientEquiv_fresh]
  rfl

end Distinct

section Open
variable (σ : B→ FramedShape) (κ : B→ Fin 3)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (hs : X.source i=X.target i) (π : Equiv.Perm (Fin 2))
local notation "b" => openWriterCopy X i
local notation "A" => cleanActiveOpenWriterBoundary (retainedDegree σ κ) (retainedAttachment σ)
  X.length X.raw X.labels i (openWriterCopyEq X i hs)

theorem openWriterRowQuotientEquiv_old
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length) :
    openWriterRowQuotientEquiv σ κ X i hs π
      (Quotient.mk _ (OpenCircles.cleanOldRow σ X.length b A
        (writerRowLengthPhysicalEquiv σ (setLength_current X.length b) x)))=
      .inl (Quotient.mk _ x) := by
  unfold openWriterRowQuotientEquiv
  erw [Equiv.trans_apply,writerRowRawClassEquiv_mk]
  erw [Equiv.trans_apply,OpenCircles.insertedRowQuotientEquiv_old]
  let z := writerRowLengthPhysicalEquiv σ (setLength_current X.length b) x
  let E := writerRowLengthClassEquiv σ κ (setLength_current X.length b) X.raw
  let D := writerRowRawClassEquiv σ κ (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b (X.length b)) (cleanActiveOpenWriterRaw_eq (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw X.labels i).symm
  change Sum.inl (E (D (Quotient.mk _ z)))=Sum.inl (Quotient.mk _ x)
  have hD : D (Quotient.mk _ z)=Quotient.mk _ z :=
    writerRowRawClassEquiv_mk σ κ (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b (X.length b)) (cleanActiveOpenWriterRaw_eq (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw X.labels i).symm z
  have hE : E (Quotient.mk _ z)=Quotient.mk _ x :=
    (writerRowLengthClassEquiv_mk σ κ (setLength_current X.length b) X.raw z).trans
      (congrArg (Quotient.mk _) ((writerRowLengthPhysicalEquiv σ (setLength_current X.length b)).symm_apply_apply x))
  exact congrArg Sum.inl ((congrArg E hD).trans hE)


theorem openWriterRowQuotientEquiv_fresh (j : Fin 2) :
    openWriterRowQuotientEquiv σ κ X i hs π
      (Quotient.mk _ (OpenCircles.cleanFreshRow σ X.length b A j))=.inr 0 := by
  unfold openWriterRowQuotientEquiv
  erw [Equiv.trans_apply,writerRowRawClassEquiv_mk]
  erw [Equiv.trans_apply,OpenCircles.insertedRowQuotientEquiv_fresh]
  rfl


theorem openWriterCircleQuotientEquiv_old (next : B→ B) (x : CircleAt σ X.length) :
    openWriterCircleQuotientEquiv σ κ X i hs π next
      (Quotient.mk _ (OpenCircles.cleanOldCircle σ X.length b (A).layout
        (writerCircleLengthPhysicalEquiv σ (setLength_current X.length b) x)))=
      .inl (Quotient.mk _ x) := by
  unfold openWriterCircleQuotientEquiv
  erw [Equiv.trans_apply,writerCircleRawClassEquiv_mk]
  erw [Equiv.trans_apply,Equiv.trans_apply,OpenCircles.insertedCircleQuotientEquiv_old]
  let z := writerCircleLengthPhysicalEquiv σ (setLength_current X.length b) x
  let E := writerCircleLengthClassEquiv σ κ (setLength_current X.length b) next X.raw
  let D := writerCircleRawClassEquiv σ κ (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b (X.length b)) next (cleanActiveOpenWriterRaw_eq (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw X.labels i).symm
  change Sum.inl (E (D (Quotient.mk _ z)))=Sum.inl (Quotient.mk _ x)
  have hD : D (Quotient.mk _ z)=Quotient.mk _ z :=
    writerCircleRawClassEquiv_mk σ κ (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b (X.length b)) next (cleanActiveOpenWriterRaw_eq (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw X.labels i).symm z
  have hE : E (Quotient.mk _ z)=Quotient.mk _ x :=
    (writerCircleLengthClassEquiv_mk σ κ (setLength_current X.length b) next X.raw z).trans
      (congrArg (Quotient.mk _) ((writerCircleLengthPhysicalEquiv σ (setLength_current X.length b)).symm_apply_apply x))
  exact congrArg Sum.inl ((congrArg E hD).trans hE)


set_option maxHeartbeats 800000 in
theorem openWriterCircleQuotientEquiv_fresh (next : B→ B) (j u : Fin 2) :
    openWriterCircleQuotientEquiv σ κ X i hs π next
      (Quotient.mk _ (OpenCircles.cleanFreshCircle σ X.length b (A).layout j u))=
      .inr ((primaryCirclePortEquiv π (writeOpenPrimary X i hs)).symm
        (CompressedLiftGram.gramCorePathNewCoordinateLabel π (j,u))) := by
  unfold openWriterCircleQuotientEquiv
  erw [Equiv.trans_apply,writerCircleRawClassEquiv_mk]
  erw [Equiv.trans_apply,Equiv.trans_apply,OpenCircles.insertedCircleQuotientEquiv_fresh]
  rfl


theorem openWriterCircleQuotientEquiv_primary (next : B→ B) (u : Fin 2) :
    openWriterCircleQuotientEquiv σ κ X i hs π next
      (Quotient.mk _ (OpenCircles.cleanFreshCircle σ X.length b (A).layout
        (writeOpenPrimary X i hs) u))=.inr u := by
  rw [openWriterCircleQuotientEquiv_fresh]
  rw [←primaryCirclePortEquiv_apply,Equiv.symm_apply_apply]
end Open
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `writer_compact_proper` -/

section

/-! Full numerical Gram/outer properness through the SAME genuine
intrinsic writer circle chart used by the global reconstruction. Only
old numeric labels and one injective fresh pair remain. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N d : ℕ}

omit [Fintype B] in
theorem compactPortProperAt_rawClassEquiv (σ : B → FramedShape) (κ : B → Fin 3)
    (L : B ⊕ B → ℕ) (next : B → B)
    {P Q : MultiWalkSource.RawPairing (retainedDegree σ κ) L} (h : P = Q)
    (g : Quotient (circleSetoidAt σ κ L next Q) → Fin d) :
    CompactPortProperAt σ κ L next Q g ↔
      CompactPortProperAt σ κ L next P (fun z => g (writerCircleRawClassEquiv σ κ L next h z)) := by
  cases h
  rfl

omit [Fintype B] in
theorem compactPortProperAt_lengthClassEquiv (σ : B → FramedShape) (κ : B → Fin 3)
    {L M : B ⊕ B → ℕ} (h : L = M) (next : B → B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (g : Quotient (circleSetoidAt σ κ L next P) → Fin d) :
    CompactPortProperAt σ κ M next (rawLengthCast (retainedDegree σ κ) h P)
      (fun z => g (writerCircleLengthClassEquiv σ κ h next P z)) ↔
      CompactPortProperAt σ κ L next P g := by
  cases h
  rfl

private theorem splitLabel_composition {A₀ A₁ C₀ C₁ Z : Type}
    (E₀ : A₀ ≃ A₁) (E₁ : A₁ ≃ C₀ ⊕ Fin 2) (E₂ : C₀ ≃ C₁)
    (old : C₁ → Z) (fresh : Fin 2 → Z) (z : A₀) :
    Sum.elim old fresh ((E₀.trans (E₁.trans (Equiv.sumCongr E₂ (Equiv.refl _)))) z) =
      Sum.elim (fun x => old (E₂ x)) fresh (E₁ (E₀ z)) := by
  change Sum.elim old fresh (Sum.map E₂ id (E₁ (E₀ z))) = _
  exact Sum.elim_map

private theorem splitLabel_port_composition {A₀ A₁ C₀ C₁ Z : Type}
    (E₀ : A₀ ≃ A₁) (E₁ : A₁ ≃ C₀ ⊕ Fin 2) (E₂ : C₀ ≃ C₁)
    (port : Equiv.Perm (Fin 2)) (old : C₁ → Z) (fresh : Fin 2 → Z) (z : A₀) :
    Sum.elim old fresh
      ((E₀.trans ((E₁.trans (Equiv.sumCongr E₂ (Equiv.refl _))).trans
        (Equiv.sumCongr (Equiv.refl _) port))) z) =
      Sum.elim (fun x => old (E₂ x)) (fun u => fresh (port u)) (E₁ (E₀ z)) := by
  change Sum.elim old fresh (Sum.map id port (Sum.map E₂ id (E₁ (E₀ z)))) = _
  rw [Sum.elim_map,Sum.elim_map]
  rfl

section Distinct
variable (σ : B → FramedShape) (κ : B → Fin 3)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (hne : X.DistinctAt i) (π : Equiv.Perm (Fin 2)) (next : B → B)
local notation "b" => distinctSource X i
local notation "c" => distinctTarget X i
local notation "hbc" => distinctCopies_ne X i hne
local notation "e" => distinctSourceEdge X i
local notation "f" => distinctTargetEdge X i
local notation "side" => distinctBaseSide X i hne
local notation "P" => distinctStationaryRaw X i hne
local notation "lo" => distinctBaseLength X i
local notation "P₀" => distinctBaseRaw X i hne
local notation "Y" => distinctWrite X i hne π
local notation "Q" => MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) X.length b c hbc
  (X.length b + 1) (X.length c + 1)
  (StationaryTwoWalkSource.rawInsert
    (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) X.length b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)

 theorem distinctWriter_compact_port_proper_split
    (old : WriterCircleClass σ κ next X → Fin d) (fresh : Fin 2 → Fin d) :
    CompactPortProperAt σ κ (Y).length next (Y).raw
      (fun z => Sum.elim old fresh (distinctWriterCircleQuotientEquiv σ κ X i hne π next z)) ↔
      CompactPortProperAt σ κ X.length next X.raw old ∧ Function.Injective fresh := by
  have hraw : (Y).raw = Q := by
    change distinctWriteRaw X i hne π = _
    unfold distinctWriteRaw MultiWalkSource.TwoWalk.rawInsert distinctBaseRaw
    rw [Equiv.symm_apply_apply]
  let EB := (writerCircleRawClassEquiv σ κ lo next (distinctBaseRaw_eq X i hne)).trans
    (writerCircleLengthClassEquiv σ κ (distinctBaseLength_eq X i).symm next X.raw)
  let EI := SelectedCircles.insertedCircleQuotientEquiv σ κ X.length b c hbc next
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P
  let gQ : Quotient (circleSetoidAt σ κ (Y).length next Q) → Fin d :=
    fun z => Sum.elim (fun x => old (EB x)) fresh (EI z)
  have hupper := (compactPortProperAt_rawClassEquiv σ κ (Y).length next hraw gQ).symm
  have hlower : CompactPortProperAt σ κ lo next P₀ (fun z => old (EB z)) ↔
      CompactPortProperAt σ κ X.length next X.raw old := by
    exact (compactPortProperAt_rawClassEquiv σ κ lo next (distinctBaseRaw_eq X i hne)
      (fun z => old (writerCircleLengthClassEquiv σ κ (distinctBaseLength_eq X i).symm next X.raw z))).symm.trans
      (compactPortProperAt_lengthClassEquiv σ κ (distinctBaseLength_eq X i).symm next X.raw old)
  have hlocal := SelectedCircles.clean_compact_port_proper_iff σ κ X.length b c hbc e f side π P next gQ
  have ho : SelectedCircles.cleanSourceOldCircleLabels σ κ X.length b c hbc e f side π P next gQ =
      fun z => old (EB z) := by
    funext z
    dsimp only [SelectedCircles.cleanSourceOldCircleLabels,gQ]
    erw [(EI).apply_symm_apply]
    rfl
  have hf : SelectedCircles.cleanSourceFreshCircleLabels σ κ X.length b c hbc e f side π P next gQ =
      fresh := by
    funext u
    dsimp only [SelectedCircles.cleanSourceFreshCircleLabels,gQ]
    erw [(EI).apply_symm_apply]
    rfl
  rw [ho,hf] at hlocal
  have hlabel :
      (fun z => Sum.elim old fresh (distinctWriterCircleQuotientEquiv σ κ X i hne π next z)) =
        (fun z => gQ (writerCircleRawClassEquiv σ κ (Y).length next hraw z)) := by
    funext z
    exact splitLabel_composition
      (writerCircleRawClassEquiv σ κ (Y).length next hraw) EI EB old fresh z
  rw [hlabel]
  exact hupper.trans (hlocal.trans (and_congr hlower Iff.rfl))
end Distinct

section Open
variable (σ : B → FramedShape) (κ : B → Fin 3)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (hs : X.source i = X.target i) (π : Equiv.Perm (Fin 2)) (next : B → B)
local notation "b" => openWriterCopy X i
local notation "n" => X.length b
local notation "A" => cleanActiveOpenWriterBoundary (retainedDegree σ κ) (retainedAttachment σ)
  X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "P" => cleanActiveOpenWriterRaw (retainedDegree σ κ) (retainedAttachment σ)
  X.length X.raw X.labels i
local notation "lo" => CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b n
local notation "P₀" => MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) X.length b n P
local notation "Y" => writeOpen X i hs π
local notation "Q" => MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) X.length b (n + 2)
  (StationaryGramSource.OpenClean.cleanRawInsert
    (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) X.length b)
    (FiniteOpenDoubleGap.Boundary.layout A) (FiniteOpenDoubleGap.Boundary.side A) π P)

 theorem openWriter_compact_port_proper_split
    (old : WriterCircleClass σ κ next X → Fin d) (fresh : Fin 2 → Fin d) :
    CompactPortProperAt σ κ (Y).length next (Y).raw
      (fun z => Sum.elim old fresh (openWriterCircleQuotientEquiv σ κ X i hs π next z)) ↔
      CompactPortProperAt σ κ X.length next X.raw old ∧ Function.Injective fresh := by
  have hraw : (Y).raw = Q := by
    change MultiWalkSource.OpenClean.rawInsert (retainedDegree σ κ) X.length b
      (A).layout (A).side π
      (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) X.length b n P) = _
    unfold MultiWalkSource.OpenClean.rawInsert
    exact congrArg
      (fun P₁ : StationaryGramSource.RawPairing
          (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) X.length b) n =>
        MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) X.length b (n+2)
          (StationaryGramSource.OpenClean.cleanRawInsert
            (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) X.length b)
            (A).layout (A).side π P₁))
      ((MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) X.length b n).symm_apply_apply P)
  let EB := (writerCircleRawClassEquiv σ κ lo next
    (cleanActiveOpenWriterRaw_eq (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i).symm).trans
    (writerCircleLengthClassEquiv σ κ (setLength_current X.length b) next X.raw)
  let EI := OpenCircles.insertedCircleQuotientEquiv σ κ X.length b next (A).layout (A).side π P
  let port := (primaryCirclePortEquiv π (writeOpenPrimary X i hs)).symm
  let gQ : Quotient (circleSetoidAt σ κ (Y).length next Q) → Fin d :=
    fun z => Sum.elim (fun x => old (EB x)) (fun u => fresh (port u)) (EI z)
  have hupper := (compactPortProperAt_rawClassEquiv σ κ (Y).length next hraw gQ).symm
  have hlower : CompactPortProperAt σ κ lo next P₀ (fun z => old (EB z)) ↔
      CompactPortProperAt σ κ X.length next X.raw old := by
    exact (compactPortProperAt_rawClassEquiv σ κ lo next
      (cleanActiveOpenWriterRaw_eq (retainedDegree σ κ) (retainedAttachment σ)
        X.length X.raw X.labels i).symm
      (fun z => old (writerCircleLengthClassEquiv σ κ (setLength_current X.length b) next X.raw z))).symm.trans
      (compactPortProperAt_lengthClassEquiv σ κ (setLength_current X.length b) next X.raw old)
  have hlocal := OpenCircles.clean_compact_port_proper_iff σ κ X.length b next
    (A).layout (A).side π P gQ
  have ho : (fun z => gQ ((EI).symm (.inl z))) = fun z => old (EB z) := by
    funext z
    dsimp only [gQ]
    erw [(EI).apply_symm_apply]
    rfl
  have hf : (fun u : Fin 2 => gQ ((EI).symm (.inr u))) = fun u => fresh (port u) := by
    funext u
    dsimp only [gQ]
    erw [(EI).apply_symm_apply]
    rfl
  rw [ho,hf] at hlocal
  have hinj : Function.Injective (fun u => fresh (port u)) ↔ Function.Injective fresh := by
    constructor
    · intro h x y hxy
      have hh := h (show fresh (port (port.symm x)) = fresh (port (port.symm y)) by
        simpa only [Equiv.apply_symm_apply] using hxy)
      exact port.symm.injective hh
    · intro h
      exact h.comp port.injective
  have hlabel :
      (fun z => Sum.elim old fresh (openWriterCircleQuotientEquiv σ κ X i hs π next z)) =
        (fun z => gQ (writerCircleRawClassEquiv σ κ (Y).length next hraw z)) := by
    funext z
    exact splitLabel_port_composition
      (writerCircleRawClassEquiv σ κ (Y).length next hraw) EI EB port old fresh z
  rw [hlabel]
  exact hupper.trans (hlocal.trans (and_congr hlower hinj))
end Open
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `writer_fresh_ports` -/

section

/-! The fresh physical coordinate gauge is computed from the true
last writer, including deterministic OPEN endpoint sorting. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}

noncomputable def writerFreshPortEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (j : Fin 2) : Equiv.Perm (Fin 2) :=
  if h : X.DistinctAt i then primaryCirclePortEquiv π j else
    (primaryCirclePortEquiv π
      ((cleanActiveOpenWriterOrder (retainedDegree σ κ) (retainedAttachment σ)
        X.length X.raw X.labels i (openWriterCopyEq X i (not_not.mp h))).symm j)).trans
      (primaryCirclePortEquiv π (writeOpenPrimary X i (not_not.mp h))).symm

theorem writerFreshPortEquiv_distinct (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (j : Fin 2) (h : X.DistinctAt i) :
    writerFreshPortEquiv σ κ X i π j=primaryCirclePortEquiv π j := by
  unfold writerFreshPortEquiv
  rw [dite_eq_left h]

theorem writerFreshPortEquiv_open (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (j : Fin 2) (hs : X.source i=X.target i) :
    writerFreshPortEquiv σ κ X i π j=
      (primaryCirclePortEquiv π
        ((cleanActiveOpenWriterOrder (retainedDegree σ κ) (retainedAttachment σ)
          X.length X.raw X.labels i (openWriterCopyEq X i hs)).symm j)).trans
        (primaryCirclePortEquiv π (writeOpenPrimary X i hs)).symm := by
  have hn : ¬X.DistinctAt i := fun h=>h hs
  unfold writerFreshPortEquiv
  rw [dite_eq_right hn]

theorem writerFreshPortEquiv_primary (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    writerFreshPortEquiv σ κ X i π 0 u=u := by
  by_cases h : X.DistinctAt i
  · rw [writerFreshPortEquiv_distinct σ κ X i π 0 h]
    rfl
  · rw [writerFreshPortEquiv_open σ κ X i π 0 (not_not.mp h)]
    change (primaryCirclePortEquiv π (writeOpenPrimary X i (not_not.mp h))).symm
      (primaryCirclePortEquiv π (writeOpenPrimary X i (not_not.mp h)) u)=u
    exact Equiv.symm_apply_apply _ u

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
