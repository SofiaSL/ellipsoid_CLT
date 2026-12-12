import graph.vertical.root.pair.intrinsic.writer_normalized_circles
import graph.vertical.root.pair.clean.stream_dimension
import graph.vertical.root.pair.open.clean_compact_port_transport
import graph.vertical.root.pair.selected.clean
import graph.vertical.root.pair.intrinsic.writer
import graph.vertical.root.pair.compact.port_pairs

/-!
# Global extension maps

This module collects the following parts, each in its own section:

- `writer_unit_circles`: Literal primary-circle transport through the actual last writer. All intrinsic indices are the same original strand and ordinal; the only casts below are actual State/length equality transports.
- `writer_unit_rows`: The actual intrinsic row coordinates commute with the true last writer. The old chronological ordinal is retained and the new last coordinate is its primary fresh physical row, in both actual branches
- `global_reindex`: The actual intrinsic unit index split supplies a single concrete coproduct routing for global row classes, full circle classes, physical carriers, and all original Gram edges. No new history field is 
- `global_witness_base`: A joint output witness for the true clean-stream relation. Its maps and their complete mk/copy/primary/properness laws live in ONE record. This file constructs only the genuine zero-unit case; no glob
- `global_extension_maps`: Four coherent actual last-writer extensions of one lower witness. The exact same unit reindex controls physical and quotient charts.
-/

/-! ## `writer_unit_circles` -/

section

/-! Literal primary-circle transport through the actual last writer.
All intrinsic indices are the same original strand and ordinal; the
only casts below are actual State/length equality transports. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource CompressedLiftGram
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}

noncomputable def writerUnitStateEquiv (σ : B→ FramedShape) (κ : B→ Fin 3)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y) :
    IntrinsicUnit X≃IntrinsicUnit Y := by
  cases h
  exact Equiv.refl _

theorem writerUnitStateEquiv_eq (σ : B→ FramedShape) (κ : B→ Fin 3)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y)
    (z : IntrinsicUnit X) (w : IntrinsicUnit Y) (hs : w.1=z.1) (hv : w.2.val=z.2.val) :
    writerUnitStateEquiv σ κ h z=w := by
  cases h
  change z=w
  rcases z with ⟨j,k⟩
  rcases w with ⟨j',k'⟩
  change j'=j at hs
  subst j'
  exact congrArg (Sigma.mk j) (Fin.ext hv.symm)

theorem writerUnitCircle_state (σ : B→ FramedShape) (κ : B→ Fin 3)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y)
    (z : IntrinsicUnit X) (u : Fin 2) :
    writerStateCirclePhysicalEquiv σ κ h (unitCircle σ κ X z u)=
      unitCircle σ κ Y (writerUnitStateEquiv σ κ h z) u := by
  cases h
  rfl

omit [Fintype B] in
private theorem circleLength_gram (σ : B→ FramedShape)
    {L M : B⊕B→ℕ} (h : L=M) (a : MultiWalkSource.Edge L) (u : Fin 2) :
    writerCircleLengthPhysicalEquiv σ h (gramCircleAt σ L a u)=
      gramCircleAt σ M (edgeLengthCast h a) u := by
  cases h
  rfl

omit [Fintype B] in
private theorem selectedOldCircle_gram {n k : ℕ} (σ : B→ FramedShape)
    (L : B⊕B→ℕ) (b c : B⊕B) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (a : MultiWalkSource.Edge (SchurSourcePhysical.TwoWalk.setLengths L b c n k)) (u : Fin 2) :
    SelectedCircles.cleanOldCircle σ L b c hbc p q (gramCircleAt σ _ a u)=
      gramCircleAt σ _ (SchurSourcePhysical.TwoWalk.cleanOldEdge L b c hbc p q a) u := by
  exact SelectedCircles.cleanOldCircle_gram σ L b c hbc p q a u

section Branches
variable (σ : B→ FramedShape) (κ : B→ Fin 3)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (π : Equiv.Perm (Fin 2))

private theorem distinctUnitCircle_old (h : X.DistinctAt i) (z : IntrinsicUnit X) (u : Fin 2) :
    unitCircle σ κ (distinctWrite X i h π)
      ⟨z.1,⟨z.2.val,by have hz:=z.2.isLt;rw [distinctWrite_units];omega⟩⟩ u=
      distinctWriterPhysicalCircleEquiv σ κ X i h π (.inl (unitCircle σ κ X z u)) := by
  change gramCircleAt σ _ (unitCell (distinctWrite X i h π) _).val u=_
  rw [unitCell_distinctWrite_old,distinctWriteOldEdge_val]
  rw [distinctWriterPhysicalCircleEquiv_old]
  change _=SelectedCircles.cleanOldCircle σ X.length (distinctSource X i) (distinctTarget X i)
    (distinctCopies_ne X i h) _ _
    (writerCircleLengthPhysicalEquiv σ (distinctBaseLength_eq X i).symm
      (gramCircleAt σ X.length (unitCell X z).val u))
  rw [circleLength_gram]
  exact (selectedOldCircle_gram σ X.length _ _ _ _ _ _ u).symm

private theorem openUnitCircle_old (h : X.source i=X.target i) (z : IntrinsicUnit X) (u : Fin 2) :
    unitCircle σ κ (writeOpen X i h π)
      ⟨z.1,⟨z.2.val,by have hz:=z.2.isLt;rw [writeOpen_units];omega⟩⟩ u=
      openWriterPhysicalCircleEquiv σ κ X i h π (.inl (unitCircle σ κ X z u)) := by
  change gramCircleAt σ _ (unitCell (writeOpen X i h π) _).val u=_
  rw [unitCell_writeOpen_old,writeOpenOldEdge_val,openWriterPhysicalCircleEquiv_old]
  have he : (cleanActiveOpenWriterCleanEquiv (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (unitCell X z)).val=
      edgeLengthCast (MultiWalkSource.setLength_current X.length (openWriterCopy X i))
        (unitCell X z).val := by
    simp only [cleanActiveOpenWriterCleanEquiv,Equiv.trans_apply,cleanEdgeRawEqEquiv_val,cleanEdgeLengthCast_val]
    rfl
  rw [he]
  change _=OpenCircles.cleanOldCircle σ X.length (openWriterCopy X i) _
    (writerCircleLengthPhysicalEquiv σ
      (MultiWalkSource.setLength_current X.length (openWriterCopy X i))
      (gramCircleAt σ X.length (unitCell X z).val u))
  rw [circleLength_gram]
  exact (OpenCircles.cleanOldCircle_gram σ X.length (openWriterCopy X i)
    (cleanActiveOpenWriterBoundary (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (openWriterCopyEq X i h)).layout
    (edgeLengthCast (MultiWalkSource.setLength_current X.length (openWriterCopy X i))
      (unitCell X z).val) u).symm

private theorem distinctUnitCircle_new (h : X.DistinctAt i) (u : Fin 2) :
    gramCircleAt σ (distinctWrite X i h π).length ((distinctWrite X i h π).last i).val u=
      distinctWriterPhysicalCircleEquiv σ κ X i h π (.inr (0,u)) := by
  rw [distinctWrite_last,distinctWriterPhysicalCircleEquiv_fresh]
  rfl

private theorem openUnitCircle_new (h : X.source i=X.target i) (u : Fin 2) :
    gramCircleAt σ (writeOpen X i h π).length ((writeOpen X i h π).last i).val u=
      openWriterPhysicalCircleEquiv σ κ X i h π (.inr (0,u)) := by
  rw [writeOpen_last,openWriterPhysicalCircleEquiv_fresh]
  rfl

/-- The actual old intrinsic coordinate is the literal old physical circle. -/
theorem unitCircle_writtenOld (z : IntrinsicUnit X) (u : Fin 2) :
    unitCircle σ κ (unitWritten X i π) (writeOldUnit X i π z) u=
      writerOldPhysicalCircle σ κ X i π (unitCircle σ κ X z u) := by
  by_cases h : X.DistinctAt i
  · let Z:=distinctWrite X i h π
    let z0 : IntrinsicUnit Z:=⟨z.1,⟨z.2.val,by have hz:=z.2.isLt;rw [distinctWrite_units];omega⟩⟩
    have hs : Z=unitWritten X i π:=(unitEquiv_apply_distinct i π X h).symm
    have hi:=writerUnitStateEquiv_eq σ κ hs z0 (writeOldUnit X i π z) rfl rfl
    have ht:=writerUnitCircle_state σ κ hs z0 u
    rw [hi] at ht
    exact ht.symm.trans ((congrArg (writerStateCirclePhysicalEquiv σ κ hs)
      (distinctUnitCircle_old σ κ X i π h z u)).trans (by
        unfold writerOldPhysicalCircle unitWriterPhysicalCircleEquiv
        rw [dite_eq_left h]
        rfl))
  · have hsame : X.source i=X.target i:=not_not.mp h
    let Z:=writeOpen X i hsame π
    let z0 : IntrinsicUnit Z:=⟨z.1,⟨z.2.val,by have hz:=z.2.isLt;rw [writeOpen_units];omega⟩⟩
    have hs : Z=unitWritten X i π:=(unitEquiv_apply_same i π X hsame).symm
    have hi:=writerUnitStateEquiv_eq σ κ hs z0 (writeOldUnit X i π z) rfl rfl
    have ht:=writerUnitCircle_state σ κ hs z0 u
    rw [hi] at ht
    exact ht.symm.trans ((congrArg (writerStateCirclePhysicalEquiv σ κ hs)
      (openUnitCircle_old σ κ X i π hsame z u)).trans (by
        unfold writerOldPhysicalCircle unitWriterPhysicalCircleEquiv
        rw [dite_eq_right h]
        rfl))

private theorem writerLastCircle_state {Y Z : RawCleanUnitState
    (retainedDegree σ κ) (retainedAttachment σ) N} (h : Y=Z) (u : Fin 2) :
    writerStateCirclePhysicalEquiv σ κ h (gramCircleAt σ Y.length (Y.last i).val u)=
      gramCircleAt σ Z.length (Z.last i).val u := by
  cases h
  rfl

/-- The new intrinsic coordinate is the literal primary fresh circle. -/
theorem unitCircle_writtenNew (u : Fin 2) :
    unitCircle σ κ (unitWritten X i π) (writeNewUnit X i π) u=
      writerFreshPhysicalCircle σ κ X i π 0 u := by
  change gramCircleAt σ _ (unitCell (unitWritten X i π) (writeNewUnit X i π)).val u=_
  rw [unitCell_writtenNew]
  by_cases h : X.DistinctAt i
  · have hs := (unitEquiv_apply_distinct i π X h).symm
    exact (writerLastCircle_state σ κ i hs u).symm.trans
      ((congrArg (writerStateCirclePhysicalEquiv σ κ hs) (distinctUnitCircle_new σ κ X i π h u)).trans (by
        unfold writerFreshPhysicalCircle unitWriterPhysicalCircleEquiv
        rw [dite_eq_left h]
        rfl))
  · have hsame : X.source i=X.target i:=not_not.mp h
    have hs := (unitEquiv_apply_same i π X hsame).symm
    exact (writerLastCircle_state σ κ i hs u).symm.trans
      ((congrArg (writerStateCirclePhysicalEquiv σ κ hs) (openUnitCircle_new σ κ X i π hsame u)).trans (by
        unfold writerFreshPhysicalCircle unitWriterPhysicalCircleEquiv
        rw [dite_eq_right h]
        rfl))
end Branches
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `writer_unit_rows` -/

section

/-! The actual intrinsic row coordinates commute with the true last writer.
The old chronological ordinal is retained and the new last coordinate is
its primary fresh physical row, in both actual branches. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource CompressedLiftGram
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}

private theorem writerUnitRow_state (σ : B→ FramedShape) (κ : B→ Fin 3)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X=Y)
    (z : IntrinsicUnit X) :
    writerStateRowPhysicalEquiv σ κ h (unitRow X z)=
      unitRow Y (writerUnitStateEquiv σ κ h z) := by
  cases h
  rfl

section Writer
variable (σ : B→ FramedShape) (κ : B→ Fin 3)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (π : Equiv.Perm (Fin 2))

theorem unitRow_writtenOld (z : IntrinsicUnit X) :
    unitRow (unitWritten X i π) (writeOldUnit X i π z)=
      writerOldPhysicalRow σ κ X i π (unitRow X z) := by
  by_cases h : X.DistinctAt i
  · let Z:=distinctWrite X i h π
    let z0 : IntrinsicUnit Z:=⟨z.1,⟨z.2.val,by have hz:=z.2.isLt;rw [distinctWrite_units];omega⟩⟩
    have hs : Z=unitWritten X i π:=(unitEquiv_apply_distinct i π X h).symm
    have hi:=writerUnitStateEquiv_eq σ κ hs z0 (writeOldUnit X i π z) rfl rfl
    have ht:=writerUnitRow_state σ κ hs z0
    rw [hi] at ht
    exact ht.symm.trans ((congrArg (writerStateRowPhysicalEquiv σ κ hs)
      (distinctUnitRow_old σ κ X i π h z)).trans (by
        unfold writerOldPhysicalRow unitWriterPhysicalRowEquiv
        rw [dite_eq_left h]
        rfl))
  · have hsame : X.source i=X.target i:=not_not.mp h
    let Z:=writeOpen X i hsame π
    let z0 : IntrinsicUnit Z:=⟨z.1,⟨z.2.val,by have hz:=z.2.isLt;rw [writeOpen_units];omega⟩⟩
    have hs : Z=unitWritten X i π:=(unitEquiv_apply_same i π X hsame).symm
    have hi:=writerUnitStateEquiv_eq σ κ hs z0 (writeOldUnit X i π z) rfl rfl
    have ht:=writerUnitRow_state σ κ hs z0
    rw [hi] at ht
    exact ht.symm.trans ((congrArg (writerStateRowPhysicalEquiv σ κ hs)
      (openUnitRow_old σ κ X i π hsame z)).trans (by
        unfold writerOldPhysicalRow unitWriterPhysicalRowEquiv
        rw [dite_eq_right h]
        rfl))

private theorem writerLastRow_state {Y Z : RawCleanUnitState
    (retainedDegree σ κ) (retainedAttachment σ) N} (h : Y=Z) :
    writerStateRowPhysicalEquiv σ κ h (endpointRow Y.length (Y.last i).val 0)=
      endpointRow Z.length (Z.last i).val 0 := by
  cases h
  rfl

theorem unitRow_writtenNew :
    unitRow (unitWritten X i π) (writeNewUnit X i π)=
      writerFreshPhysicalRow σ κ X i π 0 := by
  change endpointRow _ (unitCell (unitWritten X i π) (writeNewUnit X i π)).val 0=_
  rw [unitCell_writtenNew]
  by_cases h : X.DistinctAt i
  · have hs := (unitEquiv_apply_distinct i π X h).symm
    exact (writerLastRow_state σ κ i hs).symm.trans
      ((congrArg (writerStateRowPhysicalEquiv σ κ hs) (distinctUnitRow_new σ κ X i π h)).trans (by
        unfold writerFreshPhysicalRow unitWriterPhysicalRowEquiv
        rw [dite_eq_left h]
        rfl))
  · have hsame : X.source i=X.target i:=not_not.mp h
    have hs := (unitEquiv_apply_same i π X hsame).symm
    exact (writerLastRow_state σ κ i hs).symm.trans
      ((congrArg (writerStateRowPhysicalEquiv σ κ hs) (openUnitRow_new σ κ X i π hsame)).trans (by
        unfold writerFreshPhysicalRow unitWriterPhysicalRowEquiv
        rw [dite_eq_right h]
        rfl))
end Writer
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `global_reindex` -/

section

/-! The actual intrinsic unit index split supplies a single concrete
coproduct routing for global row classes, full circle classes, physical
carriers, and all original Gram edges. No new history field is introduced. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}
variable (σ : B → FramedShape) (κ : B → Fin 3)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (π : Equiv.Perm (Fin 2))

noncomputable def writerUnitProductEquiv (V : Type) :
    (IntrinsicUnit X × V) ⊕ V ≃ IntrinsicUnit (unitWritten X i π) × V :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueProd V (Fin 1)).symm).trans
    ((Equiv.sumProdDistrib (IntrinsicUnit X) (Fin 1) V).symm.trans
      (Equiv.prodCongr (writeUnitEquiv X i π) (Equiv.refl _)))

@[simp] theorem writerUnitProductEquiv_old (V : Type) (z : IntrinsicUnit X) (v : V) :
    writerUnitProductEquiv σ κ X i π V (.inl (z,v)) = (writeOldUnit X i π z,v) := rfl

@[simp] theorem writerUnitProductEquiv_fresh (V : Type) (v : V) :
    writerUnitProductEquiv σ κ X i π V (.inr v) = (writeNewUnit X i π,v) := rfl

noncomputable def writerUnitSumEquiv (T : Type) :
    (T ⊕ IntrinsicUnit X) ⊕ Fin 1 ≃ T ⊕ IntrinsicUnit (unitWritten X i π) :=
  (Equiv.sumAssoc T (IntrinsicUnit X) (Fin 1)).trans
    (Equiv.sumCongr (Equiv.refl _) (writeUnitEquiv X i π))

@[simp] theorem writerUnitSumEquiv_terminal (T : Type) (t : T) :
    writerUnitSumEquiv σ κ X i π T (.inl (.inl t)) = .inl t := rfl

@[simp] theorem writerUnitSumEquiv_old (T : Type) (z : IntrinsicUnit X) :
    writerUnitSumEquiv σ κ X i π T (.inl (.inr z)) = .inr (writeOldUnit X i π z) := rfl

@[simp] theorem writerUnitSumEquiv_fresh (T : Type) (j : Fin 1) :
    writerUnitSumEquiv σ κ X i π T (.inr j) = .inr (writeNewUnit X i π) := rfl

noncomputable def writerCoordinateSumEquiv (T V : Type) :
    (T ⊕ (IntrinsicUnit X × V)) ⊕ V ≃ T ⊕ (IntrinsicUnit (unitWritten X i π) × V) :=
  (Equiv.sumAssoc T (IntrinsicUnit X × V) V).trans
    (Equiv.sumCongr (Equiv.refl _) (writerUnitProductEquiv σ κ X i π V))

@[simp] theorem writerCoordinateSumEquiv_terminal (T V : Type) (t : T) :
    writerCoordinateSumEquiv σ κ X i π T V (.inl (.inl t)) = .inl t := rfl

@[simp] theorem writerCoordinateSumEquiv_old (T V : Type) (z : IntrinsicUnit X) (v : V) :
    writerCoordinateSumEquiv σ κ X i π T V (.inl (.inr (z,v))) =
      .inr (writeOldUnit X i π z,v) := rfl

@[simp] theorem writerCoordinateSumEquiv_fresh (T V : Type) (v : V) :
    writerCoordinateSumEquiv σ κ X i π T V (.inr v) = .inr (writeNewUnit X i π,v) := rfl

noncomputable def terminalUnitSumEquiv (T : Type) (hz : ∀ j, X.units j = 0) :
    T ≃ T ⊕ IntrinsicUnit X where
  toFun := Sum.inl
  invFun
    | .inl t => t
    | .inr z => False.elim (by exact (Nat.not_lt_zero z.2.val) (lt_of_lt_of_eq z.2.isLt (hz z.1)))
  left_inv := fun _ => rfl
  right_inv := by
    intro z
    cases z with
    | inl t => rfl
    | inr z => exact False.elim ((Nat.not_lt_zero z.2.val) (lt_of_lt_of_eq z.2.isLt (hz z.1)))

noncomputable def terminalCoordinateSumEquiv (T V : Type) (hz : ∀ j, X.units j = 0) :
    T ≃ T ⊕ (IntrinsicUnit X × V) where
  toFun := Sum.inl
  invFun
    | .inl t => t
    | .inr z => False.elim (by exact (Nat.not_lt_zero z.1.2.val) (lt_of_lt_of_eq z.1.2.isLt (hz z.1.1)))
  left_inv := fun _ => rfl
  right_inv := by
    intro z
    cases z with
    | inl t => rfl
    | inr z => exact False.elim ((Nat.not_lt_zero z.1.2.val) (lt_of_lt_of_eq z.1.2.isLt (hz z.1.1)))

@[simp] theorem terminalUnitSumEquiv_apply (T : Type) (hz : ∀ j, X.units j = 0) (t : T) :
    terminalUnitSumEquiv σ κ X T hz t = .inl t := rfl

@[simp] theorem terminalCoordinateSumEquiv_apply (T V : Type)
    (hz : ∀ j, X.units j = 0) (t : T) :
    terminalCoordinateSumEquiv σ κ X T V hz t = .inl t := rfl
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `global_witness_base` -/

section

/-! A joint output witness for the true clean-stream relation. Its maps
and their complete mk/copy/primary/properness laws live in ONE record.
This file constructs only the genuine zero-unit case; no global choice,
relation induction, cardinality premise or inverse oracle is introduced. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}

/-- The circle physical fresh coordinate is normalized to its primary
unit coordinate: both endpoint sides have the same class image (z,u).
Every coherence law concerns the four maps stored in THIS witness. -/
structure GlobalCleanWitness (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    (t X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) where
  rowClass : WriterRowClass σ κ X ≃ WriterRowClass σ κ t ⊕ IntrinsicUnit X
  circleClass : WriterCircleClass σ κ next X ≃
    WriterCircleClass σ κ next t ⊕ (IntrinsicUnit X×Fin 2)
  rowPhysical : MultiWalkSource.Row (SourceRows σ) (B⊕B) t.length ⊕ (IntrinsicUnit X×Fin 2) ≃
    MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length
  circlePhysical : CircleAt σ t.length ⊕ (IntrinsicUnit X×(Fin 2×Fin 2)) ≃ CircleAt σ X.length
  row_mk_old : ∀x : MultiWalkSource.Row (SourceRows σ) (B⊕B) t.length,
    rowClass (Quotient.mk _ (rowPhysical (.inl x)))=Sum.inl (Quotient.mk _ x)
  row_mk_fresh : ∀(z : IntrinsicUnit X) (j : Fin 2),
    rowClass (Quotient.mk _ (rowPhysical (.inr (z,j))))=Sum.inr z
  circle_mk_old : ∀c : CircleAt σ t.length,
    circleClass (Quotient.mk _ (circlePhysical (.inl c)))=Sum.inl (Quotient.mk _ c)
  circle_mk_fresh : ∀(z : IntrinsicUnit X) (j u : Fin 2),
    circleClass (Quotient.mk _ (circlePhysical (.inr (z,(j,u)))))=Sum.inr (z,u)
  row_copy_old : ∀x : MultiWalkSource.Row (SourceRows σ) (B⊕B) t.length,
    sourceRowCopyAt σ X.length (rowPhysical (.inl x))=sourceRowCopyAt σ t.length x
  row_copy_fresh : ∀(z : IntrinsicUnit X) (j : Fin 2),
    sourceRowCopyAt σ X.length (rowPhysical (.inr (z,j)))=
      sourceWalkCopy (if j=0 then X.source z.1 else X.target z.1)
  circle_copy_old : ∀c : CircleAt σ t.length,
    sourceCircleCopyAt σ X.length (circlePhysical (.inl c))=sourceCircleCopyAt σ t.length c
  circle_copy_fresh : ∀(z : IntrinsicUnit X) (j u : Fin 2),
    sourceCircleCopyAt σ X.length (circlePhysical (.inr (z,(j,u))))=
      sourceWalkCopy (if j=0 then X.source z.1 else X.target z.1)
  row_primary : ∀z : IntrinsicUnit X,rowPhysical (.inr (z,0))=unitRow X z
  circle_primary : ∀(z : IntrinsicUnit X) (u : Fin 2),
    circlePhysical (.inr (z,(0,u)))=unitCircle σ κ X z u
  compactProper : ∀(d : ℕ) (g : WriterCircleClass σ κ next X→ Fin d),
    CompactPortProperAt σ κ X.length next X.raw g ↔
      CompactPortProperAt σ κ t.length next t.raw (fun q=>g (circleClass.symm (.inl q)))∧
        ∀z : IntrinsicUnit X,Function.Injective (fun u : Fin 2=>g (circleClass.symm (.inr (z,u))))

private theorem globalWitnessNil_unit_false (σ : B→ FramedShape) (κ : B→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (hz : ∀i,X.units i=0) (z : IntrinsicUnit X) : False :=
  (Nat.not_lt_zero z.2.val) (lt_of_lt_of_eq z.2.isLt (hz z.1))

/-- The actual zero-unit constructor proves every witness field. All
fresh cases are empty by the true unit bounds; old maps are literal. -/
noncomputable def globalCleanWitnessNil (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (hz : ∀i,X.units i=0) : GlobalCleanWitness σ κ next X X where
  rowClass := terminalUnitSumEquiv σ κ X (WriterRowClass σ κ X) hz
  circleClass := terminalCoordinateSumEquiv σ κ X (WriterCircleClass σ κ next X) (Fin 2) hz
  rowPhysical := (terminalCoordinateSumEquiv σ κ X
    (MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length) (Fin 2) hz).symm
  circlePhysical := (terminalCoordinateSumEquiv σ κ X (CircleAt σ X.length) (Fin 2×Fin 2) hz).symm
  row_mk_old := by intro x; rfl
  row_mk_fresh := by intro z j; exact (globalWitnessNil_unit_false σ κ X hz z).elim
  circle_mk_old := by intro c; rfl
  circle_mk_fresh := by intro z j u; exact (globalWitnessNil_unit_false σ κ X hz z).elim
  row_copy_old := by intro x; rfl
  row_copy_fresh := by intro z j; exact (globalWitnessNil_unit_false σ κ X hz z).elim
  circle_copy_old := by intro c; rfl
  circle_copy_fresh := by intro z j u; exact (globalWitnessNil_unit_false σ κ X hz z).elim
  row_primary := by intro z; exact (globalWitnessNil_unit_false σ κ X hz z).elim
  circle_primary := by intro z u; exact (globalWitnessNil_unit_false σ κ X hz z).elim
  compactProper := by
    intro d g
    constructor
    · intro hg
      refine ⟨hg,?_⟩
      intro z
      exact (globalWitnessNil_unit_false σ κ X hz z).elim
    · intro hg
      exact hg.1

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `global_extension_maps` -/

section

/-! Four coherent actual last-writer extensions of one lower witness.
The exact same unit reindex controls physical and quotient charts. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}
variable (σ : B → FramedShape) (κ : B → Fin 3) (next : B → B)
  (t X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (π : Equiv.Perm (Fin 2)) (W : GlobalCleanWitness σ κ next t X)

private theorem sumCompositionApply {A₀ A₁ A₂ F D : Type}
    (E₀ : A₀ ≃ A₁ ⊕ F) (E₁ : A₁ ≃ A₂) (E₂ : A₂ ⊕ F ≃ D) (z : A₀) :
    (E₀.trans ((Equiv.sumCongr E₁ (Equiv.refl _)).trans E₂)) z =
      E₂ (Sum.map E₁ id (E₀ z)) := rfl

private theorem coordinate_symm_terminal (T V : Type) (x : T) :
    (writerCoordinateSumEquiv σ κ X i π T V).symm (.inl x) = .inl (.inl x) := by
  apply (writerCoordinateSumEquiv σ κ X i π T V).injective
  rw [Equiv.apply_symm_apply,writerCoordinateSumEquiv_terminal]
private theorem coordinate_symm_old (T V : Type) (z : IntrinsicUnit X) (v : V) :
    (writerCoordinateSumEquiv σ κ X i π T V).symm (.inr (writeOldUnit X i π z,v)) =
      .inl (.inr (z,v)) := by
  apply (writerCoordinateSumEquiv σ κ X i π T V).injective
  rw [Equiv.apply_symm_apply,writerCoordinateSumEquiv_old]
private theorem coordinate_symm_fresh (T V : Type) (v : V) :
    (writerCoordinateSumEquiv σ κ X i π T V).symm (.inr (writeNewUnit X i π,v)) = .inr v := by
  apply (writerCoordinateSumEquiv σ κ X i π T V).injective
  rw [Equiv.apply_symm_apply,writerCoordinateSumEquiv_fresh]

noncomputable def globalCleanExtendRowClass :
    WriterRowClass σ κ (unitWritten X i π) ≃ WriterRowClass σ κ t ⊕ IntrinsicUnit (unitWritten X i π) :=
  (unitWriterRowQuotientEquiv σ κ X i π).trans
    ((Equiv.sumCongr W.rowClass (Equiv.refl _)).trans
      (writerUnitSumEquiv σ κ X i π (WriterRowClass σ κ t)))
noncomputable def globalCleanExtendCircleClass :
    WriterCircleClass σ κ next (unitWritten X i π) ≃
      WriterCircleClass σ κ next t ⊕ (IntrinsicUnit (unitWritten X i π) × Fin 2) :=
  (unitWriterCircleQuotientEquiv σ κ next X i π).trans
    ((Equiv.sumCongr W.circleClass (Equiv.refl _)).trans
      (writerCoordinateSumEquiv σ κ X i π (WriterCircleClass σ κ next t) (Fin 2)))
noncomputable def globalCleanExtendRowPhysical :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) t.length ⊕ (IntrinsicUnit (unitWritten X i π) × Fin 2) ≃
      MultiWalkSource.Row (SourceRows σ) (B⊕B) (unitWritten X i π).length :=
  (writerCoordinateSumEquiv σ κ X i π
    (MultiWalkSource.Row (SourceRows σ) (B⊕B) t.length) (Fin 2)).symm.trans
      ((Equiv.sumCongr W.rowPhysical (Equiv.refl _)).trans (unitWriterPhysicalRowEquiv σ κ X i π))
noncomputable def globalCleanExtendCirclePhysical :
    CircleAt σ t.length ⊕ (IntrinsicUnit (unitWritten X i π) × (Fin 2 × Fin 2)) ≃
      CircleAt σ (unitWritten X i π).length :=
  (writerCoordinateSumEquiv σ κ X i π (CircleAt σ t.length) (Fin 2 × Fin 2)).symm.trans
    ((Equiv.sumCongr W.circlePhysical (Equiv.refl _)).trans
      (unitWriterNormalizedPhysicalCircleEquiv σ κ X i π))

theorem globalCleanExtendRowPhysical_apply
    (z : MultiWalkSource.Row (SourceRows σ) (B⊕B) t.length ⊕
      (IntrinsicUnit (unitWritten X i π) × Fin 2)) :
    globalCleanExtendRowPhysical σ κ next t X i π W z =
      unitWriterPhysicalRowEquiv σ κ X i π
        (Sum.map W.rowPhysical id
          ((writerCoordinateSumEquiv σ κ X i π
            (MultiWalkSource.Row (SourceRows σ) (B⊕B) t.length) (Fin 2)).symm z)) :=
  sumCompositionApply _ _ _ z

theorem globalCleanExtendCirclePhysical_apply
    (z : CircleAt σ t.length ⊕ (IntrinsicUnit (unitWritten X i π) × (Fin 2 × Fin 2))) :
    globalCleanExtendCirclePhysical σ κ next t X i π W z =
      unitWriterNormalizedPhysicalCircleEquiv σ κ X i π
        (Sum.map W.circlePhysical id
          ((writerCoordinateSumEquiv σ κ X i π (CircleAt σ t.length) (Fin 2 × Fin 2)).symm z)) :=
  sumCompositionApply _ _ _ z

theorem globalCleanExtendRowPhysical_terminal (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) t.length) :
    globalCleanExtendRowPhysical σ κ next t X i π W (.inl x) =
      writerOldPhysicalRow σ κ X i π (W.rowPhysical (.inl x)) := by
  rw [globalCleanExtendRowPhysical_apply,coordinate_symm_terminal]
  rfl

theorem globalCleanExtendRowPhysical_old (z : IntrinsicUnit X) (j : Fin 2) :
    globalCleanExtendRowPhysical σ κ next t X i π W (.inr (writeOldUnit X i π z,j)) =
      writerOldPhysicalRow σ κ X i π (W.rowPhysical (.inr (z,j))) := by
  rw [globalCleanExtendRowPhysical_apply,coordinate_symm_old]
  rfl

theorem globalCleanExtendRowPhysical_fresh (j : Fin 2) :
    globalCleanExtendRowPhysical σ κ next t X i π W (.inr (writeNewUnit X i π,j)) =
      writerFreshPhysicalRow σ κ X i π j := by
  rw [globalCleanExtendRowPhysical_apply,coordinate_symm_fresh]
  rfl

theorem globalCleanExtendCirclePhysical_terminal (c : CircleAt σ t.length) :
    globalCleanExtendCirclePhysical σ κ next t X i π W (.inl c) =
      writerOldPhysicalCircle σ κ X i π (W.circlePhysical (.inl c)) := by
  rw [globalCleanExtendCirclePhysical_apply,coordinate_symm_terminal]
  rfl

theorem globalCleanExtendCirclePhysical_old (z : IntrinsicUnit X) (j u : Fin 2) :
    globalCleanExtendCirclePhysical σ κ next t X i π W (.inr (writeOldUnit X i π z,(j,u))) =
      writerOldPhysicalCircle σ κ X i π (W.circlePhysical (.inr (z,(j,u)))) := by
  rw [globalCleanExtendCirclePhysical_apply,coordinate_symm_old]
  rfl

theorem globalCleanExtendCirclePhysical_fresh (j u : Fin 2) :
    globalCleanExtendCirclePhysical σ κ next t X i π W (.inr (writeNewUnit X i π,(j,u))) =
      writerNormalizedFreshPhysicalCircle σ κ X i π j u := by
  rw [globalCleanExtendCirclePhysical_apply,coordinate_symm_fresh]
  rfl

theorem globalCleanExtendRowClass_apply (q : WriterRowClass σ κ (unitWritten X i π)) :
    globalCleanExtendRowClass σ κ next t X i π W q =
      writerUnitSumEquiv σ κ X i π (WriterRowClass σ κ t)
        (Sum.map W.rowClass id (unitWriterRowQuotientEquiv σ κ X i π q)) := by
  exact sumCompositionApply _ _ _ q

theorem globalCleanExtendCircleClass_apply (q : WriterCircleClass σ κ next (unitWritten X i π)) :
    globalCleanExtendCircleClass σ κ next t X i π W q =
      writerCoordinateSumEquiv σ κ X i π (WriterCircleClass σ κ next t) (Fin 2)
        (Sum.map W.circleClass id (unitWriterCircleQuotientEquiv σ κ next X i π q)) := by
  exact sumCompositionApply _ _ _ q

theorem globalCleanExtend_row_mk_old (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) t.length) :
    globalCleanExtendRowClass σ κ next t X i π W
      (Quotient.mk _ (globalCleanExtendRowPhysical σ κ next t X i π W (.inl x))) =
      .inl (Quotient.mk _ x) := by
  rw [globalCleanExtendRowPhysical_terminal,globalCleanExtendRowClass_apply,
    unitWriterRowQuotientEquiv_old,Sum.map_inl,W.row_mk_old,writerUnitSumEquiv_terminal]

theorem globalCleanExtend_row_mk_fresh (z : IntrinsicUnit (unitWritten X i π)) (j : Fin 2) :
    globalCleanExtendRowClass σ κ next t X i π W
      (Quotient.mk _ (globalCleanExtendRowPhysical σ κ next t X i π W (.inr (z,j)))) = .inr z := by
  rcases writeUnit_cases X i π z with ⟨w,rfl⟩ | rfl
  · rw [globalCleanExtendRowPhysical_old,globalCleanExtendRowClass_apply,
      unitWriterRowQuotientEquiv_old,Sum.map_inl,W.row_mk_fresh,writerUnitSumEquiv_old]
  · rw [globalCleanExtendRowPhysical_fresh,globalCleanExtendRowClass_apply,
      unitWriterRowQuotientEquiv_fresh,Sum.map_inr,writerUnitSumEquiv_fresh]

theorem globalCleanExtend_circle_mk_old (c : CircleAt σ t.length) :
    globalCleanExtendCircleClass σ κ next t X i π W
      (Quotient.mk _ (globalCleanExtendCirclePhysical σ κ next t X i π W (.inl c))) =
      .inl (Quotient.mk _ c) := by
  rw [globalCleanExtendCirclePhysical_terminal,globalCleanExtendCircleClass_apply,
    unitWriterCircleQuotientEquiv_old,Sum.map_inl,W.circle_mk_old,writerCoordinateSumEquiv_terminal]

theorem globalCleanExtend_circle_mk_fresh (z : IntrinsicUnit (unitWritten X i π)) (j u : Fin 2) :
    globalCleanExtendCircleClass σ κ next t X i π W
      (Quotient.mk _ (globalCleanExtendCirclePhysical σ κ next t X i π W (.inr (z,(j,u))))) =
      .inr (z,u) := by
  rcases writeUnit_cases X i π z with ⟨w,rfl⟩ | rfl
  · rw [globalCleanExtendCirclePhysical_old,globalCleanExtendCircleClass_apply,
      unitWriterCircleQuotientEquiv_old,Sum.map_inl,W.circle_mk_fresh,writerCoordinateSumEquiv_old]
  · rw [globalCleanExtendCirclePhysical_fresh,globalCleanExtendCircleClass_apply,
      unitWriterCircleQuotientEquiv_normalized_fresh,Sum.map_inr,writerCoordinateSumEquiv_fresh]
    rfl

theorem globalCleanExtend_row_copy_old (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) t.length) :
    sourceRowCopyAt σ (unitWritten X i π).length
      (globalCleanExtendRowPhysical σ κ next t X i π W (.inl x)) = sourceRowCopyAt σ t.length x := by
  rw [globalCleanExtendRowPhysical_terminal,writerOldPhysicalRow_sourceCopy,W.row_copy_old]

theorem globalCleanExtend_row_copy_fresh (z : IntrinsicUnit (unitWritten X i π)) (j : Fin 2) :
    sourceRowCopyAt σ (unitWritten X i π).length
      (globalCleanExtendRowPhysical σ κ next t X i π W (.inr (z,j))) =
      sourceWalkCopy (if j=0 then (unitWritten X i π).source z.1 else (unitWritten X i π).target z.1) := by
  rcases writeUnit_cases X i π z with ⟨w,rfl⟩ | rfl
  · rw [globalCleanExtendRowPhysical_old,writerOldPhysicalRow_sourceCopy,W.row_copy_fresh]
    simp only [writeOldUnit_fst,unitEquiv_source,unitEquiv_target,unitWritten]
  · rw [globalCleanExtendRowPhysical_fresh,writerFreshPhysicalRow_sourceCopy]
    simp only [cleanRunEndpoint,writeNewUnit_fst,unitEquiv_source,unitEquiv_target,unitWritten]

theorem globalCleanExtend_circle_copy_old (c : CircleAt σ t.length) :
    sourceCircleCopyAt σ (unitWritten X i π).length
      (globalCleanExtendCirclePhysical σ κ next t X i π W (.inl c)) = sourceCircleCopyAt σ t.length c := by
  rw [globalCleanExtendCirclePhysical_terminal,writerOldPhysicalCircle_sourceCopy,W.circle_copy_old]

theorem globalCleanExtend_circle_copy_fresh (z : IntrinsicUnit (unitWritten X i π)) (j u : Fin 2) :
    sourceCircleCopyAt σ (unitWritten X i π).length
      (globalCleanExtendCirclePhysical σ κ next t X i π W (.inr (z,(j,u)))) =
      sourceWalkCopy (if j=0 then (unitWritten X i π).source z.1 else (unitWritten X i π).target z.1) := by
  rcases writeUnit_cases X i π z with ⟨w,rfl⟩ | rfl
  · rw [globalCleanExtendCirclePhysical_old,writerOldPhysicalCircle_sourceCopy,W.circle_copy_fresh]
    simp only [writeOldUnit_fst,unitEquiv_source,unitEquiv_target,unitWritten]
  · rw [globalCleanExtendCirclePhysical_fresh,writerNormalizedFreshPhysicalCircle_sourceCopy]
    simp only [cleanRunEndpoint,writeNewUnit_fst,unitEquiv_source,unitEquiv_target,unitWritten]
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
