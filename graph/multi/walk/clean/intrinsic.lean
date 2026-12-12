import graph.multi.walk.clean.full_signed_family
import graph.multi.walk.clean.distinct_unit_equiv
import graph.multi.walk.clean.unit_equiv
import graph.multi.walk.two.walk_clean_end_guards
import graph.multi.walk.open.clean_slot_rows
import graph.multi.walk.open.clean_extrema

/-!
# Intrinsic

This module collects the following parts, each in its own section:

- `intrinsic_writer_cells`: Actual old-cell chronological evaluation under the two genuine last-unit writer branches. Local finite monotonicity helpers are private; all geometric inputs are the existing literal original-edge cha
- `intrinsic_incoming_not_selected`: A retained primary cell's incoming slots are never the outgoing anchor slots selected by the true last writer. The actual oriented labels force the anchor to be primary, whose selected side is one.
- `intrinsic_endpoint_rows`: Literal endpoint-row consequences of the actual original slot charts. These are the row evaluations needed for true primary unit positions.
-/

/-! ## `intrinsic_writer_cells` -/

section

/-! Actual old-cell chronological evaluation under the two genuine
last-unit writer branches. Local finite monotonicity helpers are private;
all geometric inputs are the existing literal original-edge charts. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk
open CompressedLiftGram.SchurSourcePhysical.Stationary
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

theorem unitCell_source (X : RawCleanUnitState r α N) (z : IntrinsicUnit X) :
    (unitCell X z).val.1=X.source z.1 :=
  congrArg (cleanStrandCopy r α X.length X.raw) (unitCell_class X z)

theorem unitCell_mate_target (X : RawCleanUnitState r α N) (z : IntrinsicUnit X) :
    (cleanMate r X.length X.raw (unitCell X z)).val.1=X.target z.1 := by
  have h:=congrArg (cleanStrandMate r α X.length X.raw) (unitCell_class X z)
  rw [cleanLabeledStrand_mate] at h
  exact congrArg (cleanStrandCopy r α X.length X.raw) h

theorem unitCell_terminal_source (X : RawCleanUnitState r α N) (z : IntrinsicUnit X) :
    (unitCell X z).val.1=(cleanStreamEquiv X).1.val.source z.1 :=
  (unitCell_source X z).trans (cleanStreamEquiv_source X z.1)

theorem unitCell_mate_terminal_target (X : RawCleanUnitState r α N) (z : IntrinsicUnit X) :
    (cleanMate r X.length X.raw (unitCell X z)).val.1=(cleanStreamEquiv X).1.val.target z.1 :=
  (unitCell_mate_target X z).trans (cleanStreamEquiv_target X z.1)

omit [Fintype I] in
private theorem distinctOldEdge_position_strict {n k : ℕ}
    (l : I→ℕ) (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (a d : Edge (CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths l b c n k))
    (hc : a.1=d.1) (hp : a.2.val< d.2.val) :
    (CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge l b c hbc p q a).2.val<
      (CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge l b c hbc p q d).2.val := by
  rcases a with ⟨j,e⟩
  rcases d with ⟨j',f⟩
  change j=j' at hc
  subst j'
  by_cases hjb : j=b
  · subst j
    let e₀ : Fin n:=⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩
    let f₀ : Fin n:=⟨f.val,by simpa only [setLengths_left l b c hbc n k] using f.isLt⟩
    have he : (⟨b,e⟩ : Edge (setLengths l b c n k))=
        ⟨b,⟨e₀.val,by simpa only [setLengths_left l b c hbc n k] using e₀.isLt⟩⟩:=rfl
    have hf : (⟨b,f⟩ : Edge (setLengths l b c n k))=
        ⟨b,⟨f₀.val,by simpa only [setLengths_left l b c hbc n k] using f₀.isLt⟩⟩:=rfl
    rw [he,hf,cleanOldEdge_left,cleanOldEdge_left]
    exact Fin.strictMono_succAbove p hp
  · by_cases hjc : j=c
    · subst j
      let e₀ : Fin k:=⟨e.val,by simpa only [setLengths_right l b c n k] using e.isLt⟩
      let f₀ : Fin k:=⟨f.val,by simpa only [setLengths_right l b c n k] using f.isLt⟩
      have he : (⟨c,e⟩ : Edge (setLengths l b c n k))=
          ⟨c,⟨e₀.val,by simpa only [setLengths_right l b c n k] using e₀.isLt⟩⟩:=rfl
      have hf : (⟨c,f⟩ : Edge (setLengths l b c n k))=
          ⟨c,⟨f₀.val,by simpa only [setLengths_right l b c n k] using f₀.isLt⟩⟩:=rfl
      rw [he,hf,cleanOldEdge_right,cleanOldEdge_right]
      exact Fin.strictMono_succAbove q hp
    · let e₀ : Fin (l j):=⟨e.val,by simpa only [setLengths_other l b c j n k hjb hjc] using e.isLt⟩
      let f₀ : Fin (l j):=⟨f.val,by simpa only [setLengths_other l b c j n k hjb hjc] using f.isLt⟩
      have he : (⟨j,e⟩ : Edge (setLengths l b c n k))=
          ⟨j,⟨e₀.val,by simpa only [setLengths_other l b c j n k hjb hjc] using e₀.isLt⟩⟩:=rfl
      have hf : (⟨j,f⟩ : Edge (setLengths l b c n k))=
          ⟨j,⟨f₀.val,by simpa only [setLengths_other l b c j n k hjb hjc] using f₀.isLt⟩⟩:=rfl
      rw [he,hf,cleanOldEdge_other l b c hbc p q j hjb hjc,
          cleanOldEdge_other l b c hbc p q j hjb hjc]
      exact hp

omit [Fintype I] in
private theorem openOldEdge_position_strict {n : ℕ} (l : I→ℕ) (b : I)
    (A : FiniteOpenDoubleGap.Layout n)
    (a d : Edge (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength l b n))
    (hc : a.1=d.1) (hp : a.2.val< d.2.val) :
    (CompressedLiftGram.SchurSourcePhysical.Stationary.openCleanOldEdge l b A a).2.val<
      (CompressedLiftGram.SchurSourcePhysical.Stationary.openCleanOldEdge l b A d).2.val := by
  rcases a with ⟨j,e⟩
  rcases d with ⟨j',f⟩
  change j=j' at hc
  subst j'
  by_cases hj : j=b
  · subst j
    let e₀ : Fin n:=⟨e.val,by simpa only [setLength_same] using e.isLt⟩
    let f₀ : Fin n:=⟨f.val,by simpa only [setLength_same] using f.isLt⟩
    have he : (⟨b,e⟩ : Edge (setLength l b n))=
        ⟨b,⟨e₀.val,by simpa only [setLength_same] using e₀.isLt⟩⟩:=rfl
    have hf : (⟨b,f⟩ : Edge (setLength l b n))=
        ⟨b,⟨f₀.val,by simpa only [setLength_same] using f₀.isLt⟩⟩:=rfl
    rw [he,hf,openCleanOldEdge_selected,openCleanOldEdge_selected]
    exact FiniteOpenDoubleGap.old_strictMono A hp
  · let e₀ : Fin (l j):=⟨e.val,by simpa only [setLength_other l b j n hj] using e.isLt⟩
    let f₀ : Fin (l j):=⟨f.val,by simpa only [setLength_other l b j n hj] using f.isLt⟩
    have he : (⟨j,e⟩ : Edge (setLength l b n))=
        ⟨j,⟨e₀.val,by simpa only [setLength_other l b j n hj] using e₀.isLt⟩⟩:=rfl
    have hf : (⟨j,f⟩ : Edge (setLength l b n))=
        ⟨j,⟨f₀.val,by simpa only [setLength_other l b j n hj] using f₀.isLt⟩⟩:=rfl
    rw [he,hf,openCleanOldEdge_other l b A j hj,
        openCleanOldEdge_other l b A j hj]
    exact hp

section Distinct
variable (X : RawCleanUnitState r α N) (i : Fin N) (hne : X.DistinctAt i)
  (π : Equiv.Perm (Fin 2))

theorem distinctWriteOldEdge_position_strict (a d : CleanEdge r X.length X.raw)
    (hc : a.val.1=d.val.1) (hp : a.val.2.val< d.val.2.val) :
    (distinctWriteOldEdge X i hne π a).val.2.val<
      (distinctWriteOldEdge X i hne π d).val.2.val := by
  rw [distinctWriteOldEdge_val,distinctWriteOldEdge_val]
  apply distinctOldEdge_position_strict
  · rw [edgeLengthCast_copy,edgeLengthCast_copy]
    exact hc
  · rw [edgeLengthCast_position,edgeLengthCast_position]
    exact hp

theorem distinctWriteOldEdge_ne_last (a : CleanEdge r X.length X.raw) :
    distinctWriteOldEdge X i hne π a≠(distinctWrite X i hne π).last i := by
  intro he
  rw [distinctWrite_last] at he
  have hh := (distinctWriteCarrier X i hne π).injective he
  cases hh

theorem unitCell_distinctWrite_old (z : IntrinsicUnit X) :
    unitCell (distinctWrite X i hne π) ⟨z.1,⟨z.2.val,by
      have hz:=z.2.isLt
      rw [distinctWrite_units]
      omega⟩⟩=distinctWriteOldEdge X i hne π (unitCell X z) := by
  rw [←primaryCell_unit X z,←primaryCell_unit (distinctWrite X i hne π)]
  exact (primaryCell_transport_of_order X (distinctWrite X i hne π) i
    (distinctWriteOldEdge X i hne π) (distinctWrite_units X i hne π)
    (distinctWriteOldEdge_label X i hne π)
    (distinctWriteOldEdge_position_strict X i hne π)
    (distinctWriteOldEdge_ne_last X i hne π) z.1
    ⟨z.2.val+1,by have hz:=z.2.isLt;omega⟩).symm
end Distinct

section Open
variable (X : RawCleanUnitState r α N) (i : Fin N) (hs : X.source i=X.target i)
  (π : Equiv.Perm (Fin 2))

theorem writeOpenOldEdge_position_strict (a d : CleanEdge r X.length X.raw)
    (hc : a.val.1=d.val.1) (hp : a.val.2.val< d.val.2.val) :
    (writeOpenOldEdge X i hs π a).val.2.val<
      (writeOpenOldEdge X i hs π d).val.2.val := by
  rw [writeOpenOldEdge_val,writeOpenOldEdge_val]
  apply openOldEdge_position_strict
  · rw [cleanActiveOpenWriterCleanEquiv_copy,cleanActiveOpenWriterCleanEquiv_copy]
    exact hc
  · rw [cleanActiveOpenWriterCleanEquiv_position,cleanActiveOpenWriterCleanEquiv_position]
    exact hp

theorem writeOpenOldEdge_ne_last (a : CleanEdge r X.length X.raw) :
    writeOpenOldEdge X i hs π a≠(writeOpen X i hs π).last i := by
  intro he
  rw [writeOpen_last] at he
  have hh := (writeOpenCarrier X i hs π).injective he
  cases hh

theorem unitCell_writeOpen_old (z : IntrinsicUnit X) :
    unitCell (writeOpen X i hs π) ⟨z.1,⟨z.2.val,by
      have hz:=z.2.isLt
      rw [writeOpen_units]
      omega⟩⟩=writeOpenOldEdge X i hs π (unitCell X z) := by
  rw [←primaryCell_unit X z,←primaryCell_unit (writeOpen X i hs π)]
  exact (primaryCell_transport_of_order X (writeOpen X i hs π) i
    (writeOpenOldEdge X i hs π) (writeOpen_units X i hs π)
    (writeOpenOldEdge_label X i hs π)
    (writeOpenOldEdge_position_strict X i hs π)
    (writeOpenOldEdge_ne_last X i hs π) z.1
    ⟨z.2.val+1,by have hz:=z.2.isLt;omega⟩).symm
end Open

theorem unitCell_writtenNew (X : RawCleanUnitState r α N) (i : Fin N)
    (π : Equiv.Perm (Fin 2)) :
    unitCell (unitWritten X i π) (writeNewUnit X i π)=(unitWritten X i π).last i := by
  rw [←primaryCell_unit]
  have hidx : (⟨(writeNewUnit X i π).2.val+1,by
      have hz : (writeNewUnit X i π).2.val<(unitWritten X i π).units i :=
        lt_of_lt_of_eq (writeNewUnit X i π).2.isLt
          (congrArg (fun j : Fin N => (unitWritten X i π).units j) (writeNewUnit_fst X i π))
      exact Nat.succ_lt_succ hz⟩ :
      Fin ((unitWritten X i π).units i+1))=Fin.last ((unitWritten X i π).units i) := by
    apply Fin.ext
    change X.units i+1=(unitWritten X i π).units i
    simpa using (unitWritten_units X i π i).symm
  exact (congrArg (primaryCell (unitWritten X i π) i) hidx).trans
    (primaryCell_last (unitWritten X i π) i)

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `intrinsic_incoming_not_selected` -/

section

/-! A retained primary cell's incoming slots are never the outgoing
anchor slots selected by the true last writer. The actual oriented labels
force the anchor to be primary, whose selected side is one. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

section Distinct
variable (X : RawCleanUnitState r α N) (i : Fin N) (hne : X.DistinctAt i)
local notation "b" => distinctSource X i
local notation "c" => distinctTarget X i
local notation "hbc" => distinctCopies_ne X i hne
local notation "e" => distinctSourceEdge X i
local notation "f" => distinctTargetEdge X i
local notation "side" => distinctBaseSide X i hne
local notation "low" => distinctBaseLength X i

theorem unitCell_distinct_incoming_not_selected (z : IntrinsicUnit X) :
    ¬StationaryTwoWalkSource.Selected (TwoWalk.retainedDegree r X.length b c) e f side
      ((TwoWalk.slotEquiv r X.length b c hbc (X.length b) (X.length c)).symm
        (gramSlot r low (distinctWriteBaseEdgeEquiv X i hne (unitCell X z)).val 0 0)) := by
  intro h
  obtain ⟨j,he,hs⟩ := (TwoWalk.clean_selected_end_iff r X.length b c hbc e f side
    (distinctWriteBaseEdgeEquiv X i hne (unitCell X z)).val 0).mp h
  have ha : distinctWriteBaseEdgeEquiv X i hne (unitCell X z)=distinctBaseAnchor X i hne j :=
    Subtype.ext (he.trans (distinctBaseAnchor_val X i hne j).symm)
  have hl : (distinctBaseLabels X i hne).val
      (Quotient.mk _ (distinctWriteBaseEdgeEquiv X i hne (unitCell X z)))=(z.1,0) :=
    (cleanRunLabelsRawEq_clean_apply r α low (distinctBaseRaw_eq X i hne).symm
      (cleanRunLabelsLengthCastEquiv r α (distinctBaseLength_eq X i).symm X.raw N X.labels)
      (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw (unitCell X z))).trans
        ((cleanRunLabelsLengthCast_clean_apply r α (distinctBaseLength_eq X i).symm
          X.raw X.labels (unitCell X z)).trans (unitCell_label X z))
  have hp : (z.1,(0 : Fin 2))=(i,j) := hl.symm.trans
    ((congrArg (fun a=> (distinctBaseLabels X i hne).val (Quotient.mk _ a)) ha).trans
      (distinctBaseAnchor_label X i hne j))
  have hj : j=0 := (congrArg Prod.snd hp).symm
  subst j
  have hside : side 0=1 := by
    exact congrFun (distinctBaseSide_actual X i hne) 0
  exact (show (0 : Fin 2)≠1 by decide) (hs.trans hside)
end Distinct

section Open
variable (X : RawCleanUnitState r α N) (i : Fin N) (hs : X.source i=X.target i)
local notation "b" => openWriterCopy X i
local notation "n" => X.length b
local notation "A" => cleanActiveOpenWriterBoundary r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "o" => cleanActiveOpenWriterOrder r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "T" => cleanActiveOpenWriterCleanEquiv r α X.length X.raw X.labels i
local notation "E" => cleanActiveOpenWriterLabels r α X.length X.raw X.labels i
local notation "anchor" => cleanActiveOpenWriterNormalizedAnchor r α X.length X.raw X.labels i (openWriterCopyEq X i hs)

theorem unitCell_open_incoming_not_selected (z : IntrinsicUnit X) :
    ¬StationaryGramSource.OpenClean.SelectedSlot (OpenClean.retainedDegree r X.length b) A
      ((OpenClean.slotEquiv r X.length b n).symm
        (gramSlot r (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b n)
          ((T) (unitCell X z)).val 0 0)) := by
  intro h
  obtain ⟨j,he,ht⟩ := (OpenClean.clean_selected_end_iff r X.length b A
    ((T) (unitCell X z)).val 0).mp h
  have ha : (T) (unitCell X z)=anchor j := Subtype.ext
    (he.trans (cleanActiveOpenWriterNormalizedAnchor_selected r α X.length X.raw X.labels i
      (openWriterCopyEq X i hs) j).symm)
  have hl : (E).val (Quotient.mk _ ((T) (unitCell X z)))=(z.1,0) :=
    (cleanActiveOpenWriterLabels_apply r α X.length X.raw X.labels i (unitCell X z)).trans
      (unitCell_label X z)
  have hp : (z.1,(0 : Fin 2))=(i,o j) := hl.symm.trans
    ((congrArg (fun a=> (E).val (Quotient.mk _ a)) ha).trans
      (cleanActiveOpenWriterNormalizedAnchor_label r α X.length X.raw X.labels i
        (openWriterCopyEq X i hs) j))
  have ho : o j=0 := (congrArg Prod.snd hp).symm
  have hj : j=(o).symm 0 := (o).injective (ho.trans ((o).apply_symm_apply 0).symm)
  have hside : (A).side j=1 :=
    (congrArg (fun q : Fin 2=>(A).side q) hj).trans
      (cleanActiveOpenWriterBoundary_primary_side r α X.length X.raw X.labels i (openWriterCopyEq X i hs))
  exact (show (0 : Fin 2)≠1 by decide) (ht.trans hside)
end Open
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `intrinsic_endpoint_rows` -/

section

/-! Literal endpoint-row consequences of the actual original slot charts.
These are the row evaluations needed for true primary unit positions. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite CompressedLiftGram
variable {F R I : Type} [Fintype R] [Fintype I]

namespace TwoWalk
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths cleanOldEdge cleanFreshEdge)
variable {n k : ℕ}

omit [Fintype R] in
omit [Fintype I] in
theorem old_incoming_endpoint (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (b c : I) (hbc : b≠c) (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2)
    (a : Edge (setLengths l b c n k))
    (ha : ¬StationaryTwoWalkSource.Selected (retainedDegree r l b c) e f side
      ((slotEquiv r l b c hbc n k).symm (gramSlot r (setLengths l b c n k) a 0 0))) :
    endpointRow (setLengths l b c (n+1) (k+1))
      (cleanOldEdge l b c hbc (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) a) 0=
      oldRowMap (R:=R) l b c hbc e f (endpointRow (setLengths l b c n k) a 0) := by
  have h := clean_old_slot_row_not_selected r α l b c hbc e f side
    ((slotEquiv r l b c hbc n k).symm (gramSlot r (setLengths l b c n k) a 0 0)) ha
  simpa only [Equiv.apply_symm_apply,oldSlots_gramSlot,gramSlot_row] using h

omit [Fintype R] in
omit [Fintype I] in
theorem fresh_incoming_endpoint (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (b c : I) (hbc : b≠c) (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2)
    (j : Fin 2) (hj : side j=1) :
    freshRow (R:=R) l b c hbc e f j=
      endpointRow (setLengths l b c (n+1) (k+1))
        (cleanFreshEdge l b c hbc (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) j) 0 := by
  have hr := clean_new_slot_row_state r α l b c hbc e f side j 1 0
  have hs := cleanNewSlots_state r l b c hbc
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side j 1 0
  have hp : gramCorePathSidePerm (side j) 1=0 := by
    rw [hj]
    decide
  have hm := congrArg (fun z=>factorRow α (setLengths l b c (n+1) (k+1)) z.1) hs
  rw [gramSlot_row,hp] at hm
  have hf : factorRow α (setLengths l b c (n+1) (k+1))
      (cleanNewSlots r l b c hbc (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1))
          (gramCorePathNewSlotEquiv side ((j,1),0))).1=
      freshRow (R:=R) l b c hbc e f j := by
    simpa only [ite_eq_right (show (1 : Fin 2)≠0 by decide)] using hr
  exact hf.symm.trans hm
end TwoWalk

namespace OpenClean
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanOldEdge openCleanFreshEdge)
variable {n : ℕ}

omit [Fintype R] in
omit [Fintype I] in
theorem old_incoming_endpoint (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (b : I) (A : FiniteOpenDoubleGap.Boundary n) (a : Edge (setLength l b n))
    (ha : ¬StationaryGramSource.OpenClean.SelectedSlot (retainedDegree r l b) A
      ((slotEquiv r l b n).symm (gramSlot r (setLength l b n) a 0 0))) :
    endpointRow (setLength l b (n+2)) (openCleanOldEdge l b A.layout a) 0=
      oldRowMap (R:=R) l b A (endpointRow (setLength l b n) a 0) := by
  have h := clean_old_slot_row_not_selected r α l b A
    ((slotEquiv r l b n).symm (gramSlot r (setLength l b n) a 0 0)) ha
  simpa only [Equiv.apply_symm_apply,oldSlots_gramSlot,gramSlot_row] using h

omit [Fintype R] [Fintype I] in
theorem fresh_incoming_endpoint (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (b : I) (A : FiniteOpenDoubleGap.Boundary n) (j : Fin 2) (hj : A.side j=1) :
    freshRow (R:=R) l b A j=
      endpointRow (setLength l b (n+2)) (openCleanFreshEdge l b A.layout j) 0 := by
  have hr := clean_new_slot_row_state r α l b A j 1 0
  have hs := cleanNewSlots_state r l b A.layout A.side j 1 0
  have hp : gramCorePathSidePerm (A.side j) 1=0 := by
    rw [hj]
    decide
  have hm := congrArg (fun z=>factorRow α (setLength l b (n+2)) z.1) hs
  rw [gramSlot_row,hp] at hm
  have hf : factorRow α (setLength l b (n+2))
      (cleanNewSlots r l b A.layout (gramCorePathNewSlotEquiv A.side ((j,1),0))).1=
      freshRow (R:=R) l b A j := by
    simpa only [ite_eq_right (show (1 : Fin 2)≠0 by decide)] using hr
  exact hf.symm.trans hm
end OpenClean
end EllipsoidFitting.Graph.MultiWalkSource

end
