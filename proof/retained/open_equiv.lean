import proof.retained.open_reader
import graph.multi.walk.clean.unit_equiv
import graph.multi.walk.open.raw_index_naturality
import proof.retained.distinct_equiv

open scoped Classical
set_option maxHeartbeats 400000

/-! The actual reader recovers the writer's original copy and complete
length function; the two added positions are computed from the new word. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : actualProtectedCleanState r α N) (i : Fin N)

theorem openReadCopy_source : openReadCopy X i=X.source i:=X.last_source i

theorem openWriterCopy_source : openWriterCopy X i=X.source i:=X.last_source i

theorem openReadWidth_eq : openReadWidth X i=X.length (openReadCopy X i)-2:=rfl

variable (hs : X.source i=X.target i) (π : Equiv.Perm (Fin 2))
local notation "Y" => writeOpen X i hs π
local notation "b" => openWriterCopy X i
local notation "n" => X.length b

theorem openReadCopy_writeOpen : openReadCopy Y i=b:=
  (openReadCopy_source Y i).trans ((writeOpen_source X i hs π i).trans (openWriterCopy_source X i).symm)

theorem openReadWidth_writeOpen : openReadWidth Y i=n:=by
  rw [openReadWidth_eq,openReadCopy_writeOpen]
  change (setLength X.length b (n+2)) b-2=n
  rw [setLength_same]
  omega

theorem openReadLength_writeOpen : openReadLength Y i=X.length:=by
  change setLength (Y).length (openReadCopy Y i) (openReadWidth Y i)=X.length
  rw [openReadCopy_writeOpen,openReadWidth_writeOpen]
  change setLength (setLength X.length b (n+2)) b n=X.length
  funext c
  by_cases hc : c=b
  · subst c
    rw [setLength_same]
  · rw [setLength_other _ _ _ _ hc,setLength_other _ _ _ _ hc]

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Sorting the actual fresh Last/mate pair recovers exactly the
writer's computed endpoint order, without an additional orientation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section SortRecovery
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hs : X.source i=X.target i)
  (π : Equiv.Perm (Fin 2))
local notation "Y" => writeOpen X i hs π
local notation "B" => cleanActiveOpenWriterBoundary r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "σ" => cleanActiveOpenWriterOrder r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "primary" => writeOpenPrimary X i hs
local notation "C" => writeOpenCarrier X i hs π

theorem writeOpen_sameCopy : (Y).source i=(Y).target i:=
  (writeOpen_source X i hs π i).trans (hs.trans (writeOpen_target X i hs π i).symm)

private theorem perm_fin_two_cases (e : Equiv.Perm (Fin 2)) :
    e=Equiv.refl _ ∨e=Equiv.swap 0 1:=by
  have hne : e 0≠e 1:=fun h=>(by decide : (0 : Fin 2)≠1) (e.injective h)
  have hc : (e 0=0 ∧e 1=1) ∨(e 0=1 ∧e 1=0):=by
    generalize h0 : e 0=a at *
    generalize h1 : e 1=b at *
    fin_cases a <;> fin_cases b <;> simp_all
  rcases hc with ⟨h0,h1⟩|⟨h0,h1⟩
  · left
    apply Equiv.ext
    intro j
    fin_cases j
    · exact h0
    · exact h1
  · right
    apply Equiv.ext
    intro j
    fin_cases j
    · change e (0 : Fin 2)=(Equiv.swap (0 : Fin 2) 1) 0
      simpa only [Equiv.swap_apply_left] using h0
    · change e (1 : Fin 2)=(Equiv.swap (0 : Fin 2) 1) 1
      simpa only [Equiv.swap_apply_right] using h1

theorem writeOpen_fresh_position (j : Fin 2) :
    ((C) (.inr j)).val.2.val=(FiniteOpenDoubleGap.edgeEquiv (B).layout (.inr j)).val:=rfl

theorem openReadSortOrder_writeOpen :
    openReadSortOrder Y i (writeOpen_sameCopy X i hs π)=σ:=by
  have hl:=congrArg (fun a : CleanEdge r (Y).length (Y).raw=>a.val.2.val) (writeOpen_last X i hs π)
  have hm:=congrArg (fun a : CleanEdge r (Y).length (Y).raw=>a.val.2.val) (writeOpen_mate X i hs π)
  change (if ((Y).last i).val.2.val<((Y).mate i).val.2.val then Equiv.refl _ else Equiv.swap 0 1)=σ
  rw [hl,hm,writeOpen_fresh_position,writeOpen_fresh_position]
  rcases perm_fin_two_cases σ with he|he
  · have hp : primary=0:=by
      change (σ).symm 0=0
      rw [he]
      rfl
    rw [hp]
    change (if FiniteOpenDoubleGap.left (B).layout< FiniteOpenDoubleGap.right (B).layout
      then Equiv.refl _ else Equiv.swap 0 1)=σ
    rw [ite_eq_left (FiniteOpenDoubleGap.left_lt_right (B).layout)]
    exact he.symm
  · have hp : primary=1:=by
      change (σ).symm 0=1
      rw [he]
      rfl
    rw [hp]
    change (if FiniteOpenDoubleGap.right (B).layout< FiniteOpenDoubleGap.left (B).layout
      then Equiv.refl _ else Equiv.swap 0 1)=σ
    rw [ite_eq_right (not_lt_of_ge (le_of_lt (FiniteOpenDoubleGap.left_lt_right (B).layout)))]
    exact he.symm
end SortRecovery
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained
open MultiWalkSource
open FiniteOpenDoubleGap
variable {F R I : Type} [Fintype R] [Fintype I]

omit [Fintype I] in
private theorem cleanOpenLayout_left_value (r : F→ℕ) (l : I→ℕ)
    (P : RawPairing r l) (a : CleanEdge r l P)
    (hc : (cleanMate r l P a).val.1=a.val.1) :
    (edgeEquiv (cleanOpenLayout r l P a hc) (.inr (0 : Fin 2))).val=
      min a.val.2.val (cleanMate r l P a).val.2.val:=by
  rw [cleanOpenLayout,removedPairLayout_left]
  change (if cleanOpenPivotA r l P a hc< cleanOpenPivotB r l P a hc
    then cleanOpenPivotA r l P a hc else cleanOpenPivotB r l P a hc).val=
      min (cleanOpenPivotA r l P a hc).val (cleanOpenPivotB r l P a hc).val
  by_cases h : cleanOpenPivotA r l P a hc< cleanOpenPivotB r l P a hc
  · rw [ite_eq_left h]
    exact (min_eq_left (show (cleanOpenPivotA r l P a hc).val≤(cleanOpenPivotB r l P a hc).val from Nat.le_of_lt h)).symm
  · rw [ite_eq_right h]
    exact (min_eq_right (show (cleanOpenPivotB r l P a hc).val≤(cleanOpenPivotA r l P a hc).val from Nat.le_of_not_gt h)).symm

omit [Fintype I] in
private theorem cleanOpenLayout_right_value (r : F→ℕ) (l : I→ℕ)
    (P : RawPairing r l) (a : CleanEdge r l P)
    (hc : (cleanMate r l P a).val.1=a.val.1) :
    (edgeEquiv (cleanOpenLayout r l P a hc) (.inr (1 : Fin 2))).val=
      max a.val.2.val (cleanMate r l P a).val.2.val:=by
  rw [cleanOpenLayout,removedPairLayout_right]
  change (if cleanOpenPivotA r l P a hc< cleanOpenPivotB r l P a hc
    then cleanOpenPivotB r l P a hc else cleanOpenPivotA r l P a hc).val=
      max (cleanOpenPivotA r l P a hc).val (cleanOpenPivotB r l P a hc).val
  by_cases h : cleanOpenPivotA r l P a hc< cleanOpenPivotB r l P a hc
  · rw [ite_eq_left h]
    exact (max_eq_right (show (cleanOpenPivotA r l P a hc).val≤(cleanOpenPivotB r l P a hc).val from Nat.le_of_lt h)).symm
  · rw [ite_eq_right h]
    exact (max_eq_left (show (cleanOpenPivotB r l P a hc).val≤(cleanOpenPivotA r l P a hc).val from Nat.le_of_not_gt h)).symm

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained

namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource FiniteOpenDoubleGap
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Layout
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hs : X.source i=X.target i)
  (π : Equiv.Perm (Fin 2))
local notation "Y" => writeOpen X i hs π
local notation "B" => cleanActiveOpenWriterBoundary r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "primary" => writeOpenPrimary X i hs
private theorem writtenCleanCopy : (cleanMate r (Y).length (Y).raw ((Y).last i)).val.1=((Y).last i).val.1:=
  openWriterCopyEq Y i (writeOpen_sameCopy X i hs π)
local notation "hc" => writtenCleanCopy X i hs π
local notation "hw" => openReadWidth_writeOpen X i hs π

theorem openReadLayout_writeOpen :
    layoutLengthCast hw (cleanOpenLayout r (Y).length (Y).raw ((Y).last i) hc)=(B).layout:=by
  have hl : ((Y).last i).val.2.val=((writeOpenCarrier X i hs π) (.inr primary)).val.2.val:=
    congrArg (fun a : CleanEdge r (Y).length (Y).raw=>a.val.2.val) (writeOpen_last X i hs π)
  have hm : (cleanMate r (Y).length (Y).raw ((Y).last i)).val.2.val=
      ((writeOpenCarrier X i hs π) (.inr (primary).rev)).val.2.val:=
    congrArg (fun a : CleanEdge r (Y).length (Y).raw=>a.val.2.val) (writeOpen_mate X i hs π)
  have ho : (left (B).layout).val<(right (B).layout).val:=left_lt_right (B).layout
  have hp : primary=0 ∨primary=1:=by
    by_cases h : primary=0
    · exact Or.inl h
    · right
      apply Fin.ext
      have hn : (primary).val≠0:=fun h'=>h (Fin.ext h')
      have hb:=(primary).isLt
      change (primary).val=1
      omega
  have hmin : min ((Y).last i).val.2.val (cleanMate r (Y).length (Y).raw ((Y).last i)).val.2.val=
      (left (B).layout).val:=by
    rw [hl,hm,writeOpen_fresh_position,writeOpen_fresh_position]
    rcases hp with hp|hp
    · rw [hp]
      change min (left (B).layout).val (right (B).layout).val=(left (B).layout).val
      exact min_eq_left (le_of_lt ho)
    · rw [hp]
      change min (right (B).layout).val (left (B).layout).val=(left (B).layout).val
      exact min_eq_right (le_of_lt ho)
  have hmax : max ((Y).last i).val.2.val (cleanMate r (Y).length (Y).raw ((Y).last i)).val.2.val=
      (right (B).layout).val:=by
    rw [hl,hm,writeOpen_fresh_position,writeOpen_fresh_position]
    rcases hp with hp|hp
    · rw [hp]
      change max (left (B).layout).val (right (B).layout).val=(right (B).layout).val
      exact max_eq_right (le_of_lt ho)
    · rw [hp]
      change max (right (B).layout).val (left (B).layout).val=(right (B).layout).val
      exact max_eq_left (le_of_lt ho)
  apply layout_eq_of_fresh
  · apply Fin.ext
    exact (layoutLengthCast_fresh_val hw (cleanOpenLayout r (Y).length (Y).raw ((Y).last i) hc) 0).trans
      ((cleanOpenLayout_left_value r (Y).length (Y).raw ((Y).last i) hc).trans hmin)
  · apply Fin.ext
    exact (layoutLengthCast_fresh_val hw (cleanOpenLayout r (Y).length (Y).raw ((Y).last i) hc) 1).trans
      ((cleanOpenLayout_right_value r (Y).length (Y).raw ((Y).last i) hc).trans hmax)

theorem openReadBoundary_layout_writeOpen :
    layoutLengthCast hw (openReadBoundary Y i (writeOpen_positive X i hs π)
      (writeOpen_sameCopy X i hs π)).layout=(B).layout:=by
  have h:=cleanActiveOpenBoundary_layout r α (Y).length (Y).raw (Y).labels i
    (writeOpen_positive X i hs π) hc
  exact (congrArg (layoutLengthCast hw) h).trans (openReadLayout_writeOpen X i hs π)
end Layout
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Reading an actual written unit recovers the entire original lower raw
matching. Retained mates determine it even before endpoint sides are compared. -/
set_option maxHeartbeats 400000
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section LeftRaw
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hs : X.source i=X.target i)
  (π : Equiv.Perm (Fin 2))
local notation "Y" => writeOpen X i hs π
local notation "b" => openWriterCopy X i
local notation "n" => X.length b
local notation "B" => cleanActiveOpenWriterBoundary r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "P₀" => OpenClean.rawPairingEquiv r X.length b n
  (cleanActiveOpenWriterRaw r α X.length X.raw X.labels i)
local notation "same" => writeOpen_sameCopy X i hs π
local notation "positive" => writeOpen_positive X i hs π
local notation "bR" => openReadCopy Y i
local notation "nR" => openReadWidth Y i
local notation "BR" => openReadBoundary Y i positive same
local notation "Q₀" => openReadBaseRaw Y i positive same
local notation "πR" => openReadLetter Y i same
local notation "hL" => openReadLength_writeOpen X i hs π
local notation "hC" => setLength_current X.length b
local notation "hU" => openReadUpperLength_eq Y i same

private theorem leftRawLowerLength : openReadLength Y i=setLength X.length b n:=(hL).trans hC
local notation "hLow" => leftRawLowerLength X i hs π

theorem readOpen_writeOpen_raw :
    rawLengthCast r hL (readOpen Y i positive same).raw=X.raw:=by
  have hnat:=OpenClean.rawInsert_index_natural («n» := nR) (m:=n) r
    (Y).length X.length bR b (openReadCopy_writeOpen X i hs π)
    (openReadWidth_writeOpen X i hs π) (BR).layout hLow hU (BR).side πR Q₀
  have hb:=openReadBoundary_layout_writeOpen X i hs π
  rw [hb] at hnat
  have hr:=congrArg (rawLengthCast r hU) (openRead_raw_rebuild Y i positive same)
  have hu : rawLengthCast r hU (openReadUpperRaw Y i same)=(Y).raw:=
    rawLengthCast_inverse r hU (Y).raw
  have he : OpenClean.rawInsert r X.length b (B).layout (BR).side πR
      (rawLengthCast r hLow Q₀)=OpenClean.rawInsert r X.length b (B).layout (B).side π P₀:=
    hnat.symm.trans (hr.trans hu)
  have hbase:=OpenClean.rawInsert_old_recover r X.length b (B).layout
    (BR).side (B).side πR π (rawLengthCast r hLow Q₀) P₀ he
  apply (rawLengthCast r hC).injective
  exact (rawLengthCast_trans r hL hC Q₀).trans
    (hbase.trans (cleanActiveOpenWriterRaw_eq r α X.length X.raw X.labels i).symm)
end LeftRaw
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Actual retained clean-edge maps preserve every original oriented label
in both intrinsic OPEN directions. No lower label state is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanOldEdge)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

section WriterOld
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hs : X.source i=X.target i)
  (π : Equiv.Perm (Fin 2))
local notation "b" => openWriterCopy X i
local notation "n" => X.length b
local notation "low" => setLength X.length b n
local notation "B" => cleanActiveOpenWriterBoundary r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "σ" => cleanActiveOpenWriterOrder r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "S" => cleanActiveOpenWriterRaw r α X.length X.raw X.labels i
local notation "P₀" => OpenClean.rawPairingEquiv r X.length b n S
local notation "anchor" => cleanActiveOpenWriterNormalizedAnchor r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "ha" => cleanActiveOpenWriterNormalizedAnchor_selected r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "hP" => cleanActiveOpenWriter_crossing r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "hstop" => cleanActiveOpenWriterNormalizedAnchor_stopped r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "hrows" => cleanActiveOpenWriter_rows r α X.length X.raw X.labels i (openWriterCopyEq X i hs) X.rows
local notation "A" => cleanActiveOpenWriterLabels r α X.length X.raw X.labels i
local notation "Y" => writeOpen X i hs π
local notation "C" => writeOpenCarrier X i hs π
local notation "T" => cleanActiveOpenWriterCleanEquiv r α X.length X.raw X.labels i

noncomputable def writeOpenOldEdge (a : CleanEdge r X.length X.raw) :
    CleanEdge r (Y).length (Y).raw:=(C) (.inl ((T) a))

theorem writeOpenOldEdge_val (a : CleanEdge r X.length X.raw) :
    (writeOpenOldEdge X i hs π a).val=openCleanOldEdge X.length b (B).layout ((T) a).val:=rfl

theorem writeOpenOldEdge_label (a : CleanEdge r X.length X.raw) :
    (Y).labels.val (Quotient.mk _ (writeOpenOldEdge X i hs π a))=X.labels.val (Quotient.mk _ a):=by
  have hp:=OpenCleanProtected.pendantRunLabelsEquivOfProtected_apply («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows A (Quotient.mk _ ((C) (.inl ((T) a))))
  have hc:=OpenCleanProtected.pendantStrandEquivOfProtected_old («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows ((T) a)
  exact hp.trans ((congrArg (A).val hc).trans
    (cleanActiveOpenWriterLabels_apply r α X.length X.raw X.labels i a))
end WriterOld

section ReaderOld
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i)
  (hs : X.source i=X.target i)
local notation "b" => openReadCopy X i
local notation "n" => openReadWidth X i
local notation "low" => openReadLength X i
local notation "up" => openReadUpperLength X i
local notation "B" => openReadBoundary X i hu hs
local notation "π" => openReadLetter X i hs
local notation "S" => openReadStationaryRaw X i hu hs
local notation "P₀" => openReadBaseRaw X i hu hs
local notation "U" => openReadUpperRaw X i hs
local notation "Z" => openReadPrimitiveRaw X i hu hs
local notation "anchor" => openReadAnchor X i hu hs
local notation "ha" => openReadAnchor_selected X i hu hs
local notation "hstop" => openReadAnchor_stopped X i hu hs
local notation "hrows" => openRead_base_rows X i hu hs
local notation "hP" => openRead_crossing X i hu hs
local notation "C" => openReadCarrier X i hu hs
local notation "T" => openReadUpperCleanEquiv X i hs
local notation "a" => openReadSortedOriginal X i hs
local notation "σ" => openReadSortOrder X i hs

noncomputable def readOpenOldEdge (a₀ : CleanEdge r low P₀) : CleanEdge r X.length X.raw:=
  (T).symm (cleanEdgeRawEqEquiv r up (openRead_raw_rebuild X i hu hs) ((C) (.inl a₀)))

theorem readOpenOldEdge_normalized_val (a₀ : CleanEdge r low P₀) :
    ((T) (readOpenOldEdge X i hu hs a₀)).val=openCleanOldEdge X.length b (B).layout a₀.val:=by
  have he : (T) (readOpenOldEdge X i hu hs a₀)=
      cleanEdgeRawEqEquiv r up (openRead_raw_rebuild X i hu hs) ((C) (.inl a₀)):=
    (T).apply_symm_apply _
  exact (congrArg Subtype.val he).trans
    (cleanEdgeRawEqEquiv_val r up (openRead_raw_rebuild X i hu hs) ((C) (.inl a₀)))

theorem readOpenOldEdge_label (a₀ : CleanEdge r low P₀) :
    X.labels.val (Quotient.mk _ (readOpenOldEdge X i hu hs a₀))=
      (openReadLabels X i hu hs).val (Quotient.mk _ a₀):=by
  have he:=cleanRunLabelsRawEq_symm_clean_apply r α up (openRead_raw_rebuild X i hu hs)
    (openReadNormalizedLabels X i hs) ((C) (.inl a₀))
  have hl:=RawCleanUnitState.length_cast_any_clean_apply r α (openReadUpperLength_eq X i hs).symm X.raw X.labels
    (cleanEdgeRawEqEquiv r up (openRead_raw_rebuild X i hu hs) ((C) (.inl a₀)))
  have hp:=OpenCleanProtected.pendantRunLabelsEquivOfProtected_apply («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows (openReadLabels X i hu hs) (Quotient.mk _ ((C) (.inl a₀)))
  have hc:=OpenCleanProtected.pendantStrandEquivOfProtected_old («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows a₀
  have hf:=congrArg (fun D : CleanRunLabels r α up Z N=>D.val (Quotient.mk _ ((C) (.inl a₀))))
    (openReadLabels_forward X i hu hs)
  exact (he.trans hl).symm.trans (hf.symm.trans (hp.trans (congrArg (openReadLabels X i hu hs).val hc)))
end ReaderOld
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The intrinsic OPEN reader undoes its writer as an equality of complete
original raw states, including every oriented strand label. -/
set_option maxHeartbeats 400000
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanOldEdge)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section LeftInverse
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hs : X.source i=X.target i)
  (π : Equiv.Perm (Fin 2))
local notation "Y" => writeOpen X i hs π
local notation "same" => writeOpen_sameCopy X i hs π
local notation "positive" => writeOpen_positive X i hs π
local notation "Z" => readOpen Y i positive same
local notation "b" => openWriterCopy X i
local notation "n" => X.length b
local notation "B" => cleanActiveOpenWriterBoundary r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "bR" => openReadCopy Y i
local notation "BR" => openReadBoundary Y i positive same
local notation "Q₀" => openReadBaseRaw Y i positive same
local notation "hL" => openReadLength_writeOpen X i hs π
local notation "hC" => setLength_current X.length b
local notation "hU" => openReadUpperLength_eq Y i same
local notation "hr" => readOpen_writeOpen_raw X i hs π
local notation "T" => cleanActiveOpenWriterCleanEquiv r α X.length X.raw X.labels i

private theorem readWrittenLowerLength : openReadLength Y i=setLength X.length b n:=(hL).trans hC
local notation "hLow" => readWrittenLowerLength X i hs π

private theorem readWrittenBaseRaw : rawLengthCast r hL Q₀=X.raw:=hr
local notation "hRaw" => readWrittenBaseRaw X i hs π

noncomputable def readWrittenOpenCleanEquiv : CleanEdge r (Z).length (Z).raw≃CleanEdge r X.length X.raw:=
  (cleanEdgeLengthCast r hL Q₀).trans (cleanEdgeRawEqEquiv r X.length hRaw)
local notation "E" => readWrittenOpenCleanEquiv X i hs π

private theorem readWrittenOpenClean_normalized_val (a : CleanEdge r (Z).length (Z).raw) :
    ((T) ((E) a)).val=edgeLengthCast hLow a.val:=by
  have he : ((E) a).val=edgeLengthCast hL a.val:=
    (cleanEdgeRawEqEquiv_val r X.length hRaw (cleanEdgeLengthCast r hL Q₀ a)).trans
      (cleanEdgeLengthCast_val r hL Q₀ a)
  have ht : ((T) ((E) a)).val=edgeLengthCast hC ((E) a).val:=
    (cleanEdgeRawEqEquiv_val r (setLength X.length b n)
      (cleanActiveOpenWriterRaw_eq r α X.length X.raw X.labels i)
      (cleanEdgeLengthCast r hC X.raw ((E) a))).trans
        (cleanEdgeLengthCast_val r hC X.raw ((E) a))
  exact ht.trans ((congrArg (edgeLengthCast hC) he).trans (edgeLengthCast_trans hL hC a.val))

private theorem readWrittenOpen_oldImage (a : CleanEdge r (Z).length (Z).raw) :
    readOpenOldEdge Y i positive same a=writeOpenOldEdge X i hs π ((E) a):=by
  apply Subtype.ext
  have ht:=readOpenOldEdge_normalized_val Y i positive same a
  have hread : (readOpenOldEdge Y i positive same a).val=
      edgeLengthCast hU (openCleanOldEdge (Y).length bR (BR).layout a.val):=
    (edgeLengthCast_inverse hU (readOpenOldEdge Y i positive same a).val).symm.trans
      (congrArg (edgeLengthCast hU) ht)
  have hnat:=OpenClean.oldEdge_index_cast (Y).length X.length bR b
    (openReadCopy_writeOpen X i hs π) (openReadWidth_writeOpen X i hs π)
    (BR).layout hLow hU a.val
  rw [openReadBoundary_layout_writeOpen X i hs π] at hnat
  have hw:=writeOpenOldEdge_val X i hs π ((E) a)
  have hb:=congrArg (openCleanOldEdge X.length b (B).layout)
    (readWrittenOpenClean_normalized_val X i hs π a)
  exact hread.trans (hnat.trans (hb.symm.trans hw.symm))

private theorem readWrittenOpen_label (a : CleanEdge r (Z).length (Z).raw) :
    (Z).labels.val (Quotient.mk _ a)=X.labels.val (Quotient.mk _ ((E) a)):=
  (readOpenOldEdge_label Y i positive same a).symm.trans
    ((congrArg (fun c : CleanEdge r (Y).length (Y).raw=>(Y).labels.val (Quotient.mk _ c))
      (readWrittenOpen_oldImage X i hs π a)).trans (writeOpenOldEdge_label X i hs π ((E) a)))

theorem readOpen_writeOpen : readOpen Y i positive same=X:=by
  apply eq_of_length_raw_labels Z X hL hr
  apply Subtype.ext
  apply Equiv.ext
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  obtain ⟨a₀,rfl⟩:=(E).surjective a
  exact (cleanRunLabelsRawEq_clean_apply r α X.length hr
    (cleanRunLabelsLengthCastEquiv r α hL (Z).raw N (Z).labels)
    (cleanEdgeLengthCast r hL (Z).raw a₀)).trans
      ((cleanRunLabelsLengthCast_clean_apply r α hL (Z).raw (Z).labels a₀).trans
        (readWrittenOpen_label X i hs π a₀))
end LeftInverse
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The genuine lower raw last/mate pair recovers the reader's ordered
boundary by deterministic sorting. No lower labels or writer chart are
supplied: both endpoint directions come from the actual lower clean cell. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section LowerBoundary
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i)
  (hs : X.source i=X.target i)
local notation "n" => openReadWidth X i
local notation "b" => openReadCopy X i
local notation "low" => openReadLength X i
local notation "B" => openReadBoundary X i hu hs
local notation "P₀" => openReadBaseRaw X i hu hs
local notation "S" => openReadStationaryRaw X i hu hs
local notation "anchor" => openReadAnchor X i hu hs
local notation "σ" => openReadSortOrder X i hs

noncomputable def openReadLowerPrimary : Fin 2:=(σ).symm 0
local notation "primary" => openReadLowerPrimary X i hs

noncomputable def openReadLowerPair (j : Fin 2) : CleanEdge r low P₀:=
  if j=0 then anchor primary else cleanMate r low P₀ (anchor primary)

noncomputable def openReadLowerSide (j : Fin 2) : Fin 2:=
  if j=0 then 1 else (cleanCellData r low P₀ (anchor primary)).2 1

private theorem lowerPrimary_rev : (primary).rev=(σ).symm 1:=by
  unfold openReadLowerPrimary openReadSortOrder
  split_ifs <;> rfl

/-- The original primary direction is retained through actual erasure. -/
theorem openReadLowerPrimary_side : (B).side primary=1:=by
  have hp : σ primary=0:=(σ).apply_symm_apply 0
  exact (openRead_boundary_side X i hu hs primary).trans
    ((congrArg (X.side i) hp).trans rfl)

/-- The unsorted lower pair is the actual clean mate pair, with the
external ALL-label orientation retained. -/
theorem openReadLowerPair_sorted (j : Fin 2) :
    openReadLowerPair X i hu hs j=anchor ((σ).symm j):=by
  fin_cases j
  · change anchor primary=anchor ((σ).symm 0)
    rfl
  · change cleanMate r low P₀ (anchor primary)=anchor ((σ).symm 1)
    exact (OpenClean.clean_selected_anchor_mate r X.length b B S
      (openRead_crossing X i hu hs) anchor (openReadAnchor_selected X i hu hs) primary).1.trans
        (congrArg anchor (lowerPrimary_rev X i hs))

/-- The opposite endpoint direction is computed from the actual lower
clean-cell permutation, rather than supplied as a boundary bit. -/
theorem openReadLowerSide_sorted (j : Fin 2) :
    openReadLowerSide X i hu hs j=(B).side ((σ).symm j):=by
  fin_cases j
  · change 1=(B).side primary
    exact (openReadLowerPrimary_side X i hu hs).symm
  · change (cleanCellData r low P₀ (anchor primary)).2 1=(B).side ((σ).symm 1)
    have hd:=(OpenClean.clean_selected_anchor_mate r X.length b B S
      (openRead_crossing X i hu hs) anchor (openReadAnchor_selected X i hu hs) primary).2
    exact (congrArg (cleanCellData r low P₀ (anchor primary)).2
      (openReadLowerPrimary_side X i hu hs).symm).trans
        (hd.trans (congrArg (B).side (lowerPrimary_rev X i hs)))

theorem openReadLowerPair_position (j : Fin 2) :
    (openReadLowerPair X i hu hs j).val.2.val=((B).endpoint ((σ).symm j)).1.val:=by
  have hp:=congrArg (fun a : CleanEdge r low P₀=>a.val.2.val)
    (openReadLowerPair_sorted X i hu hs j)
  have ha:=congrArg (fun a : Edge low=>a.2.val)
    (openReadAnchor_selected X i hu hs ((σ).symm j))
  exact hp.trans ha

noncomputable def openReadLowerIndex (j : Fin 2) : Fin n:=
  ⟨(openReadLowerPair X i hu hs j).val.2.val,by
    rw [openReadLowerPair_position X i hu hs j]
    exact ((B).endpoint ((σ).symm j)).1.isLt⟩

noncomputable def openReadLowerEndpoint (j : Fin 2) : Fin n×Fin 2:=
  (openReadLowerIndex X i hu hs j,openReadLowerSide X i hu hs j)

theorem openReadLowerEndpoint_eq (j : Fin 2) :
    openReadLowerEndpoint X i hu hs j=(B).endpoint ((σ).symm j):=by
  apply Prod.ext
  · exact Fin.ext (openReadLowerPair_position X i hu hs j)
  · exact openReadLowerSide_sorted X i hu hs j

noncomputable def openReadLowerEndpoints : Fin 2↪(Fin n×Fin 2) where
  toFun:=openReadLowerEndpoint X i hu hs
  inj':=by
    intro j k h
    exact (σ).symm.injective ((B).endpoint.injective
      ((openReadLowerEndpoint_eq X i hu hs j).symm.trans
        (h.trans (openReadLowerEndpoint_eq X i hu hs k))))

/-- Exact canonical endpoint recovery on the SAME lower raw data. -/
theorem openReadLowerEndpoints_reindex :
    openReadLowerEndpoints X i hu hs=(σ).symm.toEmbedding.trans (B).endpoint:=by
  apply Function.Embedding.ext
  intro j
  exact openReadLowerEndpoint_eq X i hu hs j

theorem openReadLowerEndpoints_sortOrder :
    FiniteOpenDoubleGap.endpointSortOrder (openReadLowerEndpoints X i hu hs)=σ:=by
  rw [openReadLowerEndpoints_reindex,FiniteOpenDoubleGap.endpointSortOrder_reindex,
    Equiv.symm_symm]

theorem openReadLowerEndpoints_boundary :
    FiniteOpenDoubleGap.sortedBoundary (openReadLowerEndpoints X i hu hs)=B:=by
  rw [openReadLowerEndpoints_reindex]
  exact FiniteOpenDoubleGap.sortedBoundary_reindex B (σ).symm
end LowerBoundary
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength_same)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section WriterBoundary
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i)
  (hs : X.source i=X.target i)
local notation "Y" => readOpen X i hu hs
local notation "low" => openReadLength X i
local notation "P₀" => openReadBaseRaw X i hu hs
local notation "n" => openReadWidth X i
local notation "b" => openReadCopy X i
local notation "B" => openReadBoundary X i hu hs

/-- The state's actual ALL-labeled anchor pair is the original lower
raw pair used in the canonical boundary recovery. -/
theorem readOpen_anchor_lowerPair (j : Fin 2) :
    (Y).anchor i j=openReadLowerPair X i hu hs j:=by
  fin_cases j
  · change (Y).last i=openReadAnchor X i hu hs (openReadLowerPrimary X i hs)
    exact readOpen_last X i hu hs
  · change cleanMate r low P₀ ((Y).last i)=
      cleanMate r low P₀ (openReadAnchor X i hu hs (openReadLowerPrimary X i hs))
    exact congrArg (cleanMate r low P₀) (readOpen_last X i hu hs)

theorem readOpen_side_lowerSide (j : Fin 2) :
    (Y).side i j=openReadLowerSide X i hu hs j:=by
  fin_cases j
  · rfl
  · change (cleanCellData r low P₀ ((Y).last i)).2 1=
      (cleanCellData r low P₀ (openReadAnchor X i hu hs (openReadLowerPrimary X i hs))).2 1
    exact congrArg (fun a : CleanEdge r low P₀=>(cleanCellData r low P₀ a).2 1)
      (readOpen_last X i hu hs)

theorem readOpen_anchor_copy (j : Fin 2) : ((Y).anchor i j).val.1=b:=by
  have hp:=congrArg (fun a : CleanEdge r low P₀=>a.val.1)
    (readOpen_anchor_lowerPair X i hu hs j)
  have hsrt:=congrArg (fun a : CleanEdge r low P₀=>a.val.1)
    (openReadLowerPair_sorted X i hu hs j)
  have hsel:=congrArg (fun a : Edge low=>a.1)
    (openReadAnchor_selected X i hu hs ((openReadSortOrder X i hs).symm j))
  exact hp.trans (hsrt.trans hsel)

theorem readOpen_writerCopyEq : ((Y).mate i).val.1=((Y).last i).val.1:=
  (readOpen_anchor_copy X i hu hs 1).trans (readOpen_anchor_copy X i hu hs 0).symm

theorem readOpen_writerCopy : openWriterCopy Y i=b:=
  readOpen_anchor_copy X i hu hs 0

theorem readOpen_writerWidth : (Y).length (openWriterCopy Y i)=n:=by
  rw [readOpen_writerCopy]
  exact setLength_same X.length b n

local notation "hc" => readOpen_writerCopyEq X i hu hs
noncomputable def openReadWriterEndpoints :
    Fin 2↪(Fin ((Y).length (openWriterCopy Y i))×Fin 2):=
  cleanActiveOpenWriterEndpoints r α (Y).length (Y).raw (Y).labels i hc
local notation "W" => openReadWriterEndpoints X i hu hs
local notation "hw" => readOpen_writerWidth X i hu hs

/-- The actual state's writer endpoint embedding agrees with the
canonical lower raw endpoint embedding after its literal width cast. -/
theorem readOpen_writerEndpoints :
    FiniteOpenDoubleGap.endpointLengthCast hw W=openReadLowerEndpoints X i hu hs:=by
  apply Function.Embedding.ext
  intro j
  apply Prod.ext
  · apply Fin.ext
    exact (FiniteOpenDoubleGap.endpointLengthCast_index hw W j).trans
      (congrArg (fun a : CleanEdge r low P₀=>a.val.2.val)
        (readOpen_anchor_lowerPair X i hu hs j))
  · exact (FiniteOpenDoubleGap.endpointLengthCast_side hw W j).trans
      (readOpen_side_lowerSide X i hu hs j)

theorem readOpen_writerOrder :
    cleanActiveOpenWriterOrder r α (Y).length (Y).raw (Y).labels i hc=openReadSortOrder X i hs:=
  (FiniteOpenDoubleGap.endpointSortOrder_lengthCast hw W).symm.trans
    ((congrArg FiniteOpenDoubleGap.endpointSortOrder (readOpen_writerEndpoints X i hu hs)).trans
      (openReadLowerEndpoints_sortOrder X i hu hs))

/-- The genuine lower writer recovers the exact erased boundary. -/
theorem readOpen_writerBoundary :
    FiniteOpenDoubleGap.boundaryLengthCast hw
      (cleanActiveOpenWriterBoundary r α (Y).length (Y).raw (Y).labels i hc)=B:=by
  change FiniteOpenDoubleGap.boundaryLengthCast hw (FiniteOpenDoubleGap.sortedBoundary W)=B
  rw [FiniteOpenDoubleGap.sortedBoundary_lengthCast,readOpen_writerEndpoints]
  exact openReadLowerEndpoints_boundary X i hu hs
end WriterBoundary
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Reassembling the actual erased lower state through its computed
OPEN primitive recovers the whole original raw state and every label. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Labels
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i)
  (hs : X.source i=X.target i)
local notation "b" => openReadCopy X i
local notation "n" => openReadWidth X i
local notation "low" => openReadLength X i
local notation "up" => openReadUpperLength X i
local notation "B" => openReadBoundary X i hu hs
local notation "π" => openReadLetter X i hs
local notation "S" => openReadStationaryRaw X i hu hs
local notation "P₀" => openReadBaseRaw X i hu hs
local notation "U" => openReadUpperRaw X i hs
local notation "Z" => openReadPrimitiveRaw X i hu hs
local notation "anchor" => openReadAnchor X i hu hs
local notation "ha" => openReadAnchor_selected X i hu hs
local notation "hstop" => openReadAnchor_stopped X i hu hs
local notation "hrows" => openRead_base_rows X i hu hs
local notation "hP" => openRead_crossing X i hu hs
local notation "C" => openReadCarrier X i hu hs
local notation "T" => openReadUpperCleanEquiv X i hs
local notation "a" => openReadSortedOriginal X i hs
local notation "σ" => openReadSortOrder X i hs

local notation "L" => openReadLabelsEquiv X i hu hs
local notation "Y" => readOpen X i hu hs

noncomputable def openReadRebuiltState : actualProtectedCleanState r α N where
  length:=up
  raw:=Z
  labels:=(L) (openReadLabels X i hu hs)
  rows:=(OpenTransport.rawInsert_domain_iff («n» := n) r α X.length b B π S hP).mpr hrows

theorem openReadRebuiltState_eq : openReadRebuiltState X i hu hs=X:=by
  apply Eq.symm
  apply eq_of_length_raw_labels X (openReadRebuiltState X i hu hs)
    (openReadUpperLength_eq X i hs).symm (openRead_raw_rebuild X i hu hs).symm
  change cleanRunLabelsRawEqEquiv r α up (openRead_raw_rebuild X i hu hs).symm N
    (openReadNormalizedLabels X i hs)=(L) (openReadLabels X i hu hs)
  exact (cleanRunLabelsRawEq_symm r α up (openRead_raw_rebuild X i hu hs)
    (openReadNormalizedLabels X i hs)).trans (openReadLabels_forward X i hu hs).symm

end Labels
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The genuine same-copy writer after the actual reader recovers the
complete original state. Raw pairings and ALL oriented labels are both
transported through their actual reference/copy/width equalities. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section RightInverse
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i)
  (hs : X.source i=X.target i)
local notation "Y" => readOpen X i hu hs
local notation "hy" => readOpen_sameCopy X i hu hs
local notation "ly" => actualProtectedCleanState.length Y
local notation "bw" => openWriterCopy Y i
local notation "w" => actualProtectedCleanState.length Y bw
local notation "hpw" => openWriterCopyEq Y i hy
local notation "Bw" => cleanActiveOpenWriterBoundary r α ly (actualProtectedCleanState.raw Y)
  (actualProtectedCleanState.labels Y) i hpw
local notation "Sw" => cleanActiveOpenWriterRaw r α ly (actualProtectedCleanState.raw Y) (actualProtectedCleanState.labels Y) i
local notation "Pw" => OpenClean.rawPairingEquiv r ly bw w Sw
local notation "hPw" => cleanActiveOpenWriter_crossing r α ly (actualProtectedCleanState.raw Y)
  (actualProtectedCleanState.labels Y) i hpw
local notation "aw" => cleanActiveOpenWriterNormalizedAnchor r α ly (actualProtectedCleanState.raw Y)
  (actualProtectedCleanState.labels Y) i hpw
local notation "haw" => cleanActiveOpenWriterNormalizedAnchor_selected r α ly (actualProtectedCleanState.raw Y)
  (actualProtectedCleanState.labels Y) i hpw
local notation "hsw" => cleanActiveOpenWriterNormalizedAnchor_stopped r α ly (actualProtectedCleanState.raw Y)
  (actualProtectedCleanState.labels Y) i hpw
local notation "hrw" => cleanActiveOpenWriter_rows r α ly (actualProtectedCleanState.raw Y)
  (actualProtectedCleanState.labels Y) i hpw (actualProtectedCleanState.rows Y)
local notation "Ew" => cleanActiveOpenWriterLabels r α ly (actualProtectedCleanState.raw Y) (actualProtectedCleanState.labels Y) i
local notation "b" => openReadCopy X i
local notation "n" => openReadWidth X i
local notation "low" => openReadLength X i
local notation "up" => openReadUpperLength X i
local notation "B" => openReadBoundary X i hu hs
local notation "π" => openReadLetter X i hs
local notation "S" => openReadStationaryRaw X i hu hs
local notation "P₀" => openReadBaseRaw X i hu hs
local notation "hP" => openRead_crossing X i hu hs
local notation "anchor" => openReadAnchor X i hu hs
local notation "ha" => openReadAnchor_selected X i hu hs
local notation "hstop" => openReadAnchor_stopped X i hu hs
local notation "hrows" => openRead_base_rows X i hu hs

/-- The lower writer normalization changes no actual length. -/
theorem openReadWriterLowerLength : setLength ly bw w=low:=
  (setLength_current ly bw).symm
local notation "hlow" => openReadWriterLowerLength X i hu hs

/-- Its normalized lower raw word is the same genuine erased pairing. -/
theorem openReadWriterLowerRaw : rawLengthCast r hlow Pw=P₀:=by
  have he : rawLengthCast r (setLength_current ly bw) P₀=Pw:=
    cleanActiveOpenWriterRaw_eq r α ly (actualProtectedCleanState.raw Y) (actualProtectedCleanState.labels Y) i
  exact (congrArg (rawLengthCast r hlow) he.symm).trans (rawLengthCast_inverse r hlow P₀)
local notation "hrlow" => openReadWriterLowerRaw X i hu hs

set_option maxHeartbeats 400000 in
/-- The complete lower ALL-label normalization is a literal roundtrip. -/
theorem openReadWriterLowerLabels :
    OpenClean.referenceLabelsEquiv r α hlow hrlow N Ew=(Y).labels:=by
  have he : rawLengthCast r (setLength_current ly bw) P₀=Pw:=
    cleanActiveOpenWriterRaw_eq r α ly (actualProtectedCleanState.raw Y) (actualProtectedCleanState.labels Y) i
  exact OpenClean.referenceLabelsEquiv_inverse r α (setLength_current ly bw) he (Y).labels

/-- Both actual reference charts have the same upper length function. -/
theorem openReadWriterUpperLength : setLength ly bw (w+2)=up:=by
  rw [readOpen_writerWidth X i hu hs,readOpen_writerCopy X i hu hs]
  change setLength (setLength X.length b n) b (n+2)=setLength X.length b (n+2)
  funext j
  by_cases hj : j=b
  · subst j
    simp only [setLength_same]
  · simp only [setLength,hj,ite_false]

set_option maxHeartbeats 400000 in
/-- Actual OPEN reading followed by the actual writer recovers the
whole original state and every original oriented label. -/
theorem writeOpen_readOpen :
    writeOpen (readOpen X i hu hs) i (readOpen_sameCopy X i hu hs) (openReadLetter X i hs)=X:=by
  have hnat:=OpenCleanProtected.pendantState_index_natural r α ly X.length bw b
    (readOpen_writerCopy X i hu hs) (readOpen_writerWidth X i hu hs)
    Bw B (readOpen_writerBoundary X i hu hs) π Sw S hlow
    (openReadWriterUpperLength X i hu hs) hrlow hPw hP aw anchor haw ha hsw hstop hrw hrows Ew
  have hinput:=openReadWriterLowerLabels X i hu hs
  have hrebuilt : OpenCleanProtected.pendantState r α X.length b B π S hP anchor ha hstop hrows
      (OpenClean.referenceLabelsEquiv r α hlow hrlow N Ew)=openReadRebuiltState X i hu hs:=
    congrArg (fun A : CleanRunLabels r α low P₀ N=>
      OpenCleanProtected.pendantState r α X.length b B π S hP anchor ha hstop hrows A) hinput
  change OpenCleanProtected.pendantState r α ly bw Bw π Sw hPw aw haw hsw hrw Ew=X
  exact hnat.trans (hrebuilt.trans (openReadRebuiltState_eq X i hu hs))
end RightInverse
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! A genuine intrinsic same-copy clean unit has exactly one independent
Fin-2 port permutation. Both directions compute all boundaries from data. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

noncomputable def openUnitEquiv (i : Fin N) :
    (Equiv.Perm (Fin 2)×{X : actualProtectedCleanState r α N // X.source i=X.target i})≃
      {Y : actualProtectedCleanState r α N // Y.source i=Y.target i ∧0< Y.units i} where
  toFun:=fun x=>⟨writeOpen x.2.val i x.2.property x.1,
    writeOpen_sameCopy x.2.val i x.2.property x.1,
    writeOpen_positive x.2.val i x.2.property x.1⟩
  invFun:=fun y=>(openReadLetter y.val i y.property.1,
    ⟨readOpen y.val i y.property.2 y.property.1,
      readOpen_sameCopy y.val i y.property.2 y.property.1⟩)
  left_inv:=by
    rintro ⟨π,⟨X,hs⟩⟩
    apply Prod.ext
    · exact openReadLetter_writeOpen X i hs π
    · exact Subtype.ext (readOpen_writeOpen X i hs π)
  right_inv:=by
    rintro ⟨Y,hs,hu⟩
    apply Subtype.ext
    exact writeOpen_readOpen Y i hu hs

theorem openUnitEquiv_units (i : Fin N) (π : Equiv.Perm (Fin 2))
    (X : {X : actualProtectedCleanState r α N // X.source i=X.target i}) (j : Fin N) :
    ((openUnitEquiv i) (π,X)).val.units j=X.val.units j+if i=j then 1 else 0:=
  writeOpen_units X.val i X.property π j

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

