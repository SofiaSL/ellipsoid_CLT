import graph.multi.walk.clean.open_writer_reader_sort
import graph.finite.open.layout_length_cast
import graph.multi.walk.open.raw_index_naturality
import graph.multi.walk.open.clean_slot_rows
import graph.multi.walk.clean.edge_cast_algebra

/-!
# Open right inverse

This module collects the following parts, each in its own section:

- `open_writer_reader_layout`: The actual fresh pair recovers exactly the original insertion layout, including both terminal and adjacent gaps.
- `open_left_inverse_raw`: Reading an actual written unit recovers the entire original lower raw matching. Retained mates determine it even before endpoint sides are compared.
- `open_right_inverse`: The genuine same-copy writer after the actual reader recovers the complete original state. Raw pairings and ALL oriented labels are both transported through their actual reference/copy/width equalitie
-/

/-! ## `open_writer_reader_layout` -/

section

/-! The actual fresh pair recovers exactly the original insertion layout,
including both terminal and adjacent gaps. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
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

namespace RawCleanUnitState
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Layout
variable (X : RawCleanUnitState r α N) (i : Fin N) (hs : X.source i=X.target i)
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
end RawCleanUnitState
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `open_left_inverse_raw` -/

section

/-! Reading an actual written unit recovers the entire original lower raw
matching. Retained mates determine it even before endpoint sides are compared. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section LeftRaw
variable (X : RawCleanUnitState r α N) (i : Fin N) (hs : X.source i=X.target i)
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
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `open_right_inverse` -/

section

/-! The genuine same-copy writer after the actual reader recovers the
complete original state. Raw pairings and ALL oriented labels are both
transported through their actual reference/copy/width equalities. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section RightInverse
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i)
  (hs : X.source i=X.target i)
local notation "Y" => readOpen X i hu hs
local notation "hy" => readOpen_sameCopy X i hu hs
local notation "ly" => RawCleanUnitState.length Y
local notation "bw" => openWriterCopy Y i
local notation "w" => RawCleanUnitState.length Y bw
local notation "hpw" => openWriterCopyEq Y i hy
local notation "Bw" => cleanActiveOpenWriterBoundary r α ly (RawCleanUnitState.raw Y)
  (RawCleanUnitState.labels Y) i hpw
local notation "Sw" => cleanActiveOpenWriterRaw r α ly (RawCleanUnitState.raw Y) (RawCleanUnitState.labels Y) i
local notation "Pw" => OpenClean.rawPairingEquiv r ly bw w Sw
local notation "hPw" => cleanActiveOpenWriter_crossing r α ly (RawCleanUnitState.raw Y)
  (RawCleanUnitState.labels Y) i hpw
local notation "aw" => cleanActiveOpenWriterNormalizedAnchor r α ly (RawCleanUnitState.raw Y)
  (RawCleanUnitState.labels Y) i hpw
local notation "haw" => cleanActiveOpenWriterNormalizedAnchor_selected r α ly (RawCleanUnitState.raw Y)
  (RawCleanUnitState.labels Y) i hpw
local notation "hsw" => cleanActiveOpenWriterNormalizedAnchor_stopped r α ly (RawCleanUnitState.raw Y)
  (RawCleanUnitState.labels Y) i hpw
local notation "hrw" => cleanActiveOpenWriter_rows r α ly (RawCleanUnitState.raw Y)
  (RawCleanUnitState.labels Y) i hpw (RawCleanUnitState.rows Y)
local notation "Ew" => cleanActiveOpenWriterLabels r α ly (RawCleanUnitState.raw Y) (RawCleanUnitState.labels Y) i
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
    cleanActiveOpenWriterRaw_eq r α ly (RawCleanUnitState.raw Y) (RawCleanUnitState.labels Y) i
  exact (congrArg (rawLengthCast r hlow) he.symm).trans (rawLengthCast_inverse r hlow P₀)
local notation "hrlow" => openReadWriterLowerRaw X i hu hs

/-- The complete lower ALL-label normalization is a literal roundtrip. -/
theorem openReadWriterLowerLabels :
    OpenClean.referenceLabelsEquiv r α hlow hrlow N Ew=(Y).labels:=by
  have he : rawLengthCast r (setLength_current ly bw) P₀=Pw:=
    cleanActiveOpenWriterRaw_eq r α ly (RawCleanUnitState.raw Y) (RawCleanUnitState.labels Y) i
  -- Bind the proof at the stated type first: closing the goal with the lemma
  -- directly sends the kernel into a very slow unfolding.
  have h : OpenClean.referenceLabelsEquiv r α hlow hrlow N Ew=(Y).labels:=
    OpenClean.referenceLabelsEquiv_inverse r α (setLength_current ly bw) he (Y).labels
  exact h

/-- Both actual reference charts have the same upper length function. -/
theorem openReadWriterUpperLength : setLength ly bw (w+2)=up:=by
  rw [readOpen_writerWidth X i hu hs,readOpen_writerCopy X i hu hs]
  change setLength (setLength X.length b n) b (n+2)=setLength X.length b (n+2)
  funext j
  by_cases hj : j=b
  · subst j
    simp only [setLength_same]
  · simp only [setLength,hj,ite_false]

/-- Actual OPEN reading followed by the actual writer recovers the
whole original state and every original oriented label. -/
theorem writeOpen_readOpen :
    writeOpen (readOpen X i hu hs) i (readOpen_sameCopy X i hu hs) (openReadLetter X i hs)=X:=by
  have hnat:=OpenClean.pendantState_index_natural r α ly X.length bw b
    (readOpen_writerCopy X i hu hs) (readOpen_writerWidth X i hu hs)
    Bw B (readOpen_writerBoundary X i hu hs) π Sw S hlow
    (openReadWriterUpperLength X i hu hs) hrlow hPw hP aw anchor haw ha hsw hstop hrw hrows Ew
  have hinput:=openReadWriterLowerLabels X i hu hs
  have hrebuilt : OpenClean.pendantState r α X.length b B π S hP anchor ha hstop hrows
      (OpenClean.referenceLabelsEquiv r α hlow hrlow N Ew)=openReadRebuiltState X i hu hs:=
    congrArg (fun A : CleanRunLabels r α low P₀ N=>
      OpenClean.pendantState r α X.length b B π S hP anchor ha hstop hrows A) hinput
  change OpenClean.pendantState r α ly bw Bw π Sw hPw aw haw hsw hrw Ew=X
  exact hnat.trans (hrebuilt.trans (openReadRebuiltState_eq X i hu hs))
end RightInverse
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
