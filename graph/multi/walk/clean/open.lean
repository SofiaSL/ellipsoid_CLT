import graph.multi.walk.clean.open_writer_boundary
import graph.multi.walk.clean.open_outward_rebuild
import graph.multi.walk.open.clean_extrema
import graph.multi.walk.open.other_no_leading
import graph.multi.walk.open.clean
import graph.multi.walk.clean.edge_cast_algebra
import graph.finite.open.adjacent_boundary

/-!
# Open

This module collects the following parts, each in its own section:

- `open_writer_chart`: Actual normalized OPEN writer chart. Its selected cells, crossing, stopping conditions and ALL-label map are computed from the original labeled raw word; none are supplied as reconstruction premises.
- `open_writer_state`: The genuine same-copy unit writer on the intrinsic raw state. All oriented labels are transported on the same external Fin N.
- `open_reader_raw`: The actual positive same-copy reader computes its lower raw word and genuine row domain before any component/label inverse is used.
- `open_reader_addresses`: Both fresh addresses and outward directions of the genuine reader are computed from the original ALL-labeled last/mate pair.
- `open_reader_stopped`: Actual upper stopping derives actual lower stopping before the component equivalence or any lower oriented label map is constructed.
- `open_lower_boundary`: The genuine lower raw last/mate pair recovers the reader's ordered boundary by deterministic sorting. No lower labels or writer chart are supplied: both endpoint directions come from the actual lower 
-/

/-! ## `open_writer_chart` -/

section

/-! Actual normalized OPEN writer chart. Its selected cells, crossing,
stopping conditions and ALL-label map are computed from the original
labeled raw word; none are supplied as reconstruction premises. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary
  (setLength setLength_same openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I]

omit [Fintype I] in
theorem setLength_current (l : I→ℕ) (b : I) : l=setLength l b (l b):=by
  funext j
  by_cases hj : j=b
  · subst j
    rw [setLength_same]
  · simp only [setLength,hj,ite_false]

section Chart
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
  {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N)
  (hcopy : (cleanActiveMate r α l P E i).val.1=(cleanActiveLast r α l P E i).val.1)
noncomputable def cleanActiveOpenWriterCopy : I:=(cleanActiveLast r α l P E i).val.1
local notation "b" => cleanActiveOpenWriterCopy r α l P E i
local notation "n" => l b
local notation "low" => setLength l b n
local notation "B" => cleanActiveOpenWriterBoundary r α l P E i hcopy
local notation "σ" => cleanActiveOpenWriterOrder r α l P E i hcopy
local notation "a" => cleanActiveOpenWriterAnchor r α l P E i hcopy

noncomputable def cleanActiveOpenWriterRaw : StationaryGramSource.RawPairing
    (OpenClean.retainedDegree r l b) n:=
  (OpenClean.rawPairingEquiv r l b n).symm (rawLengthCast r (setLength_current l b) P)
local notation "S" => cleanActiveOpenWriterRaw r α l P E i
local notation "Q" => OpenClean.rawPairingEquiv r l b n S

theorem cleanActiveOpenWriterRaw_eq : rawLengthCast r (setLength_current l b) P=Q:=
  ((OpenClean.rawPairingEquiv r l b n).apply_symm_apply _).symm

noncomputable def cleanActiveOpenWriterCleanEquiv : CleanEdge r l P≃CleanEdge r low Q:=
  (cleanEdgeLengthCast r (setLength_current l b) P).trans
    (cleanEdgeRawEqEquiv r low (cleanActiveOpenWriterRaw_eq r α l P E i))
local notation "T" => cleanActiveOpenWriterCleanEquiv r α l P E i

theorem cleanActiveOpenWriterCleanEquiv_copy (c : CleanEdge r l P) :
    ((T) c).val.1=c.val.1:=by
  change (cleanEdgeRawEqEquiv r low _ (cleanEdgeLengthCast r _ P c)).val.1=_
  rw [cleanEdgeRawEqEquiv_val,cleanEdgeLengthCast_val,edgeLengthCast_copy]

theorem cleanActiveOpenWriterCleanEquiv_position (c : CleanEdge r l P) :
    ((T) c).val.2.val=c.val.2.val:=by
  change (cleanEdgeRawEqEquiv r low _ (cleanEdgeLengthCast r _ P c)).val.2.val=_
  rw [cleanEdgeRawEqEquiv_val,cleanEdgeLengthCast_val,edgeLengthCast_position]

theorem cleanActiveOpenWriterCleanEquiv_mate (c : CleanEdge r l P) :
    cleanMate r low Q ((T) c)=(T) (cleanMate r l P c):=by
  change cleanMate r low Q (cleanEdgeRawEqEquiv r low _ (cleanEdgeLengthCast r _ P c))=_
  rw [cleanEdgeRawEqEquiv_mate,cleanEdgeLengthCast_mate]
  rfl

theorem cleanActiveOpenWriterCleanEquiv_data (c : CleanEdge r l P) :
    cleanCellData r low Q ((T) c)=cleanCellData r l P c:=by
  change cleanCellData r low Q (cleanEdgeRawEqEquiv r low _ (cleanEdgeLengthCast r _ P c))=_
  rw [cleanEdgeRawEqEquiv_data,cleanEdgeLengthCast_data]

noncomputable def cleanActiveOpenWriterLabels : CleanRunLabels r α low Q N:=
  cleanRunLabelsRawEqEquiv r α low (cleanActiveOpenWriterRaw_eq r α l P E i) N
    (cleanRunLabelsLengthCastEquiv r α (setLength_current l b) P N E)

theorem cleanActiveOpenWriterLabels_apply (c : CleanEdge r l P) :
    (cleanActiveOpenWriterLabels r α l P E i).val (Quotient.mk _ ((T) c))=
      E.val (Quotient.mk _ c):=by
  change (cleanRunLabelsRawEqEquiv r α low _ N _).val
    (Quotient.mk _ (cleanEdgeRawEqEquiv r low _ (cleanEdgeLengthCast r _ P c)))=_
  rw [←cleanStrandClassRawEqEquiv_mk,cleanRunLabelsRawEqEquiv_apply,
    ←cleanStrandClassLengthCast_mk,cleanRunLabelsLengthCast_apply]

noncomputable def cleanActiveOpenWriterNormalizedAnchor (j : Fin 2) : CleanEdge r low Q:=
  (T) (a j)
local notation "anchor" => cleanActiveOpenWriterNormalizedAnchor r α l P E i hcopy

theorem cleanActiveOpenWriterNormalizedAnchor_selected (j : Fin 2) :
    (anchor j).val=openCleanSelectedOriginalEdge l b B j:=by
  apply originalEdge_eq_of_copy_value
  · exact (cleanActiveOpenWriterCleanEquiv_copy r α l P E i (a j)).trans
      (cleanActiveAnchor_copy r α l P E i hcopy (σ j))
  · exact cleanActiveOpenWriterCleanEquiv_position r α l P E i (a j)

theorem cleanActiveOpenWriterNormalizedAnchor_label (j : Fin 2) :
    (cleanActiveOpenWriterLabels r α l P E i).val (Quotient.mk _ (anchor j))=(i,σ j):=
  (cleanActiveOpenWriterLabels_apply r α l P E i (a j)).trans
    (cleanActiveOpenWriterAnchor_label r α l P E i hcopy j)

theorem cleanActiveOpenWriterNormalizedAnchor_stopped (j : Fin 2) :
    ∀d : CleanEdge r low Q,¬(CleanGoodEnd r α low Q (anchor j,(B).side j) ∧
      gramChronologicalNeighbor low (anchor j).val ((B).side j)=some d.val):=by
  exact cleanEnd_stopped_rawEq r α low (cleanActiveOpenWriterRaw_eq r α l P E i)
    (cleanEdgeLengthCast r (setLength_current l b) P (a j)) ((B).side j)
    (cleanEnd_stopped_lengthCast r α (setLength_current l b) P (a j) ((B).side j)
      (cleanActiveOpenWriterAnchor_no_enabled r α l P E i hcopy j))

theorem cleanActiveOpenWriterOrder_rev (j : Fin 2) : σ j.rev=(σ j).rev:=by
  change FiniteOpenDoubleGap.endpointSortOrder _ j.rev=
    (FiniteOpenDoubleGap.endpointSortOrder _ j).rev
  unfold FiniteOpenDoubleGap.endpointSortOrder
  split_ifs <;> fin_cases j <;> rfl

theorem cleanActiveOpenWriterNormalizedAnchor_mate (j : Fin 2) :
    cleanMate r low Q (anchor j)=anchor j.rev:=by
  change cleanMate r low Q ((T) (a j))=(T) (a j.rev)
  rw [cleanActiveOpenWriterCleanEquiv_mate]
  apply congrArg (T)
  change cleanMate r l P (cleanActiveAnchor r α l P E i (σ j))=
    cleanActiveAnchor r α l P E i (σ j.rev)
  rw [cleanActiveAnchor_mate,cleanActiveOpenWriterOrder_rev]

theorem cleanActiveAnchor_side_mate (j : Fin 2) :
    (cleanCellData r l P (cleanActiveAnchor r α l P E i j)).2
      (cleanActiveSide r α l P E i j)=cleanActiveSide r α l P E i j.rev:=by
  fin_cases j
  · rfl
  · change (cleanCellData r l P (cleanMate r l P (cleanActiveLast r α l P E i))).2
      ((cleanCellData r l P (cleanActiveLast r α l P E i)).2 1)=1
    rw [(cleanCellData_reverse r l P _).2,Equiv.symm_apply_apply]

theorem cleanActiveOpenWriterNormalizedAnchor_side (j : Fin 2) :
    (cleanCellData r low Q (anchor j)).2 ((B).side j)=(B).side j.rev:=by
  change (cleanCellData r low Q ((T) (a j))).2 ((B).side j)=(B).side j.rev
  rw [cleanActiveOpenWriterCleanEquiv_data]
  change (cleanCellData r l P (cleanActiveAnchor r α l P E i (σ j))).2
    (cleanActiveSide r α l P E i (σ j))=cleanActiveSide r α l P E i (σ j.rev)
  rw [cleanActiveAnchor_side_mate,cleanActiveOpenWriterOrder_rev]

theorem cleanActiveOpenWriter_crossing : StationaryGramSource.OpenClean.CrossMates («n» := n)
    (OpenClean.retainedDegree r l b) B S:=by
  have h:=OpenClean.crossMates_of_cleanCell_outward («n» := n) r l b B Q (anchor 0)
    (cleanActiveOpenWriterNormalizedAnchor_selected r α l P E i hcopy 0)
    ((congrArg Subtype.val (cleanActiveOpenWriterNormalizedAnchor_mate r α l P E i hcopy 0)).trans
      (cleanActiveOpenWriterNormalizedAnchor_selected r α l P E i hcopy 1))
    (cleanActiveOpenWriterNormalizedAnchor_side r α l P E i hcopy 0)
  simpa only [Equiv.symm_apply_apply] using h

theorem cleanActiveOpenWriterLabels_units (j : Fin N) :
    cleanRunUnits r α low Q (cleanActiveOpenWriterLabels r α l P E i) j=
      cleanRunUnits r α l P E j:=by
  unfold cleanActiveOpenWriterLabels
  rw [cleanRunUnits_rawEq]
  exact cleanRunUnits_lengthCast r α (setLength_current l b) P E j

theorem cleanActiveOpenWriterLabels_source (j : Fin N) :
    cleanRunSource r α low Q (cleanActiveOpenWriterLabels r α l P E i) j=
      cleanRunSource r α l P E j:=by
  unfold cleanActiveOpenWriterLabels
  rw [cleanRunSource_rawEq]
  exact cleanRunSource_lengthCast r α (setLength_current l b) P E j

theorem cleanActiveOpenWriterLabels_target (j : Fin N) :
    cleanRunTarget r α low Q (cleanActiveOpenWriterLabels r α l P E i) j=
      cleanRunTarget r α l P E j:=by
  unfold cleanActiveOpenWriterLabels
  rw [cleanRunTarget_rawEq]
  exact cleanRunTarget_lengthCast r α (setLength_current l b) P E j

theorem cleanActiveOpenWriterLabels_last :
    cleanActiveLast r α low Q (cleanActiveOpenWriterLabels r α l P E i) i=
      (T) (cleanActiveLast r α l P E i):=by
  unfold cleanActiveOpenWriterLabels
  rw [cleanActiveLast_rawEq]
  apply congrArg (cleanEdgeRawEqEquiv r low (cleanActiveOpenWriterRaw_eq r α l P E i))
  exact cleanActiveLast_lengthCast r α (setLength_current l b) P E i

include hcopy in
theorem cleanActiveOpenWriter_rows (hrows : NoSingletonRows r α l P) :
    NoSingletonRows r α low Q:=
  (noSingletonRows_rawEq_iff r α low (cleanActiveOpenWriterRaw_eq r α l P E i)).mpr
    ((noSingletonRows_lengthCast_iff r α (setLength_current l b) P).mpr hrows)
end Chart
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `open_writer_state` -/

section

/-! The genuine same-copy unit writer on the intrinsic raw state.
All oriented labels are transported on the same external Fin N. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N) (i : Fin N)

theorem openWriterCopyEq (hs : X.source i=X.target i) :
    (X.mate i).val.1=(X.last i).val.1:=by
  rw [mate_target,last_source]
  exact hs.symm

noncomputable def openWriterCopy : I:=(X.last i).val.1

variable (hs : X.source i=X.target i)
local notation "b" => openWriterCopy X i
local notation "n" => X.length b
local notation "B" => cleanActiveOpenWriterBoundary r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "σ" => cleanActiveOpenWriterOrder r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "S" => cleanActiveOpenWriterRaw r α X.length X.raw X.labels i
local notation "anchor" => cleanActiveOpenWriterNormalizedAnchor r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "ha" => cleanActiveOpenWriterNormalizedAnchor_selected r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "hP" => cleanActiveOpenWriter_crossing r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "hstop" => cleanActiveOpenWriterNormalizedAnchor_stopped r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "hrows" => cleanActiveOpenWriter_rows r α X.length X.raw X.labels i (openWriterCopyEq X i hs) X.rows
local notation "A" => cleanActiveOpenWriterLabels r α X.length X.raw X.labels i

noncomputable def writeOpen (π : Equiv.Perm (Fin 2)) : RawCleanUnitState r α N where
  length:=setLength X.length b (n+2)
  raw:=OpenClean.rawInsert («n» := n) r X.length b (B).layout (B).side π
    (OpenClean.rawPairingEquiv r X.length b n S)
  labels:=OpenClean.cleanPendantRunLabelsEquiv («n» := n) r α X.length b B π S hP anchor ha hstop hrows N A
  rows:=(OpenClean.clean_noSingletonRows_iff («n» := n) r α X.length b B π S hP).mpr hrows

theorem writeOpen_units (π : Equiv.Perm (Fin 2)) (j : Fin N) :
    (writeOpen X i hs π).units j=X.units j+if i=j then 1 else 0:=by
  have h:=OpenClean.cleanPendantRunLabelsEquiv_permuted_units («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows A i σ
    (cleanActiveOpenWriterNormalizedAnchor_label r α X.length X.raw X.labels i (openWriterCopyEq X i hs)) j
  exact h.trans (congrArg (fun q : ℕ=>q+if i=j then 1 else 0)
    (cleanActiveOpenWriterLabels_units r α X.length X.raw X.labels i j))

theorem writeOpen_positive (π : Equiv.Perm (Fin 2)) :
    0<(writeOpen X i hs π).units i:=by
  rw [writeOpen_units,ite_eq_left rfl]
  omega

theorem writeOpen_source (π : Equiv.Perm (Fin 2)) (j : Fin N) :
    (writeOpen X i hs π).source j=X.source j:=
  (OpenClean.cleanPendantRunLabelsEquiv_source («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows A j).trans
      (cleanActiveOpenWriterLabels_source r α X.length X.raw X.labels i j)

theorem writeOpen_target (π : Equiv.Perm (Fin 2)) (j : Fin N) :
    (writeOpen X i hs π).target j=X.target j:=
  (OpenClean.cleanPendantRunLabelsEquiv_target («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows A j).trans
      (cleanActiveOpenWriterLabels_target r α X.length X.raw X.labels i j)

theorem writeOpen_distinctAt_iff (π : Equiv.Perm (Fin 2)) (j : Fin N) :
    (writeOpen X i hs π).DistinctAt j↔X.DistinctAt j:=by
  change (writeOpen X i hs π).source j≠(writeOpen X i hs π).target j↔X.source j≠X.target j
  rw [writeOpen_source,writeOpen_target]
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `open_reader_raw` -/

section

/-! The actual positive same-copy reader computes its lower raw word
and genuine row domain before any component/label inverse is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Reader
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i)
  (hs : X.source i=X.target i)

include hs in

noncomputable def openReadCopy : I:=cleanOpenCopy r X.length X.raw (X.last i)
noncomputable def openReadWidth : ℕ:=cleanOpenLength r X.length X.raw (X.last i)
noncomputable def openReadLength : I→ℕ:=cleanOpenLowerLength r X.length X.raw (X.last i)
noncomputable def openReadUpperLength : I→ℕ:=cleanOpenUpperLength r X.length X.raw (X.last i)
local notation "b" => openReadCopy X i
local notation "n" => openReadWidth X i
local notation "low" => openReadLength X i
local notation "up" => openReadUpperLength X i
local notation "hc" => openWriterCopyEq X i hs

noncomputable def openReadRaw : RawPairing r low:=
  cleanActiveOpenErasedRaw r α X.length X.raw X.labels i hu hc
noncomputable def openReadBoundary : FiniteOpenDoubleGap.Boundary n:=
  cleanActiveOpenBoundary r α X.length X.raw X.labels i hu hc
local notation "Q" => openReadRaw X i hu hs
local notation "B" => openReadBoundary X i hu hs

noncomputable def openReadStationaryRaw : StationaryGramSource.RawPairing
    (OpenClean.retainedDegree r X.length b) n:=
  (OpenClean.rawPairingEquiv r X.length b n).symm Q
local notation "S" => openReadStationaryRaw X i hu hs
noncomputable def openReadBaseRaw : RawPairing r low:=OpenClean.rawPairingEquiv r X.length b n S
local notation "P₀" => openReadBaseRaw X i hu hs

theorem openReadBaseRaw_eq : P₀=Q:=Equiv.apply_symm_apply _ _

noncomputable def openReadUpperRaw : RawPairing r up:=
  cleanOpenNormalizedRaw r X.length X.raw (X.last i) hc
noncomputable def openReadUpperCell : CleanEdge r up (openReadUpperRaw X i hs):=
  cleanOpenNormalizedCell r X.length X.raw (X.last i) hc
noncomputable def openReadLetter : Equiv.Perm (Fin 2):=
  (cleanCellData r up (openReadUpperRaw X i hs) (openReadUpperCell X i hs)).1
local notation "U" => openReadUpperRaw X i hs
local notation "π" => openReadLetter X i hs

theorem openRead_crossing : StationaryGramSource.OpenClean.CrossMates
    (OpenClean.retainedDegree r X.length b) B S:=
  cleanActiveOpen_lower_crossing r α X.length X.raw X.labels i hu hc

include hs in
theorem openReadUpperLength_eq : up=X.length:=cleanOpenUpperLength_eq r X.length X.raw (X.last i) hc

theorem openRead_raw_rebuild : OpenClean.rawInsert r X.length b (B).layout (B).side π P₀=U:=by
  have h:=cleanActiveOpen_outward_rebuild r α X.length X.raw X.labels i hu hc
  have hh:=congrArg (rawLengthCast r (openReadUpperLength_eq X i hs).symm) h
  have hi:=rawLengthCast_inverse r (openReadUpperLength_eq X i hs).symm
    (OpenClean.rawInsert r X.length b (B).layout (B).side π Q)
  have hr : OpenClean.rawInsert r X.length b (B).layout (B).side π Q=U:=hi.symm.trans hh
  exact (congrArg (OpenClean.rawInsert r X.length b (B).layout (B).side π)
    (openReadBaseRaw_eq X i hu hs)).trans hr

theorem openRead_upper_rows : NoSingletonRows r α up U:=
  (noSingletonRows_lengthCast_iff r α (openReadUpperLength_eq X i hs).symm X.raw).mpr X.rows

theorem openRead_base_rows : NoSingletonRows r α low P₀:=by
  have hr : NoSingletonRows r α up
      (OpenClean.rawInsert r X.length b (B).layout (B).side π P₀):=
    (noSingletonRows_rawEq_iff r α up (openRead_raw_rebuild X i hu hs).symm).mpr
      (openRead_upper_rows X i hs)
  exact (OpenClean.clean_noSingletonRows_iff r α X.length b B π S
    (openRead_crossing X i hu hs)).mp hr

theorem openRead_rows : NoSingletonRows r α low Q:=
  (noSingletonRows_rawEq_iff r α low (openReadBaseRaw_eq X i hu hs)).mpr
    (openRead_base_rows X i hu hs)
end Reader
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `open_reader_addresses` -/

section

/-! Both fresh addresses and outward directions of the genuine reader
are computed from the original ALL-labeled last/mate pair. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open CompressedLiftGram.SchurSourcePhysical.Stationary (openCleanFreshEdge)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Addresses
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i)
  (hs : X.source i=X.target i)
local notation "hc" => openWriterCopyEq X i hs
local notation "b" => openReadCopy X i
local notation "n" => openReadWidth X i
local notation "up" => openReadUpperLength X i
local notation "U" => openReadUpperRaw X i hs
local notation "B" => openReadBoundary X i hu hs

noncomputable def openReadSortOrder : Equiv.Perm (Fin 2):=
  if cleanOpenPivotA r X.length X.raw (X.last i) hc<
      cleanOpenPivotB r X.length X.raw (X.last i) hc
    then Equiv.refl _ else Equiv.swap 0 1
local notation "σ" => openReadSortOrder X i hs

noncomputable def openReadSortedOriginal (j : Fin 2) : CleanEdge r X.length X.raw:=X.anchor i (σ j)
local notation "a" => openReadSortedOriginal X i hs

noncomputable def openReadUpperCleanEquiv : CleanEdge r X.length X.raw≃CleanEdge r up U:=
  cleanEdgeLengthCast r (openReadUpperLength_eq X i hs).symm X.raw
local notation "T" => openReadUpperCleanEquiv X i hs

theorem openReadSortOrder_rev (j : Fin 2) : σ j.rev=(σ j).rev:=by
  unfold openReadSortOrder
  split_ifs <;> fin_cases j <;> rfl

theorem openReadSortedOriginal_mate (j : Fin 2) :
    cleanMate r X.length X.raw (a j)=a j.rev:=by
  change cleanMate r X.length X.raw (X.anchor i (σ j))=X.anchor i (σ j.rev)
  rw [anchor_mate,openReadSortOrder_rev]

theorem openReadUpperCleanEquiv_mate (c : CleanEdge r X.length X.raw) :
    cleanMate r up U ((T) c)=(T) (cleanMate r X.length X.raw c):=
  cleanEdgeLengthCast_mate r (openReadUpperLength_eq X i hs).symm X.raw c

theorem openReadUpperCleanEquiv_sorted_zero : (T) (a 0)=openReadUpperCell X i hs:=by
  by_cases h : cleanOpenPivotA r X.length X.raw (X.last i) hc<
      cleanOpenPivotB r X.length X.raw (X.last i) hc
  · simp only [openReadSortedOriginal,openReadSortOrder,openReadUpperCell,cleanOpenNormalizedCell,ite_eq_left h,Equiv.refl_apply,
      anchor,cleanActiveAnchor,ite_true]
    all_goals rfl
  · simp only [openReadSortedOriginal,openReadSortOrder,openReadUpperCell,cleanOpenNormalizedCell,ite_eq_right h,Equiv.swap_apply_left,
      anchor,cleanActiveAnchor,show (1 : Fin 2)≠0 by decide,ite_false]
    all_goals rfl

theorem openReadUpperCleanEquiv_sorted_one :
    (T) (a 1)=cleanMate r up U (openReadUpperCell X i hs):=by
  have hm:=openReadSortedOriginal_mate X i hs 0
  have hc0:=openReadUpperCleanEquiv_sorted_zero X i hs
  exact (congrArg (T) hm).symm.trans
    ((openReadUpperCleanEquiv_mate X i hs (a 0)).symm.trans
      (congrArg (cleanMate r up U) hc0))

theorem openRead_fresh_address (j : Fin 2) :
    ((T) (a j)).val=openCleanFreshEdge X.length b (B).layout j:=by
  have hB:=cleanActiveOpenBoundary_layout r α X.length X.raw X.labels i hu hc
  fin_cases j
  · have h0:=cleanOpenNormalizedCell_left r X.length X.raw (X.last i) hc
    exact (congrArg Subtype.val (openReadUpperCleanEquiv_sorted_zero X i hs)).trans
      (h0.trans (congrArg (fun L=>openCleanFreshEdge X.length b L 0) hB).symm)
  · have h1:=cleanOpenNormalizedCell_right r X.length X.raw (X.last i) hc
    exact (congrArg Subtype.val (openReadUpperCleanEquiv_sorted_one X i hs)).trans
      (h1.trans (congrArg (fun L=>openCleanFreshEdge X.length b L 1) hB).symm)

theorem openRead_boundary_side (j : Fin 2) : (B).side j=X.side i (σ j):=by
  have hu0 : 0< cleanRunUnits r α X.length X.raw X.labels i:=hu
  have hd:=congrArg (fun η : Equiv.Perm (Fin 2)=>η 1)
    (cleanActiveOpenLowerAnchor_direction r α X.length X.raw X.labels i hu0 hc)
  have hside : cleanActiveOpenSortedSide r α X.length X.raw X.labels i hu0 hc j=
      cleanActiveSide r α X.length X.raw X.labels i (σ j):=by
    by_cases h : cleanOpenPivotA r X.length X.raw
        (cleanActiveLast r α X.length X.raw X.labels i) hc<
      cleanOpenPivotB r X.length X.raw (cleanActiveLast r α X.length X.raw X.labels i) hc
    · have hX : cleanOpenPivotA r X.length X.raw (X.last i) hc<
          cleanOpenPivotB r X.length X.raw (X.last i) hc:=h
      by_cases hj : j=0
      · subst j
        simp only [cleanActiveOpenSortedSide,ite_eq_left h,openReadSortOrder,ite_eq_left hX,
          Equiv.refl_apply,cleanActiveSide,ite_true]
      · have hj1 : j=1:=by
          apply Fin.ext
          have hz : j.val≠0:=fun hv=>hj (Fin.ext hv)
          have hb:=j.isLt
          change j.val=1
          omega
        subst j
        simpa only [cleanActiveOpenSortedSide,ite_eq_left h,openReadSortOrder,ite_eq_left hX,
          Equiv.refl_apply,cleanActiveSide,show (1 : Fin 2)≠0 by decide,ite_false] using hd
    · have hX : ¬cleanOpenPivotA r X.length X.raw (X.last i) hc<
          cleanOpenPivotB r X.length X.raw (X.last i) hc:=h
      by_cases hj : j=0
      · subst j
        simpa only [cleanActiveOpenSortedSide,ite_eq_right h,openReadSortOrder,ite_eq_right hX,
          Equiv.swap_apply_left,cleanActiveSide,ite_true,
          show (1 : Fin 2)≠0 by decide,ite_false] using hd
      · have hj1 : j=1:=by
          apply Fin.ext
          have hz : j.val≠0:=fun hv=>hj (Fin.ext hv)
          have hb:=j.isLt
          change j.val=1
          omega
        subst j
        simp only [cleanActiveOpenSortedSide,ite_eq_right h,openReadSortOrder,ite_eq_right hX,
          Equiv.swap_apply_right,cleanActiveSide,ite_true,show (1 : Fin 2)≠0 by decide,ite_false]
  exact (cleanActiveOpenBoundary_side r α X.length X.raw X.labels i hu0 hc j).trans hside

end Addresses
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `open_reader_stopped` -/

section

/-! Actual upper stopping derives actual lower stopping before the
component equivalence or any lower oriented label map is constructed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open CompressedLiftGram (gramCorePathSidePerm gramCorePathSidePerm_zero)
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary (openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Stopping
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i)
  (hs : X.source i=X.target i)
local notation "hc" => openWriterCopyEq X i hs
local notation "b" => openReadCopy X i
local notation "n" => openReadWidth X i
local notation "low" => openReadLength X i
local notation "up" => openReadUpperLength X i
local notation "B" => openReadBoundary X i hu hs
local notation "π" => openReadLetter X i hs
local notation "S" => openReadStationaryRaw X i hu hs
local notation "P₀" => openReadBaseRaw X i hu hs
local notation "U" => openReadUpperRaw X i hs
noncomputable def openReadPrimitiveRaw : RawPairing r up:=
  OpenClean.rawInsert r X.length b (B).layout (B).side π P₀
local notation "Z" => openReadPrimitiveRaw X i hu hs
local notation "T" => openReadUpperCleanEquiv X i hs
local notation "a" => openReadSortedOriginal X i hs
local notation "σ" => openReadSortOrder X i hs

noncomputable def openReadAnchor (j : Fin 2) : CleanEdge r low P₀:=
  cleanEdgeRawEqEquiv r low (openReadBaseRaw_eq X i hu hs).symm
    (cleanActiveOpenSortedPair r α X.length X.raw X.labels i hu hc j)
local notation "anchor" => openReadAnchor X i hu hs

theorem openReadAnchor_selected (j : Fin 2) :
    (anchor j).val=openCleanSelectedOriginalEdge X.length b B j:=by
  exact (cleanEdgeRawEqEquiv_val r low (openReadBaseRaw_eq X i hu hs).symm
    (cleanActiveOpenSortedPair r α X.length X.raw X.labels i hu hc j)).trans
      (cleanActiveOpenSortedPair_selected r α X.length X.raw X.labels i hu hc j)

noncomputable def openReadCarrier : CleanEdge r low P₀⊕Fin 2≃CleanEdge r up Z:=
  OpenClean.cleanEdgeCarrierEquiv r X.length b (B).layout (B).side π P₀
local notation "C" => openReadCarrier X i hu hs

theorem openReadCarrier_fresh_eq (j : Fin 2) :
    (C) (.inr j)=cleanEdgeRawEqEquiv r up (openRead_raw_rebuild X i hu hs).symm ((T) (a j)):=by
  apply Subtype.ext
  exact (openRead_fresh_address X i hu hs j).symm.trans
    (cleanEdgeRawEqEquiv_val r up (openRead_raw_rebuild X i hu hs).symm ((T) (a j))).symm

theorem openRead_fresh_stopped (j : Fin 2) (d : CleanEdge r up Z) :
    ¬(CleanGoodEnd r α up Z ((C) (.inr j),gramCorePathSidePerm ((B).side j) 0) ∧
      gramChronologicalNeighbor up ((C) (.inr j)).val ((B).side j)=some d.val):=by
  have ho : ∀c : CleanEdge r X.length X.raw,
      ¬(CleanGoodEnd r α X.length X.raw (a j,(B).side j) ∧
        gramChronologicalNeighbor X.length (a j).val ((B).side j)=some c.val):=by
    intro c h
    have hh:=Eq.mp (congrArg (fun t : Fin 2=>
      CleanGoodEnd r α X.length X.raw (a j,t) ∧
        gramChronologicalNeighbor X.length (a j).val t=some c.val)
      (openRead_boundary_side X i hu hs j)) h
    exact X.anchor_no_enabled i (σ j) c hh.1 hh.2
  have hn:=cleanEnd_stopped_lengthCast r α (openReadUpperLength_eq X i hs).symm
    X.raw (a j) ((B).side j) ho
  have hz:=cleanEnd_stopped_rawEq r α up (openRead_raw_rebuild X i hu hs).symm
    ((T) (a j)) ((B).side j) hn
  have he : ((C) (.inr j),gramCorePathSidePerm ((B).side j) 0)=
      (cleanEdgeRawEqEquiv r up (openRead_raw_rebuild X i hu hs).symm ((T) (a j)),(B).side j):=
    Prod.ext (openReadCarrier_fresh_eq X i hu hs j) (gramCorePathSidePerm_zero ((B).side j))
  exact Eq.mpr (congrArg (fun z : CleanEdge r up Z×Fin 2=>
    ¬(CleanGoodEnd r α up Z z ∧
      gramChronologicalNeighbor up z.1.val ((B).side j)=some d.val)) he) (hz d)

theorem openReadAnchor_stopped (j : Fin 2) (d : CleanEdge r low P₀) :
    ¬(CleanGoodEnd r α low P₀ (anchor j,(B).side j) ∧
      gramChronologicalNeighbor low (anchor j).val ((B).side j)=some d.val):=
  OpenClean.clean_lower_stopped_of_fresh_stopped («n» := n) r α X.length b B π S
    (openRead_crossing X i hu hs) anchor (openReadAnchor_selected X i hu hs)
    (openRead_base_rows X i hu hs) (openRead_fresh_stopped X i hu hs) j d
end Stopping
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `open_lower_boundary` -/

section

/-! The genuine lower raw last/mate pair recovers the reader's ordered
boundary by deterministic sorting. No lower labels or writer chart are
supplied: both endpoint directions come from the actual lower clean cell. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section LowerBoundary
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i)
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
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
