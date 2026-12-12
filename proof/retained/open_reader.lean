import proof.retained.open_geometry
import graph.multi.walk.clean.unit_equiv

open scoped Classical
set_option maxHeartbeats 400000

/-! The genuine same-copy unit writer on the intrinsic raw state.
All oriented labels are transported on the same external Fin N. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : actualProtectedCleanState r α N) (i : Fin N)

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

noncomputable def writeOpen (π : Equiv.Perm (Fin 2)) : actualProtectedCleanState r α N where
  length:=setLength X.length b (n+2)
  raw:=OpenClean.rawInsert («n» := n) r X.length b (B).layout (B).side π
    (OpenClean.rawPairingEquiv r X.length b n S)
  labels:=OpenCleanProtected.pendantRunLabelsEquivOfProtected («n» := n) r α X.length b B π S hP anchor ha hstop hrows N A
  rows:=(OpenTransport.rawInsert_domain_iff («n» := n) r α X.length b B π S hP).mpr hrows

theorem writeOpen_units (π : Equiv.Perm (Fin 2)) (j : Fin N) :
    (writeOpen X i hs π).units j=X.units j+if i=j then 1 else 0:=by
  have h:=OpenCleanProtected.pendantRunLabelsEquivOfProtected_permuted_units («n» := n) r α X.length b B π S hP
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
  (OpenCleanProtected.pendantRunLabelsEquivOfProtected_source («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows A j).trans
      (cleanActiveOpenWriterLabels_source r α X.length X.raw X.labels i j)

theorem writeOpen_target (π : Equiv.Perm (Fin 2)) (j : Fin N) :
    (writeOpen X i hs π).target j=X.target j:=
  (OpenCleanProtected.pendantRunLabelsEquivOfProtected_target («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows A j).trans
      (cleanActiveOpenWriterLabels_target r α X.length X.raw X.labels i j)

theorem writeOpen_distinctAt_iff (π : Equiv.Perm (Fin 2)) (j : Fin N) :
    (writeOpen X i hs π).DistinctAt j↔X.DistinctAt j:=by
  change (writeOpen X i hs π).source j≠(writeOpen X i hs π).target j↔X.source j≠X.target j
  rw [writeOpen_source,writeOpen_target]
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The actual positive same-copy reader computes its lower raw word
and genuine row domain before any component/label inverse is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Reader
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i)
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

theorem openRead_upper_rows : NoSingletonOutsideProtected r α up U:=
  (noSingletonOutsideProtected_lengthCast_iff r α (openReadUpperLength_eq X i hs).symm X.raw).mpr X.rows

theorem openRead_base_rows : NoSingletonOutsideProtected r α low P₀:=by
  have hr : NoSingletonOutsideProtected r α up
      (OpenClean.rawInsert r X.length b (B).layout (B).side π P₀):=
    (noSingletonOutsideProtected_rawEq_iff r α up (openRead_raw_rebuild X i hu hs).symm).mpr
      (openRead_upper_rows X i hs)
  exact (OpenTransport.rawInsert_domain_iff r α X.length b B π S
    (openRead_crossing X i hu hs)).mp hr

theorem openRead_rows : NoSingletonOutsideProtected r α low Q:=
  (noSingletonOutsideProtected_rawEq_iff r α low (openReadBaseRaw_eq X i hu hs)).mpr
    (openRead_base_rows X i hu hs)
end Reader
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Both fresh addresses and outward directions of the genuine reader
are computed from the original ALL-labeled last/mate pair. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical.Stationary (openCleanFreshEdge)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Addresses
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i)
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
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Actual upper stopping derives actual lower stopping before the
component equivalence or any lower oriented label map is constructed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open CompressedLiftGram (gramCorePathSidePerm gramCorePathSidePerm_zero)
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary (openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Stopping
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i)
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
  OpenCleanProtected.clean_lower_stopped_of_fresh_stopped («n» := n) r α X.length b B π S
    (openRead_crossing X i hu hs) anchor (openReadAnchor_selected X i hu hs)
    (openRead_base_rows X i hu hs) (openRead_fresh_stopped X i hu hs) j d
end Stopping
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The actual reader pulls back ALL oriented labels, after the actual
lower row domain and stopping conditions have already been proved. -/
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

noncomputable def openReadNormalizedLabels : CleanRunLabels r α up U N:=
  cleanRunLabelsLengthCastEquiv r α (openReadUpperLength_eq X i hs).symm X.raw N X.labels

noncomputable def openReadUpperLabels : CleanRunLabels r α up Z N:=
  (cleanRunLabelsRawEqEquiv r α up (openRead_raw_rebuild X i hu hs) N).symm
    (openReadNormalizedLabels X i hs)

noncomputable def openReadLabelsEquiv : CleanRunLabels r α low P₀ N≃CleanRunLabels r α up Z N:=
  OpenCleanProtected.pendantRunLabelsEquivOfProtected («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows N
local notation "L" => openReadLabelsEquiv X i hu hs

noncomputable def openReadLabels : CleanRunLabels r α low P₀ N:=
  (L).symm (openReadUpperLabels X i hu hs)

omit [Fintype I] in
private theorem rawEq_clean_roundtrip (ρ : F→ℕ) (l : I→ℕ)
    {P Q : RawPairing ρ l} (h : P=Q) (c : CleanEdge ρ l Q) :
    cleanEdgeRawEqEquiv ρ l h (cleanEdgeRawEqEquiv ρ l h.symm c)=c:=by
  cases h
  rfl

set_option maxHeartbeats 400000 in
private theorem openReadUpperLabels_fresh (j : Fin 2) :
    (openReadUpperLabels X i hu hs).val (Quotient.mk _ ((C) (.inr j)))=(i,σ j):=by
  let E:=cleanRunLabelsRawEqEquiv r α up (openRead_raw_rebuild X i hu hs) N
  let A:=openReadUpperLabels X i hu hs
  have hE : E A=openReadNormalizedLabels X i hs:=E.apply_symm_apply _
  have hev:=cleanRunLabelsRawEqEquiv_apply r α up (openRead_raw_rebuild X i hu hs)
    A (Quotient.mk _ ((C) (.inr j)))
  have heq:=congrArg (fun D : CleanRunLabels r α up U N=>D.val
    (cleanStrandClassRawEqEquiv r α up (openRead_raw_rebuild X i hu hs)
      (Quotient.mk _ ((C) (.inr j))))) hE
  have hf : cleanEdgeRawEqEquiv r up (openRead_raw_rebuild X i hu hs) ((C) (.inr j))=(T) (a j):=
    (congrArg (cleanEdgeRawEqEquiv r up (openRead_raw_rebuild X i hu hs))
      (openReadCarrier_fresh_eq X i hu hs j)).trans
        (rawEq_clean_roundtrip r up (openRead_raw_rebuild X i hu hs) ((T) (a j)))
  have hq : cleanStrandClassRawEqEquiv r α up (openRead_raw_rebuild X i hu hs)
      (Quotient.mk _ ((C) (.inr j)))=
      cleanStrandClassLengthCastEquiv r α (openReadUpperLength_eq X i hs).symm X.raw
        (Quotient.mk _ (a j)):=
    (cleanStrandClassRawEqEquiv_mk r α up (openRead_raw_rebuild X i hu hs) ((C) (.inr j))).trans
      ((congrArg (Quotient.mk (cleanStrandSetoid r α up U)) hf).trans
        (cleanStrandClassLengthCast_mk r α (openReadUpperLength_eq X i hs).symm X.raw (a j)).symm)
  exact hev.symm.trans (heq.trans ((congrArg (openReadNormalizedLabels X i hs).val hq).trans
    ((cleanRunLabelsLengthCast_apply r α (openReadUpperLength_eq X i hs).symm X.raw X.labels
      (Quotient.mk _ (a j))).trans (X.anchor_label i (σ j)))))

theorem openReadLabels_forward : (L) (openReadLabels X i hu hs)=openReadUpperLabels X i hu hs:=
  (L).apply_symm_apply _

theorem openReadAnchor_label (j : Fin 2) :
    (openReadLabels X i hu hs).val (Quotient.mk _ (anchor j))=(i,σ j):=by
  have hev:=OpenCleanProtected.pendantRunLabelsEquivOfProtected_apply («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows (openReadLabels X i hu hs) (Quotient.mk _ ((C) (.inr j)))
  have heq:=congrArg (fun D : CleanRunLabels r α up Z N=>D.val (Quotient.mk _ ((C) (.inr j))))
    (openReadLabels_forward X i hu hs)
  have hc:=congrArg (openReadLabels X i hu hs).val
    (OpenCleanProtected.pendantStrandEquivOfProtected_fresh («n» := n) r α X.length b B π S hP
      anchor ha hstop hrows j)
  exact hc.symm.trans (hev.symm.trans (heq.trans (openReadUpperLabels_fresh X i hu hs j)))

noncomputable def readOpen : actualProtectedCleanState r α N where
  length:=low
  raw:=P₀
  labels:=openReadLabels X i hu hs
  rows:=hrows
local notation "Y" => readOpen X i hu hs

noncomputable def openReadPrimary : Fin 2:=(σ).symm 0
local notation "primary" => openReadPrimary X i hs

private theorem openReadPrimary_side : (B).side primary=1:=by
  have hp : σ primary=0:=(σ).apply_symm_apply 0
  exact (openRead_boundary_side X i hu hs primary).trans ((congrArg (X.side i) hp).trans rfl)

theorem readOpen_last : (Y).last i=anchor primary:=by
  have hp : σ primary=0:=(σ).apply_symm_apply 0
  have hl : (openReadLabels X i hu hs).val (Quotient.mk _ (anchor primary))=(i,0):=
    (openReadAnchor_label X i hu hs primary).trans (congrArg (fun t : Fin 2=>(i,t)) hp)
  have hc : Quotient.mk _ (anchor primary)=cleanLabeledStrand r α low P₀
      (openReadLabels X i hu hs) i 0:=
    (openReadLabels X i hu hs).val.injective
      (hl.trans ((openReadLabels X i hu hs).val.apply_symm_apply (i,0)).symm)
  have hstop1 (d : CleanEdge r low P₀) : ¬(CleanGoodEnd r α low P₀ (anchor primary,1) ∧
      CompressedLiftGram.SchurSourcePhysical.gramChronologicalNeighbor low (anchor primary).val 1=some d.val):=by
    intro h
    apply openReadAnchor_stopped X i hu hs primary d
    exact Eq.mpr (congrArg (fun t : Fin 2=>CleanGoodEnd r α low P₀ (anchor primary,t) ∧
      CompressedLiftGram.SchurSourcePhysical.gramChronologicalNeighbor low (anchor primary).val t=some d.val)
      (openReadPrimary_side X i hu hs)) h
  exact (cleanActiveLast_eq_last r α low P₀ (openReadLabels X i hu hs) i (anchor primary) hc).trans
    (cleanStrandLast_eq_of_stopped r α low P₀ (anchor primary) hstop1)

theorem readOpen_mate : (Y).mate i=anchor (primary).rev:=
  (congrArg (cleanMate r low P₀) (readOpen_last X i hu hs)).trans
    (OpenClean.clean_selected_anchor_mate («n» := n) r X.length b B S hP anchor ha primary).1

private theorem openReadUpperLabels_units (j : Fin N) :
    cleanRunUnits r α up Z (openReadUpperLabels X i hu hs) j=X.units j:=by
  let E:=cleanRunLabelsRawEqEquiv r α up (openRead_raw_rebuild X i hu hs) N
  have he : E (openReadUpperLabels X i hu hs)=openReadNormalizedLabels X i hs:=E.apply_symm_apply _
  have hr:=cleanRunUnits_rawEq r α up (openRead_raw_rebuild X i hu hs)
    (openReadUpperLabels X i hu hs) j
  have heq:=congrArg (fun D : CleanRunLabels r α up U N=>cleanRunUnits r α up U D j) he
  exact hr.symm.trans (heq.trans
    (cleanRunUnits_lengthCast r α (openReadUpperLength_eq X i hs).symm X.raw X.labels j))

theorem readOpen_units_add (j : Fin N) : (Y).units j+(if i=j then 1 else 0)=X.units j:=by
  have hp:=OpenCleanProtected.pendantRunLabelsEquivOfProtected_permuted_units («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows (openReadLabels X i hu hs) i σ (openReadAnchor_label X i hu hs) j
  have heq:=congrArg (fun D : CleanRunLabels r α up Z N=>cleanRunUnits r α up Z D j)
    (openReadLabels_forward X i hu hs)
  exact hp.symm.trans (heq.trans (openReadUpperLabels_units X i hu hs j))
end Labels
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! All original source/target copies survive the intrinsic OPEN reader. -/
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

private theorem upperLabels_source (j : Fin N) :
    cleanRunSource r α up Z (openReadUpperLabels X i hu hs) j=X.source j:=by
  let E:=cleanRunLabelsRawEqEquiv r α up (openRead_raw_rebuild X i hu hs) N
  have he : E (openReadUpperLabels X i hu hs)=openReadNormalizedLabels X i hs:=E.apply_symm_apply _
  have hr:=cleanRunSource_rawEq r α up (openRead_raw_rebuild X i hu hs)
    (openReadUpperLabels X i hu hs) j
  have heq:=congrArg (fun D : CleanRunLabels r α up U N=>cleanRunSource r α up U D j) he
  exact hr.symm.trans (heq.trans
    (cleanRunSource_lengthCast r α (openReadUpperLength_eq X i hs).symm X.raw X.labels j))

private theorem upperLabels_target (j : Fin N) :
    cleanRunTarget r α up Z (openReadUpperLabels X i hu hs) j=X.target j:=by
  let E:=cleanRunLabelsRawEqEquiv r α up (openRead_raw_rebuild X i hu hs) N
  have he : E (openReadUpperLabels X i hu hs)=openReadNormalizedLabels X i hs:=E.apply_symm_apply _
  have hr:=cleanRunTarget_rawEq r α up (openRead_raw_rebuild X i hu hs)
    (openReadUpperLabels X i hu hs) j
  have heq:=congrArg (fun D : CleanRunLabels r α up U N=>cleanRunTarget r α up U D j) he
  exact hr.symm.trans (heq.trans
    (cleanRunTarget_lengthCast r α (openReadUpperLength_eq X i hs).symm X.raw X.labels j))

theorem readOpen_source (j : Fin N) : (Y).source j=X.source j:=by
  have hp:=OpenCleanProtected.pendantRunLabelsEquivOfProtected_source («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows (openReadLabels X i hu hs) j
  have heq:=congrArg (fun D : CleanRunLabels r α up Z N=>cleanRunSource r α up Z D j)
    (openReadLabels_forward X i hu hs)
  exact hp.symm.trans (heq.trans (upperLabels_source X i hu hs j))

theorem readOpen_target (j : Fin N) : (Y).target j=X.target j:=by
  have hp:=OpenCleanProtected.pendantRunLabelsEquivOfProtected_target («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows (openReadLabels X i hu hs) j
  have heq:=congrArg (fun D : CleanRunLabels r α up Z N=>cleanRunTarget r α up Z D j)
    (openReadLabels_forward X i hu hs)
  exact hp.symm.trans (heq.trans (upperLabels_target X i hu hs j))

theorem readOpen_distinctAt_iff (j : Fin N) : (Y).DistinctAt j↔X.DistinctAt j:=by
  change (Y).source j≠(Y).target j↔X.source j≠X.target j
  rw [readOpen_source,readOpen_target]

theorem readOpen_sameCopy : (Y).source i=(Y).target i:=
  (readOpen_source X i hu hs i).trans (hs.trans (readOpen_target X i hu hs i).symm)

theorem readOpen_units : (Y).units i=X.units i-1:=by
  have h:=readOpen_units_add X i hu hs i
  rw [ite_eq_left rfl] at h
  omega

theorem readOpen_units_other (j : Fin N) (hj : i≠j) : (Y).units j=X.units j:=by
  have h:=readOpen_units_add X i hu hs j
  simpa only [ite_eq_right hj,Nat.add_zero] using h
end Labels
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The same-copy writer recovers its actual ALL-labeled last,
penultimate and independent two-port letter after deterministic sorting. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Extrema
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
noncomputable def writeOpenPrimary : Fin 2:=(σ).symm 0
local notation "primary" => writeOpenPrimary X i hs
local notation "rep" => cleanLabeledRepresentative r α low P₀ A i 0
local notation "Y" => writeOpen X i hs π

noncomputable def writeOpenCarrier : CleanEdge r low P₀⊕Fin 2≃CleanEdge r (Y).length (Y).raw:=
  OpenClean.cleanEdgeCarrierEquiv («n» := n) r X.length b (B).layout (B).side π P₀
local notation "C" => writeOpenCarrier X i hs π

private theorem writeOpen_primary_last :
    anchor primary=(cleanStrandLast r α low P₀ rep).val:=by
  have he:=cleanActiveOpenWriterAnchor_primary r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
  exact (congrArg (cleanActiveOpenWriterCleanEquiv r α X.length X.raw X.labels i) he).trans
    (cleanActiveOpenWriterLabels_last r α X.length X.raw X.labels i).symm

private theorem writeOpen_primary_side : (B).side primary=1:=
  cleanActiveOpenWriterBoundary_primary_side r α X.length X.raw X.labels i (openWriterCopyEq X i hs)

private theorem writeOpen_old_primary_class :
    Quotient.mk _ ((C) (.inl (anchor primary)))=
      cleanLabeledStrand r α (Y).length (Y).raw (Y).labels i 0:=by
  apply (Y).labels.val.injective
  have hh:=OpenCleanProtected.pendantRunLabelsEquivOfProtected_apply («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows A (Quotient.mk _ ((C) (.inl (anchor primary))))
  have hC:=OpenCleanProtected.pendantStrandEquivOfProtected_old («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows (anchor primary)
  have hl:=cleanActiveOpenWriterNormalizedAnchor_label r α X.length X.raw X.labels i
    (openWriterCopyEq X i hs) primary
  have hp : σ primary=0:=(σ).apply_symm_apply 0
  have hl0 : (A).val (Quotient.mk _ (anchor primary))=(i,0):=
    hl.trans (congrArg (fun t : Fin 2=>(i,t)) hp)
  exact hh.trans ((congrArg (A).val hC).trans
    (hl0.trans (((Y).labels.val.apply_symm_apply (i,0)).symm)))

theorem writeOpen_last : (Y).last i=(C) (.inr primary):=by
  have he:=cleanActiveLast_eq_last r α (Y).length (Y).raw (Y).labels i
    ((C) (.inl (anchor primary))) (writeOpen_old_primary_class X i hs π)
  exact he.trans (OpenCleanProtected.clean_pendant_actual_last («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows primary rep (writeOpen_primary_last X i hs) (writeOpen_primary_side X i hs))

theorem writeOpen_mate : (Y).mate i=(C) (.inr (primary).rev):=by
  change cleanMate r _ _ ((Y).last i)=_
  rw [writeOpen_last]
  exact OpenClean.cleanEdgeCarrier_mate_fresh («n» := n) r X.length b (B).layout (B).side π P₀ primary

private theorem twoPortPerm_involutive (e : Equiv.Perm (Fin 2)) : Function.Involutive e:=by
  intro j
  by_cases hj : e j=j
  · rw [hj,hj]
  · have hne : e (e j)≠e j:=fun h=>hj (e.injective h)
    apply Fin.ext
    have h1 : (e j).val≠j.val:=fun h=>hj (Fin.ext h)
    have h2 : (e (e j)).val≠(e j).val:=fun h=>hne (Fin.ext h)
    have hjb:=j.isLt
    have heb:=(e j).isLt
    have heeb:=(e (e j)).isLt
    omega

private theorem twoPortPerm_symm (e : Equiv.Perm (Fin 2)) : e.symm=e:=by
  apply Equiv.ext
  intro j
  apply e.injective
  rw [Equiv.apply_symm_apply,twoPortPerm_involutive e]

theorem writeOpen_letter : (cleanCellData r (Y).length (Y).raw ((Y).last i)).1=π:=by
  have h0 : (cleanCellData r (Y).length (Y).raw ((C) (.inr 0))).1=π:=
    congrArg Prod.fst (OpenClean.cleanEdgeCarrier_data_fresh_zero («n» := n)
      r X.length b (B).layout (B).side π P₀)
  have hlast:=congrArg (fun c : CleanEdge r (Y).length (Y).raw=>
    (cleanCellData r (Y).length (Y).raw c).1) (writeOpen_last X i hs π)
  apply hlast.trans
  by_cases hp : primary=0
  · exact (congrArg (fun j : Fin 2=>
      (cleanCellData r (Y).length (Y).raw ((C) (.inr j))).1) hp).trans h0
  · have hp1 : primary=1:=by
      apply Fin.ext
      have hn : (primary).val≠0:=fun h=>hp (Fin.ext h)
      have hb:=(primary).isLt
      change (primary).val=1
      omega
    have hm : cleanMate r (Y).length (Y).raw ((C) (.inr 0))=(C) (.inr 1):=
      OpenClean.cleanEdgeCarrier_mate_fresh («n» := n) r X.length b (B).layout (B).side π P₀ 0
    have hr:=(cleanCellData_reverse r (Y).length (Y).raw ((C) (.inr 0))).1
    have h1 : (cleanCellData r (Y).length (Y).raw ((C) (.inr 1))).1=π:=
      (congrArg (fun c : CleanEdge r (Y).length (Y).raw=>
        (cleanCellData r (Y).length (Y).raw c).1) hm.symm).trans
        (hr.trans ((congrArg (fun e : Equiv.Perm (Fin 2)=>e.symm) h0).trans (twoPortPerm_symm π)))
    exact (congrArg (fun j : Fin 2=>
      (cleanCellData r (Y).length (Y).raw ((C) (.inr j))).1) hp1).trans h1

theorem writeOpen_penultimate :
    cleanActivePenultimate r α (Y).length (Y).raw (Y).labels i
      (writeOpen_positive X i hs π)=(C) (.inl (anchor primary)):=by
  let z:=cleanLabeledRepresentative r α (Y).length (Y).raw (Y).labels i 0
  have hr : (cleanStrandSetoid r α (Y).length (Y).raw).r z ((C) (.inl (anchor primary))):=
    Quotient.exact ((cleanLabeledRepresentative_class r α _ _ _ i 0).trans
      (writeOpen_old_primary_class X i hs π).symm)
  have hz:=cleanActiveLength_gt_one r α _ _ _ i (writeOpen_positive X i hs π)
  have hcomp:=OpenCleanProtected.clean_pendant_primary_length_gt_one («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows primary
  change (cleanStrandPenultimate r α _ _ z hz).val=_
  exact (cleanStrandPenultimate_eq_of_related r α _ _ z _ hr hz hcomp).trans
    (OpenCleanProtected.clean_pendant_actual_penultimate («n» := n) r α X.length b B π S hP anchor ha hstop hrows
      primary rep (writeOpen_primary_last X i hs) (writeOpen_primary_side X i hs))
end Extrema
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hs : X.source i=X.target i)

theorem openReadLetter_eq : openReadLetter X i hs=(cleanCellData r X.length X.raw (X.last i)).1:=
  congrArg Prod.fst (cleanOpenNormalizedCell_data r X.length X.raw (X.last i) (openWriterCopyEq X i hs))

theorem openReadLetter_writeOpen (π : Equiv.Perm (Fin 2)) :
    openReadLetter (writeOpen X i hs π) i
      ((writeOpen_source X i hs π i).trans (hs.trans (writeOpen_target X i hs π i).symm))=π:=
  (openReadLetter_eq _ i _).trans (writeOpen_letter X i hs π)

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

