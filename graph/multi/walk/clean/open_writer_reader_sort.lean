import graph.multi.walk.clean.open
import graph.multi.walk.open.other_no_leading
import graph.multi.walk.clean.stopped_last
import graph.multi.walk.clean.edge_cast_algebra
import graph.multi.walk.open.clean_extrema
import graph.multi.walk.clean.active_pair
import graph.finite.open.layout_length_cast

/-!
# Open writer reader sort

This module collects the following parts, each in its own section:

- `open_reader_labels`: The actual reader pulls back ALL oriented labels, after the actual lower row domain and stopping conditions have already been proved.
- `open_reader_metadata`: All original source/target copies survive the intrinsic OPEN reader.
- `open_reader_rebuild_state`: Reassembling the actual erased lower state through its computed OPEN primitive recovers the whole original raw state and every label.
- `open_reader_writer_boundary`: The actual lower reader state computes the same writer endpoints, order and boundary, with only its genuine width equality transported. All original raw data and ALL oriented labels remain in the same
- `open_writer_extrema`: The same-copy writer recovers its actual ALL-labeled last, penultimate and independent two-port letter after deterministic sorting.
- `open_reader_letter`: Deterministic two-port sorting preserves the actual port letter. Both permutations of Fin 2 are self-inverse, including the mate branch.
- `open_writer_reader_length`: The actual reader recovers the writer's original copy and complete length function; the two added positions are computed from the new word.
- `open_writer_reader_sort`: Sorting the actual fresh Last/mate pair recovers exactly the writer's computed endpoint order, without an additional orientation.
-/

/-! ## `open_reader_labels` -/

section

/-! The actual reader pulls back ALL oriented labels, after the actual
lower row domain and stopping conditions have already been proved. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Labels
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i)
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
  OpenClean.cleanPendantRunLabelsEquiv («n» := n) r α X.length b B π S hP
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
  -- Bind the chain at the stated type first: closing the goal with it directly
  -- sends the kernel into a very slow unfolding.
  have h : (openReadUpperLabels X i hu hs).val (Quotient.mk _ ((C) (.inr j)))=(i,σ j):=
    hev.symm.trans (heq.trans ((congrArg (openReadNormalizedLabels X i hs).val hq).trans
      ((cleanRunLabelsLengthCast_apply r α (openReadUpperLength_eq X i hs).symm X.raw X.labels
        (Quotient.mk _ (a j))).trans (X.anchor_label i (σ j)))))
  exact h

theorem openReadLabels_forward : (L) (openReadLabels X i hu hs)=openReadUpperLabels X i hu hs:=
  (L).apply_symm_apply _

theorem openReadAnchor_label (j : Fin 2) :
    (openReadLabels X i hu hs).val (Quotient.mk _ (anchor j))=(i,σ j):=by
  have hev:=OpenClean.cleanPendantRunLabelsEquiv_apply («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows (openReadLabels X i hu hs) (Quotient.mk _ ((C) (.inr j)))
  have heq:=congrArg (fun D : CleanRunLabels r α up Z N=>D.val (Quotient.mk _ ((C) (.inr j))))
    (openReadLabels_forward X i hu hs)
  have hc:=congrArg (openReadLabels X i hu hs).val
    (OpenClean.cleanPendantStrandEquiv_fresh («n» := n) r α X.length b B π S hP
      anchor ha hstop hrows j)
  exact hc.symm.trans (hev.symm.trans (heq.trans (openReadUpperLabels_fresh X i hu hs j)))

noncomputable def readOpen : RawCleanUnitState r α N where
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
  have hp:=OpenClean.cleanPendantRunLabelsEquiv_permuted_units («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows (openReadLabels X i hu hs) i σ (openReadAnchor_label X i hu hs) j
  have heq:=congrArg (fun D : CleanRunLabels r α up Z N=>cleanRunUnits r α up Z D j)
    (openReadLabels_forward X i hu hs)
  exact hp.symm.trans (heq.trans (openReadUpperLabels_units X i hu hs j))
end Labels
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `open_reader_metadata` -/

section

/-! All original source/target copies survive the intrinsic OPEN reader. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Labels
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i)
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
  have hp:=OpenClean.cleanPendantRunLabelsEquiv_source («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows (openReadLabels X i hu hs) j
  have heq:=congrArg (fun D : CleanRunLabels r α up Z N=>cleanRunSource r α up Z D j)
    (openReadLabels_forward X i hu hs)
  exact hp.symm.trans (heq.trans (upperLabels_source X i hu hs j))

theorem readOpen_target (j : Fin N) : (Y).target j=X.target j:=by
  have hp:=OpenClean.cleanPendantRunLabelsEquiv_target («n» := n) r α X.length b B π S hP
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
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `open_reader_rebuild_state` -/

section

/-! Reassembling the actual erased lower state through its computed
OPEN primitive recovers the whole original raw state and every label. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Labels
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i)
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

noncomputable def openReadRebuiltState : RawCleanUnitState r α N where
  length:=up
  raw:=Z
  labels:=(L) (openReadLabels X i hu hs)
  rows:=(OpenClean.clean_noSingletonRows_iff («n» := n) r α X.length b B π S hP).mpr hrows

theorem openReadRebuiltState_eq : openReadRebuiltState X i hu hs=X:=by
  apply Eq.symm
  apply eq_of_length_raw_labels X (openReadRebuiltState X i hu hs)
    (openReadUpperLength_eq X i hs).symm (openRead_raw_rebuild X i hu hs).symm
  change cleanRunLabelsRawEqEquiv r α up (openRead_raw_rebuild X i hu hs).symm N
    (openReadNormalizedLabels X i hs)=(L) (openReadLabels X i hu hs)
  exact (cleanRunLabelsRawEq_symm r α up (openRead_raw_rebuild X i hu hs)
    (openReadNormalizedLabels X i hs)).trans (openReadLabels_forward X i hu hs).symm

end Labels
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `open_reader_writer_boundary` -/

section

/-! The actual lower reader state computes the same writer endpoints,
order and boundary, with only its genuine width equality transported.
All original raw data and ALL oriented labels remain in the same state. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteOpenDoubleGap
variable {n m : ℕ}

def endpointLengthCast (h : n=m) (E : Fin 2↪(Fin n×Fin 2)) :
    Fin 2↪(Fin m×Fin 2):=by
  cases h
  exact E

def boundaryLengthCast (h : n=m) (B : Boundary n) : Boundary m:=by
  cases h
  exact B

@[simp] theorem endpointLengthCast_index (h : n=m) (E : Fin 2↪(Fin n×Fin 2)) (j : Fin 2) :
    (endpointLengthCast h E j).1.val=(E j).1.val:=by
  cases h
  rfl

@[simp] theorem endpointLengthCast_side (h : n=m) (E : Fin 2↪(Fin n×Fin 2)) (j : Fin 2) :
    (endpointLengthCast h E j).2=(E j).2:=by
  cases h
  rfl

theorem endpointSortOrder_lengthCast (h : n=m) (E : Fin 2↪(Fin n×Fin 2)) :
    endpointSortOrder (endpointLengthCast h E)=endpointSortOrder E:=by
  cases h
  rfl

theorem sortedBoundary_lengthCast (h : n=m) (E : Fin 2↪(Fin n×Fin 2)) :
    boundaryLengthCast h (sortedBoundary E)=sortedBoundary (endpointLengthCast h E):=by
  cases h
  rfl
end EllipsoidFitting.Graph.FiniteOpenDoubleGap

namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength_same)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section WriterBoundary
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i)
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
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `open_writer_extrema` -/

section

/-! The same-copy writer recovers its actual ALL-labeled last,
penultimate and independent two-port letter after deterministic sorting. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Extrema
variable (X : RawCleanUnitState r α N) (i : Fin N) (hs : X.source i=X.target i)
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

include π in
private theorem writeOpen_primary_last :
    anchor primary=(cleanStrandLast r α low P₀ rep).val:=by
  have he:=cleanActiveOpenWriterAnchor_primary r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
  exact (congrArg (cleanActiveOpenWriterCleanEquiv r α X.length X.raw X.labels i) he).trans
    (cleanActiveOpenWriterLabels_last r α X.length X.raw X.labels i).symm

include π in
private theorem writeOpen_primary_side : (B).side primary=1:=
  cleanActiveOpenWriterBoundary_primary_side r α X.length X.raw X.labels i (openWriterCopyEq X i hs)

private theorem writeOpen_old_primary_class :
    Quotient.mk _ ((C) (.inl (anchor primary)))=
      cleanLabeledStrand r α (Y).length (Y).raw (Y).labels i 0:=by
  apply (Y).labels.val.injective
  have hh:=OpenClean.cleanPendantRunLabelsEquiv_apply («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows A (Quotient.mk _ ((C) (.inl (anchor primary))))
  have hC:=OpenClean.cleanPendantStrandEquiv_old («n» := n) r α X.length b B π S hP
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
  exact he.trans (OpenClean.clean_pendant_actual_last («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows primary rep (writeOpen_primary_last X i hs π) (writeOpen_primary_side X i hs π))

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
  have hcomp:=OpenClean.clean_pendant_primary_length_gt_one («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows primary rep (writeOpen_primary_last X i hs π) (writeOpen_primary_side X i hs π)
  change (cleanStrandPenultimate r α _ _ z hz).val=_
  exact (cleanStrandPenultimate_eq_of_related r α _ _ z _ hr hz hcomp).trans
    (OpenClean.clean_pendant_actual_penultimate («n» := n) r α X.length b B π S hP anchor ha hstop hrows
      primary rep (writeOpen_primary_last X i hs π) (writeOpen_primary_side X i hs π))
end Extrema
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `open_reader_letter` -/

section

/-! Deterministic two-port sorting preserves the actual port letter.
Both permutations of Fin 2 are self-inverse, including the mate branch. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
theorem twoPortPerm_involutive (e : Equiv.Perm (Fin 2)) : Function.Involutive e:=by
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

theorem twoPortPerm_symm (e : Equiv.Perm (Fin 2)) : e.symm=e:=by
  apply Equiv.ext
  intro j
  apply e.injective
  rw [Equiv.apply_symm_apply,twoPortPerm_involutive e]


omit [Fintype I] in
theorem cleanOpenNormalizedCell_data (r : F→ℕ) (l : I→ℕ)
    (P : RawPairing r l) (a : CleanEdge r l P)
    (hc : (cleanMate r l P a).val.1=a.val.1) :
    cleanCellData r (cleanOpenUpperLength r l P a) (cleanOpenNormalizedRaw r l P a hc)
      (cleanOpenNormalizedCell r l P a hc)=cleanCellData r l P a:=by
  have hd:=cleanEdgeLengthCast_data r (cleanOpenUpperLength_eq r l P a hc).symm P
    (if cleanOpenPivotA r l P a hc< cleanOpenPivotB r l P a hc then a else cleanMate r l P a)
  apply hd.trans
  by_cases h : cleanOpenPivotA r l P a hc< cleanOpenPivotB r l P a hc
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact Prod.ext ((cleanCellData_reverse r l P a).1.trans (twoPortPerm_symm _))
      ((cleanCellData_reverse r l P a).2.trans (twoPortPerm_symm _))

namespace RawCleanUnitState
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N) (i : Fin N) (hs : X.source i=X.target i)

theorem openReadLetter_eq : openReadLetter X i hs=(cleanCellData r X.length X.raw (X.last i)).1:=
  congrArg Prod.fst (cleanOpenNormalizedCell_data r X.length X.raw (X.last i) (openWriterCopyEq X i hs))

theorem openReadLetter_writeOpen (π : Equiv.Perm (Fin 2)) :
    openReadLetter (writeOpen X i hs π) i
      ((writeOpen_source X i hs π i).trans (hs.trans (writeOpen_target X i hs π i).symm))=π:=
  (openReadLetter_eq _ i _).trans (writeOpen_letter X i hs π)

end RawCleanUnitState
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `open_writer_reader_length` -/

section

/-! The actual reader recovers the writer's original copy and complete
length function; the two added positions are computed from the new word. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N) (i : Fin N)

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

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `open_writer_reader_sort` -/

section

/-! Sorting the actual fresh Last/mate pair recovers exactly the
writer's computed endpoint order, without an additional orientation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section SortRecovery
variable (X : RawCleanUnitState r α N) (i : Fin N) (hs : X.source i=X.target i)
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
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
