import graph.multi.walk.clean.distinct
import graph.multi.walk.clean.open_outward_rebuild
import graph.multi.walk.two.walk_clean_pendant_mate
import graph.multi.walk.two.walk_clean
import graph.multi.walk.two.walk
import graph.multi.walk.clean.stopped_last
import graph.multi.walk.clean.edge_cast_algebra
import graph.multi.walk.clean.hit_index
import graph.multi.walk.clean.active_pair

/-!
# Distinct raw reassembly

This module collects the following parts, each in its own section:

- `distinct_reader_stop`: Lower stopping and physical-row closure are derived from the actual upper state before constructing any component or label map.
- `distinct_reader_labels`: The reverse reader pulls back EVERY oriented component label along the proved actual class map. Actual stopping makes its lower selected cell the computed last; no lower labeled state is supplied.
- `distinct_reader_metadata`: All original strand labels retain their actual two copy endpoints through the computed lower reader, on the same external Fin N.
- `distinct_reader_old_labels`: The actual reader's retained old-cell map preserves every original oriented label. It is computed from the genuine complete raw rebuild.
- `distinct_reader_rebuild_state`: The actual reader primitive reconstructs the original full labeled state. Every original label is retained, and the row-domain witness is proof irrelevant.
- `distinct_writer`: The actual distinct-copy unit writer. Its only independent datum is one two-port permutation. The actual chart, full labels, row domain, last and penultimate all come from the input word.
- `distinct_writer_formula`: Actual original coordinates evaluate the intrinsic writer. All coordinates below are witnessed by the genuine computed last/mate; no chart is retained in the state or independent code.
- `distinct_raw_reassembly`: The actual lower reader and the independent recovered port letter reassemble the complete original raw word. Selected lengths are genuine computed equalities; no lower word or inverse is a premise.
-/

/-! ## `distinct_reader_stop` -/

section

/-! Lower stopping and physical-row closure are derived from the
actual upper state before constructing any component or label map. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
local notation "A" => X.last i
local notation "b" => cleanCutSource r X.length X.raw A
local notation "c" => cleanCutTarget r X.length X.raw A
local notation "n" => cleanCutSourceLength r X.length X.raw A
local notation "k" => cleanCutTargetLength r X.length X.raw A
local notation "low" => cleanCutLowerLength r X.length X.raw A
local notation "up" => cleanCutUpperLength r X.length X.raw A
local notation "hbc" => distinctReadCopies_ne X i hne
local notation "e" => distinctReadSourceEdge X i hu hne
local notation "f" => distinctReadTargetEdge X i hu hne
local notation "side" => distinctReadSide X i
local notation "π" => distinctReadLetter X i
local notation "P" => distinctReadStationaryRaw X i hu hne
local notation "P₀" => distinctReadBaseRaw X i hu hne
local notation "Q" => distinctReadRebuiltRaw X i hu hne
local notation "U" => cleanCutNormalizedRaw r X.length X.raw A
local notation "T" => TwoWalk.cleanEdgeCarrierEquiv r X.length b c hbc
  (StationaryTwoWalkSource.endpointIndex e (side 0))
  (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P₀

theorem distinctReadAnchor_direction :
    (cleanCellData r low P₀ (distinctReadAnchor X i hu hne 0)).2=
      (cleanCellData r X.length X.raw A).2:=by
  have hd:=cleanEdgeRawEqEquiv_data r low (distinctReadBaseRaw_eq X i hu hne).symm
    (cleanActiveDistinctLowerAnchor r α X.length X.raw X.labels i hu hbc)
  exact (congrArg Prod.snd hd).trans
    (cleanActiveDistinctLowerAnchor_direction r α X.length X.raw X.labels i hu hbc)

theorem distinctReadAnchor_stopped :
    ∀j (d : CleanEdge r low P₀),
      ¬(CleanGoodEnd r α low P₀ (distinctReadAnchor X i hu hne j,side j) ∧
        gramChronologicalNeighbor low (distinctReadAnchor X i hu hne j).val (side j)=some d.val):=by
  apply TwoWalk.clean_lower_stopped_of_fresh_stopped r α X.length b c hbc e f side π P
    (distinctRead_crossMates X i hu hne) (distinctReadAnchor X i hu hne)
    (distinctReadAnchor_val X i hu hne)
  intro j d hh
  have hs0 : ∀z : CleanEdge r X.length X.raw,
      ¬(CleanGoodEnd r α X.length X.raw (X.anchor i j,side j) ∧
        gramChronologicalNeighbor X.length (X.anchor i j).val (side j)=some z.val):=by
    intro z hz
    exact X.anchor_no_enabled i j z hz.1 hz.2
  have hs:=cleanEnd_stopped_lengthCast r α
    (cleanCutUpperLength_eq r X.length X.raw A).symm X.raw (X.anchor i j) (side j) hs0
  have hG0 : CleanGoodEnd r α up Q (T (.inr j),gramCorePathSidePerm (side j) 0):=hh.1
  have hG1 : CleanGoodEnd r α up Q (T (.inr j),side j):=
    Eq.mp (congrArg (fun t : Fin 2=>CleanGoodEnd r α up Q (T (.inr j),t))
      (gramCorePathSidePerm_zero (side j))) hG0
  have hG : CleanGoodEnd r α up U (distinctReadCarrier X i hu hne (.inr j),side j):=
    (cleanGoodEnd_rawEq_iff r α up (distinctReadRebuiltRaw_eq X i hu hne) (T (.inr j)) (side j)).mpr hG1
  have hv:=cleanEdgeRawEqEquiv_val r up (distinctReadRebuiltRaw_eq X i hu hne) (T (.inr j))
  have hd:=cleanEdgeRawEqEquiv_val r up (distinctReadRebuiltRaw_eq X i hu hne) d
  have hn : gramChronologicalNeighbor up (distinctReadCarrier X i hu hne (.inr j)).val (side j)=
      some (cleanEdgeRawEqEquiv r up (distinctReadRebuiltRaw_eq X i hu hne) d).val:=
    (congrArg (fun z : Edge up=>gramChronologicalNeighbor up z (side j)) hv).trans
      (hh.2.trans (congrArg some hd.symm))
  have hf:=distinctReadCarrier_fresh_anchor X i hu hne j
  apply hs (cleanEdgeRawEqEquiv r up (distinctReadRebuiltRaw_eq X i hu hne) d)
  refine ⟨?_,?_⟩
  · exact hf ▸ hG
  · exact (congrArg (fun z : CleanEdge r up U=>gramChronologicalNeighbor up z.val (side j)) hf).symm.trans hn

theorem distinctRead_rows : NoSingletonRows r α low P₀:=by
  have hU : NoSingletonRows r α up U:=
    (noSingletonRows_lengthCast_iff r α (cleanCutUpperLength_eq r X.length X.raw A).symm X.raw).mpr X.rows
  have hQ : NoSingletonRows r α up Q:=
    (noSingletonRows_rawEq_iff r α up (distinctReadRebuiltRaw_eq X i hu hne)).mp hU
  exact (TwoWalk.clean_noSingletonRows_iff r α X.length b c hbc e f side π P
    (distinctRead_crossMates X i hu hne)).mp hQ
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `distinct_reader_labels` -/

section

/-! The reverse reader pulls back EVERY oriented component label along
the proved actual class map. Actual stopping makes its lower selected
cell the computed last; no lower labeled state is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
local notation "A" => X.last i
local notation "b" => cleanCutSource r X.length X.raw A
local notation "c" => cleanCutTarget r X.length X.raw A
local notation "n" => cleanCutSourceLength r X.length X.raw A
local notation "k" => cleanCutTargetLength r X.length X.raw A
local notation "low" => cleanCutLowerLength r X.length X.raw A
local notation "up" => cleanCutUpperLength r X.length X.raw A
local notation "hbc" => distinctReadCopies_ne X i hne
local notation "e" => distinctReadSourceEdge X i hu hne
local notation "f" => distinctReadTargetEdge X i hu hne
local notation "side" => distinctReadSide X i
local notation "π" => distinctReadLetter X i
local notation "P" => distinctReadStationaryRaw X i hu hne
local notation "P₀" => distinctReadBaseRaw X i hu hne
local notation "Q" => distinctReadRebuiltRaw X i hu hne
local notation "U" => cleanCutNormalizedRaw r X.length X.raw A
local notation "anchor" => distinctReadAnchor X i hu hne
local notation "ha" => distinctReadAnchor_val X i hu hne
local notation "hs" => distinctReadAnchor_stopped X i hu hne
local notation "hP" => distinctRead_crossMates X i hu hne
local notation "T" => TwoWalk.cleanEdgeCarrierEquiv r X.length b c hbc
  (StationaryTwoWalkSource.endpointIndex e (side 0))
  (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P₀
local notation "C" => TwoWalk.cleanPendantStrandEquiv r α X.length b c hbc e f side π P hP anchor ha hs
local notation "L" => TwoWalk.cleanPendantRunLabelsEquiv r α X.length b c hbc e f side π P hP anchor ha hs N

noncomputable def distinctReadNormalizedLabels : CleanRunLabels r α up U N:=
  cleanRunLabelsLengthCastEquiv r α (cleanCutUpperLength_eq r X.length X.raw A).symm X.raw N X.labels
noncomputable def distinctReadUpperLabels : CleanRunLabels r α up Q N:=
  (cleanRunLabelsRawEqEquiv r α up (distinctReadRebuiltRaw_eq X i hu hne) N).symm
    (distinctReadNormalizedLabels X i)
noncomputable def distinctReadLabels : CleanRunLabels r α low P₀ N:=
  (L).symm (distinctReadUpperLabels X i hu hne)

private theorem distinctReadUpperLabels_fresh (j : Fin 2) :
    (distinctReadUpperLabels X i hu hne).val (Quotient.mk _ (T (.inr j)))=(i,j):=by
  let E:=cleanRunLabelsRawEqEquiv r α up (distinctReadRebuiltRaw_eq X i hu hne) N
  let Z:=distinctReadUpperLabels X i hu hne
  have hE : E Z=distinctReadNormalizedLabels X i:=E.apply_symm_apply _
  have hev:=cleanRunLabelsRawEqEquiv_apply r α up (distinctReadRebuiltRaw_eq X i hu hne)
    Z (Quotient.mk _ (T (.inr j)))
  have heq:=congrArg (fun B : CleanRunLabels r α up U N=>B.val
    (cleanStrandClassRawEqEquiv r α up (distinctReadRebuiltRaw_eq X i hu hne)
      (Quotient.mk _ (T (.inr j))))) hE
  have hq : cleanStrandClassRawEqEquiv r α up (distinctReadRebuiltRaw_eq X i hu hne)
      (Quotient.mk _ (T (.inr j)))=
      cleanStrandClassLengthCastEquiv r α (cleanCutUpperLength_eq r X.length X.raw A).symm X.raw
        (Quotient.mk _ (X.anchor i j)):=
    (cleanStrandClassRawEqEquiv_mk r α up (distinctReadRebuiltRaw_eq X i hu hne) (T (.inr j))).trans
      ((congrArg (Quotient.mk (cleanStrandSetoid r α up U))
        (distinctReadCarrier_fresh_anchor X i hu hne j)).trans
          (cleanStrandClassLengthCast_mk r α (cleanCutUpperLength_eq r X.length X.raw A).symm
            X.raw (X.anchor i j)).symm)
  exact hev.symm.trans (heq.trans ((congrArg (distinctReadNormalizedLabels X i).val hq).trans
    ((cleanRunLabelsLengthCast_apply r α (cleanCutUpperLength_eq r X.length X.raw A).symm
      X.raw X.labels (Quotient.mk _ (X.anchor i j))).trans (X.anchor_label i j))))

@[simp] theorem distinctReadLabels_forward : L (distinctReadLabels X i hu hne)=
    distinctReadUpperLabels X i hu hne:=(L).apply_symm_apply _

theorem distinctReadAnchor_label (j : Fin 2) :
    (distinctReadLabels X i hu hne).val (Quotient.mk _ (anchor j))=(i,j):=by
  have hev:=TwoWalk.cleanPendantRunLabelsEquiv_apply r α X.length b c hbc e f side π P hP
    anchor ha hs (distinctReadLabels X i hu hne) (Quotient.mk _ (T (.inr j)))
  have heq:=congrArg (fun B : CleanRunLabels r α up Q N=>B.val (Quotient.mk _ (T (.inr j))))
    (distinctReadLabels_forward X i hu hne)
  have hc:=congrArg (distinctReadLabels X i hu hne).val
    (TwoWalk.cleanPendantStrandEquiv_fresh r α X.length b c hbc e f side π P hP anchor ha hs j)
  exact hc.symm.trans (hev.symm.trans (heq.trans (distinctReadUpperLabels_fresh X i hu hne j)))

noncomputable def distinctRead : RawCleanUnitState r α N where
  length:=low
  raw:=P₀
  labels:=distinctReadLabels X i hu hne
  rows:=distinctRead_rows X i hu hne

@[simp] theorem distinctRead_last : (distinctRead X i hu hne).last i=anchor 0:=by
  have hc : Quotient.mk _ (anchor 0)=cleanLabeledStrand r α low P₀
      (distinctReadLabels X i hu hne) i 0:=
    (distinctReadLabels X i hu hne).val.injective ((distinctReadAnchor_label X i hu hne 0).trans
      ((distinctReadLabels X i hu hne).val.apply_symm_apply (i,0)).symm)
  exact (cleanActiveLast_eq_last r α low P₀ (distinctReadLabels X i hu hne) i (anchor 0) hc).trans
    (cleanStrandLast_eq_of_stopped r α low P₀ (anchor 0) (distinctReadAnchor_stopped X i hu hne 0))

@[simp] theorem distinctRead_mate : (distinctRead X i hu hne).mate i=anchor 1:=by
  change cleanMate r low P₀ ((distinctRead X i hu hne).last i)=_
  rw [distinctRead_last]
  rfl

@[simp] theorem distinctRead_source : (distinctRead X i hu hne).source i=X.source i:=by
  have h0:=congrArg (fun d : CleanEdge r low P₀=>d.val.1) (distinctRead_last X i hu hne)
  have h1 : (anchor 0).val.1=b:=
    congrArg (fun d : Edge low=>d.1) (distinctReadAnchor_val X i hu hne 0)
  exact (last_source (distinctRead X i hu hne) i).symm.trans
    (h0.trans (h1.trans (X.last_source i)))

@[simp] theorem distinctRead_target : (distinctRead X i hu hne).target i=X.target i:=by
  have h0:=congrArg (fun d : CleanEdge r low P₀=>d.val.1) (distinctRead_mate X i hu hne)
  have h1 : (anchor 1).val.1=c:=
    congrArg (fun d : Edge low=>d.1) (distinctReadAnchor_val X i hu hne 1)
  exact (mate_target (distinctRead X i hu hne) i).symm.trans
    (h0.trans (h1.trans (X.mate_target i)))

theorem distinctRead_distinct : (distinctRead X i hu hne).DistinctAt i:=by
  change (distinctRead X i hu hne).source i≠(distinctRead X i hu hne).target i
  rw [distinctRead_source,distinctRead_target]
  exact hne

theorem distinctRead_last_direction :
    (cleanCellData r low P₀ ((distinctRead X i hu hne).last i)).2=
      (cleanCellData r X.length X.raw A).2:=
  (congrArg (fun d : CleanEdge r low P₀=>(cleanCellData r low P₀ d).2)
    (distinctRead_last X i hu hne)).trans (distinctReadAnchor_direction X i hu hne)

private theorem distinctReadUpperLabels_units (j : Fin N) :
    cleanRunUnits r α up Q (distinctReadUpperLabels X i hu hne) j=X.units j:=by
  let E:=cleanRunLabelsRawEqEquiv r α up (distinctReadRebuiltRaw_eq X i hu hne) N
  have he : E (distinctReadUpperLabels X i hu hne)=distinctReadNormalizedLabels X i:=E.apply_symm_apply _
  have hr:=cleanRunUnits_rawEq r α up (distinctReadRebuiltRaw_eq X i hu hne)
    (distinctReadUpperLabels X i hu hne) j
  have heq:=congrArg (fun B : CleanRunLabels r α up U N=>cleanRunUnits r α up U B j) he
  exact hr.symm.trans (heq.trans
    (cleanRunUnits_lengthCast r α (cleanCutUpperLength_eq r X.length X.raw A).symm X.raw X.labels j))

theorem distinctRead_units_add (j : Fin N) :
    (distinctRead X i hu hne).units j+(if i=j then 1 else 0)=X.units j:=by
  have hp:=TwoWalk.cleanPendantRunLabelsEquiv_units r α X.length b c hbc e f side π P hP
    anchor ha hs (distinctReadLabels X i hu hne) i (distinctReadAnchor_label X i hu hne) j
  have heq:=congrArg (fun B : CleanRunLabels r α up Q N=>cleanRunUnits r α up Q B j)
    (distinctReadLabels_forward X i hu hne)
  exact hp.symm.trans (heq.trans (distinctReadUpperLabels_units X i hu hne j))
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `distinct_reader_metadata` -/

section

/-! All original strand labels retain their actual two copy endpoints
through the computed lower reader, on the same external Fin N. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
local notation "A" => X.last i
local notation "b" => cleanCutSource r X.length X.raw A
local notation "c" => cleanCutTarget r X.length X.raw A
local notation "low" => cleanCutLowerLength r X.length X.raw A
local notation "up" => cleanCutUpperLength r X.length X.raw A
local notation "hbc" => distinctReadCopies_ne X i hne
local notation "e" => distinctReadSourceEdge X i hu hne
local notation "f" => distinctReadTargetEdge X i hu hne
local notation "side" => distinctReadSide X i
local notation "π" => distinctReadLetter X i
local notation "P" => distinctReadStationaryRaw X i hu hne
local notation "P₀" => distinctReadBaseRaw X i hu hne
local notation "Q" => distinctReadRebuiltRaw X i hu hne
local notation "U" => cleanCutNormalizedRaw r X.length X.raw A
local notation "anchor" => distinctReadAnchor X i hu hne
local notation "ha" => distinctReadAnchor_val X i hu hne
local notation "hs" => distinctReadAnchor_stopped X i hu hne
local notation "hP" => distinctRead_crossMates X i hu hne

theorem distinctRead_source_all (j : Fin N) :
    (distinctRead X i hu hne).source j=X.source j:=by
  have he : cleanRunLabelsRawEqEquiv r α up (distinctReadRebuiltRaw_eq X i hu hne) N
      (distinctReadUpperLabels X i hu hne)=distinctReadNormalizedLabels X i:=
    Equiv.apply_symm_apply _ _
  have hr:=cleanRunSource_rawEq r α up (distinctReadRebuiltRaw_eq X i hu hne)
    (distinctReadUpperLabels X i hu hne) j
  have heq:=congrArg (fun B : CleanRunLabels r α up U N=>cleanRunSource r α up U B j) he
  have hl:=cleanRunSource_lengthCast r α (cleanCutUpperLength_eq r X.length X.raw A).symm
    X.raw X.labels j
  have hp:=TwoWalk.cleanPendantRunLabelsEquiv_source r α X.length b c hbc e f side π P hP anchor ha hs
    (distinctReadLabels X i hu hne) j
  have hm:=congrArg (fun B : CleanRunLabels r α up Q N=>cleanRunSource r α up Q B j)
    (distinctReadLabels_forward X i hu hne)
  exact hp.symm.trans (hm.trans (hr.symm.trans (heq.trans hl)))

theorem distinctRead_target_all (j : Fin N) :
    (distinctRead X i hu hne).target j=X.target j:=by
  have he : cleanRunLabelsRawEqEquiv r α up (distinctReadRebuiltRaw_eq X i hu hne) N
      (distinctReadUpperLabels X i hu hne)=distinctReadNormalizedLabels X i:=
    Equiv.apply_symm_apply _ _
  have hr:=cleanRunTarget_rawEq r α up (distinctReadRebuiltRaw_eq X i hu hne)
    (distinctReadUpperLabels X i hu hne) j
  have heq:=congrArg (fun B : CleanRunLabels r α up U N=>cleanRunTarget r α up U B j) he
  have hl:=cleanRunTarget_lengthCast r α (cleanCutUpperLength_eq r X.length X.raw A).symm
    X.raw X.labels j
  have hp:=TwoWalk.cleanPendantRunLabelsEquiv_target r α X.length b c hbc e f side π P hP anchor ha hs
    (distinctReadLabels X i hu hne) j
  have hm:=congrArg (fun B : CleanRunLabels r α up Q N=>cleanRunTarget r α up Q B j)
    (distinctReadLabels_forward X i hu hne)
  exact hp.symm.trans (hm.trans (hr.symm.trans (heq.trans hl)))

theorem distinctRead_distinctAt_iff (j : Fin N) :
    (distinctRead X i hu hne).DistinctAt j↔X.DistinctAt j:=by
  change (distinctRead X i hu hne).source j≠(distinctRead X i hu hne).target j↔X.source j≠X.target j
  rw [distinctRead_source_all,distinctRead_target_all]
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `distinct_reader_old_labels` -/

section

/-! The actual reader's retained old-cell map preserves every original
oriented label. It is computed from the genuine complete raw rebuild. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

theorem length_cast_any_clean_apply (ρ : F→ℕ) (β : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing ρ l) {M : ℕ}
    (E : CleanRunLabels ρ β l P M) (a : CleanEdge ρ k (rawLengthCast ρ h P)) :
    (cleanRunLabelsLengthCastEquiv ρ β h P M E).val (Quotient.mk _ a)=
      E.val (Quotient.mk _ ((cleanEdgeLengthCast ρ h P).symm a)):=by
  cases h
  rfl

section ReaderOld
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
local notation "A" => X.last i
local notation "b" => cleanCutSource r X.length X.raw A
local notation "c" => cleanCutTarget r X.length X.raw A
local notation "low" => cleanCutLowerLength r X.length X.raw A
local notation "up" => cleanCutUpperLength r X.length X.raw A
local notation "hO" => cleanCutUpperLength_eq r X.length X.raw A
local notation "hbc" => distinctReadCopies_ne X i hne
local notation "e" => distinctReadSourceEdge X i hu hne
local notation "f" => distinctReadTargetEdge X i hu hne
local notation "side" => distinctReadSide X i
local notation "π" => distinctReadLetter X i
local notation "P" => distinctReadStationaryRaw X i hu hne
local notation "P₀" => distinctReadBaseRaw X i hu hne
local notation "Q" => distinctReadRebuiltRaw X i hu hne
local notation "anchor" => distinctReadAnchor X i hu hne
local notation "ha" => distinctReadAnchor_val X i hu hne
local notation "hs" => distinctReadAnchor_stopped X i hu hne
local notation "hP" => distinctRead_crossMates X i hu hne
local notation "C" => TwoWalk.cleanEdgeCarrierEquiv r X.length b c hbc
  (StationaryTwoWalkSource.endpointIndex e (side 0))
  (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P₀
local notation "T" => cleanEdgeLengthCast r (Eq.symm (cleanCutUpperLength_eq r X.length X.raw (X.last i))) X.raw

noncomputable def distinctReadOldEdge (a : CleanEdge r low P₀) : CleanEdge r X.length X.raw:=
  (T).symm (cleanEdgeRawEqEquiv r up (distinctReadRebuiltRaw_eq X i hu hne) ((C) (.inl a)))

theorem distinctReadOldEdge_normalized_val (a : CleanEdge r low P₀) :
    edgeLengthCast (hO).symm (distinctReadOldEdge X i hu hne a).val=
      CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge X.length b c hbc
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) a.val:=by
  have he : (T) (distinctReadOldEdge X i hu hne a)=
      cleanEdgeRawEqEquiv r up (distinctReadRebuiltRaw_eq X i hu hne) ((C) (.inl a)):=
    (T).apply_symm_apply _
  exact (congrArg Subtype.val he).trans
    (cleanEdgeRawEqEquiv_val r up (distinctReadRebuiltRaw_eq X i hu hne) ((C) (.inl a)))

/-- Every retained lower cell has the same original complete label. -/
theorem distinctReadOldEdge_label (a : CleanEdge r low P₀) :
    X.labels.val (Quotient.mk _ (distinctReadOldEdge X i hu hne a))=
      (distinctReadLabels X i hu hne).val (Quotient.mk _ a):=by
  have he:=cleanRunLabelsRawEq_symm_clean_apply r α up (distinctReadRebuiltRaw_eq X i hu hne)
    (distinctReadNormalizedLabels X i) ((C) (.inl a))
  have hl:=length_cast_any_clean_apply r α (hO).symm X.raw X.labels
    (cleanEdgeRawEqEquiv r up (distinctReadRebuiltRaw_eq X i hu hne) ((C) (.inl a)))
  have hp:=TwoWalk.cleanPendantRunLabelsEquiv_apply r α X.length b c hbc e f side π P hP anchor ha hs
    (distinctReadLabels X i hu hne) (Quotient.mk _ ((C) (.inl a)))
  have hc:=TwoWalk.cleanPendantStrandEquiv_old r α X.length b c hbc e f side π P hP anchor ha hs a
  have hf:=congrArg (fun D : CleanRunLabels r α up Q N=>D.val (Quotient.mk _ ((C) (.inl a))))
    (distinctReadLabels_forward X i hu hne)
  exact (he.trans hl).symm.trans (hf.symm.trans (hp.trans (congrArg (distinctReadLabels X i hu hne).val hc)))
end ReaderOld
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `distinct_reader_rebuild_state` -/

section

/-! The actual reader primitive reconstructs the original full labeled
state. Every original label is retained, and the row-domain witness is
proof irrelevant. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Rebuilt
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
local notation "A" => X.last i
local notation "b" => cleanCutSource r X.length X.raw A
local notation "c" => cleanCutTarget r X.length X.raw A
local notation "e" => distinctReadSourceEdge X i hu hne
local notation "f" => distinctReadTargetEdge X i hu hne
local notation "side" => distinctReadSide X i
local notation "π" => distinctReadLetter X i
local notation "up" => cleanCutUpperLength r X.length X.raw A
local notation "P" => distinctReadStationaryRaw X i hu hne
local notation "Q" => distinctReadRebuiltRaw X i hu hne
local notation "anchor" => distinctReadAnchor X i hu hne
local notation "ha" => distinctReadAnchor_val X i hu hne
local notation "hs" => distinctReadAnchor_stopped X i hu hne
local notation "hP" => distinctRead_crossMates X i hu hne
local notation "hbc" => distinctReadCopies_ne X i hne
local notation "L" => TwoWalk.cleanPendantRunLabelsEquiv r α X.length b c hbc e f side π P hP anchor ha hs N

noncomputable def distinctReadRebuiltState : RawCleanUnitState r α N where
  length:=up
  raw:=Q
  labels:=(L) (distinctReadLabels X i hu hne)
  rows:=(TwoWalk.clean_noSingletonRows_iff r α X.length b c hbc e f side π P hP).mpr
    (distinctRead_rows X i hu hne)

/-- The genuine complete original state, not only its raw mates, is recovered. -/
theorem distinctReadRebuiltState_eq : distinctReadRebuiltState X i hu hne=X:=by
  apply Eq.symm
  apply eq_of_length_raw_labels X (distinctReadRebuiltState X i hu hne)
    (cleanCutUpperLength_eq r X.length X.raw A).symm (distinctReadRebuiltRaw_eq X i hu hne).symm
  change cleanRunLabelsRawEqEquiv r α up (distinctReadRebuiltRaw_eq X i hu hne).symm N
    (distinctReadNormalizedLabels X i)=(L) (distinctReadLabels X i hu hne)
  exact (cleanRunLabelsRawEq_symm r α up (distinctReadRebuiltRaw_eq X i hu hne)
    (distinctReadNormalizedLabels X i)).trans (distinctReadLabels_forward X i hu hne).symm
end Rebuilt
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `distinct_writer` -/

section

/-! The actual distinct-copy unit writer. Its only independent datum is
one two-port permutation. The actual chart, full labels, row domain,
last and penultimate all come from the input word. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Writer
variable (X : RawCleanUnitState r α N) (i : Fin N) (hne : X.DistinctAt i)
  (π : Equiv.Perm (Fin 2))
local notation "b" => distinctSource X i
local notation "c" => distinctTarget X i
local notation "hbc" => distinctCopies_ne X i hne
local notation "e" => distinctSourceEdge X i
local notation "f" => distinctTargetEdge X i
local notation "side" => distinctBaseSide X i hne
local notation "P" => distinctStationaryRaw X i hne
local notation "P₀" => distinctBaseRaw X i hne
local notation "low" => distinctBaseLength X i
local notation "anchor" => distinctBaseAnchor X i hne
local notation "ha" => distinctBaseAnchor_val X i hne
local notation "hs" => distinctBaseAnchor_stopped X i hne
local notation "hP" => distinctBase_crossMates X i hne
local notation "A" => distinctBaseLabels X i hne
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)

noncomputable def distinctWriteLength : I→ℕ:=setLengths X.length b c (X.length b+1) (X.length c+1)
noncomputable def distinctWriteRaw : RawPairing r (distinctWriteLength X i):=
  TwoWalk.rawInsert r X.length b c hbc p q side π P₀
noncomputable def distinctWriteLabels :
    CleanRunLabels r α (distinctWriteLength X i) (distinctWriteRaw X i hne π) N:=
  TwoWalk.cleanPendantRunLabelsEquiv r α X.length b c hbc e f side π P hP anchor ha hs N A

noncomputable def distinctWrite : RawCleanUnitState r α N where
  length:=distinctWriteLength X i
  raw:=distinctWriteRaw X i hne π
  labels:=distinctWriteLabels X i hne π
  rows:=(TwoWalk.clean_noSingletonRows_iff r α X.length b c hbc e f side π P hP).mpr
    (distinctBase_rows X i hne)

noncomputable def distinctWriteCarrier :
    CleanEdge r low P₀⊕Fin 2≃CleanEdge r (distinctWriteLength X i) (distinctWriteRaw X i hne π):=
  TwoWalk.cleanEdgeCarrierEquiv r X.length b c hbc p q side π P₀

@[simp] theorem distinctWrite_units (j : Fin N) :
    (distinctWrite X i hne π).units j=X.units j+if i=j then 1 else 0:=by
  change cleanRunUnits r α _ _ _ j=_
  exact (TwoWalk.cleanPendantRunLabelsEquiv_units r α X.length b c hbc e f side π P hP
    anchor ha hs A i (distinctBaseAnchor_label X i hne) j).trans
      (congrArg (fun u : ℕ=>u+if i=j then 1 else 0) (distinctBase_units X i hne j))

theorem distinctWrite_positive : 0<(distinctWrite X i hne π).units i:=by
  rw [distinctWrite_units]
  simp only [ite_true]
  omega

private theorem distinctWrite_old_anchor_class :
    Quotient.mk _ (distinctWriteCarrier X i hne π (.inl (anchor 0)))=
      cleanLabeledStrand r α (distinctWriteLength X i) (distinctWriteRaw X i hne π)
        (distinctWriteLabels X i hne π) i 0:=by
  apply (distinctWriteLabels X i hne π).val.injective
  have hh:=TwoWalk.cleanPendantRunLabelsEquiv_apply r α X.length b c hbc e f side π P hP
    anchor ha hs A (Quotient.mk _ (distinctWriteCarrier X i hne π (.inl (anchor 0))))
  have hc:=congrArg (A).val (TwoWalk.cleanPendantStrandEquiv_old r α X.length b c hbc e f side π P hP
    anchor ha hs (anchor 0))
  exact hh.trans (hc.trans ((distinctBaseAnchor_label X i hne 0).trans
    ((distinctWriteLabels X i hne π).val.apply_symm_apply (i,0)).symm))

@[simp] theorem distinctWrite_last :
    (distinctWrite X i hne π).last i=distinctWriteCarrier X i hne π (.inr 0):=by
  change cleanActiveLast r α _ _ _ i=_
  exact (cleanActiveLast_eq_last r α _ _ _ i
    (distinctWriteCarrier X i hne π (.inl (anchor 0)))
    (distinctWrite_old_anchor_class X i hne π)).trans
      (TwoWalk.clean_pendant_actual_last r α X.length b c hbc e f side π P hP anchor ha hs
        (cleanLabeledRepresentative r α low P₀ A i 0) rfl rfl)

@[simp] theorem distinctWrite_mate :
    (distinctWrite X i hne π).mate i=distinctWriteCarrier X i hne π (.inr 1):=by
  change cleanMate r _ _ ((distinctWrite X i hne π).last i)=_
  rw [distinctWrite_last]
  exact TwoWalk.cleanEdgeCarrier_mate_fresh r X.length b c hbc p q side π P₀ 0

@[simp] theorem distinctWrite_letter :
    (cleanCellData r (distinctWriteLength X i) (distinctWriteRaw X i hne π)
      ((distinctWrite X i hne π).last i)).1=π:=by
  rw [distinctWrite_last]
  exact congrArg Prod.fst (TwoWalk.cleanEdgeCarrier_data_fresh_zero r X.length b c hbc p q side π P₀)

@[simp] theorem distinctWrite_penultimate :
    cleanActivePenultimate r α (distinctWriteLength X i) (distinctWriteRaw X i hne π)
      (distinctWriteLabels X i hne π) i (distinctWrite_positive X i hne π)=
        distinctWriteCarrier X i hne π (.inl (anchor 0)):=by
  let z:=cleanLabeledRepresentative r α (distinctWriteLength X i) (distinctWriteRaw X i hne π)
    (distinctWriteLabels X i hne π) i 0
  have hr : (cleanStrandSetoid r α (distinctWriteLength X i) (distinctWriteRaw X i hne π)).r z
      (distinctWriteCarrier X i hne π (.inl (anchor 0))):=
    Quotient.exact ((cleanLabeledRepresentative_class r α _ _ _ i 0).trans
      (distinctWrite_old_anchor_class X i hne π).symm)
  have hz:=cleanActiveLength_gt_one r α _ _ _ i (distinctWrite_positive X i hne π)
  have hcomp:=TwoWalk.clean_pendant_primary_length_gt_one r α X.length b c hbc e f side π P hP
    anchor ha hs (cleanLabeledRepresentative r α low P₀ A i 0) rfl rfl
  change (cleanStrandPenultimate r α _ _ z hz).val=_
  exact (cleanStrandPenultimate_eq_of_related r α _ _ z _ hr hz hcomp).trans
    (TwoWalk.clean_pendant_actual_penultimate r α X.length b c hbc e f side π P hP anchor
      (distinctBaseAnchor_val X i hne) hs
      (cleanLabeledRepresentative r α low P₀ A i 0) rfl rfl)

@[simp] theorem distinctWrite_source : (distinctWrite X i hne π).source i=X.source i:=by
  have h:=last_source (distinctWrite X i hne π) i
  rw [distinctWrite_last] at h
  exact h.symm.trans (last_source X i)

@[simp] theorem distinctWrite_target : (distinctWrite X i hne π).target i=X.target i:=by
  have h:=mate_target (distinctWrite X i hne π) i
  rw [distinctWrite_mate] at h
  exact h.symm.trans (mate_target X i)

theorem distinctWrite_distinct : (distinctWrite X i hne π).DistinctAt i:=by
  change (distinctWrite X i hne π).source i≠(distinctWrite X i hne π).target i
  rw [distinctWrite_source,distinctWrite_target]
  exact hne
end Writer
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `distinct_writer_formula` -/

section

/-! Actual original coordinates evaluate the intrinsic writer. All
coordinates below are witnessed by the genuine computed last/mate;
no chart is retained in the state or independent code. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_restore)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N) (i : Fin N)

theorem distinctBaseLast_data (hne : X.DistinctAt i) :
    cleanCellData r (distinctBaseLength X i) (distinctBaseRaw X i hne) (distinctBaseLast X i hne)=
      cleanCellData r X.length X.raw (X.last i):=by
  have h0:=congrArg (cleanCellData r (distinctBaseLength X i) (distinctBaseRaw X i hne))
    (distinctBaseLast_eq X i hne)
  have h1:=cleanEdgeRawEqEquiv_data r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm
    (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw (X.last i))
  exact h0.trans (h1.trans (cleanEdgeLengthCast_data r (distinctBaseLength_eq X i).symm X.raw (X.last i)))

theorem distinctBaseSide_actual (hne : X.DistinctAt i) :
    distinctBaseSide X i hne=TwoWalk.primarySide (cleanCellData r X.length X.raw (X.last i)).2:=
  (distinctBaseSide_primary X i hne).trans
    (congrArg (fun d : Equiv.Perm (Fin 2)×Equiv.Perm (Fin 2)=>TwoWalk.primarySide d.2)
      (distinctBaseLast_data X i hne))

theorem distinctWriteLength_of_edges (b c : I) (e : Fin (X.length b)) (f : Fin (X.length c))
    (ha : (X.last i).val=Sigma.mk b e) (hb : (X.mate i).val=Sigma.mk c f) :
    distinctWriteLength X i=setLengths X.length b c (X.length b+1) (X.length c+1):=by
  have h0 : distinctSource X i=b:=congrArg Sigma.fst ha
  have h1 : distinctTarget X i=c:=congrArg Sigma.fst hb
  exact congrArg₂ (fun b c=>setLengths X.length b c (X.length b+1) (X.length c+1)) h0 h1

theorem distinctWriteRaw_of_edges (hne : X.DistinctAt i) (π : Equiv.Perm (Fin 2))
    (b c : I) (hbc : b≠c) (e : Fin (X.length b)) (f : Fin (X.length c))
    (ha : (X.last i).val=Sigma.mk b e) (hb : (X.mate i).val=Sigma.mk c f) :
    rawLengthCast r (distinctWriteLength_of_edges X i b c e f ha hb) (distinctWriteRaw X i hne π)=
      TwoWalk.rawInsert r X.length b c hbc
        (StationaryTwoWalkSource.endpointIndex e 1)
        (StationaryTwoWalkSource.endpointIndex f ((cleanCellData r X.length X.raw (X.last i)).2 1))
        (TwoWalk.primarySide (cleanCellData r X.length X.raw (X.last i)).2) π
        (rawLengthCast r (setLengths_restore X.length b c).symm X.raw):=by
  have h0 : distinctSource X i=b:=congrArg Sigma.fst ha
  have h1 : distinctTarget X i=c:=congrArg Sigma.fst hb
  subst b
  subst c
  have he : e=distinctSourceEdge X i:=
    Fin.ext (congrArg (fun a : Edge X.length=>a.2.val) ha).symm
  have hf : f=distinctTargetEdge X i:=
    Fin.ext (congrArg (fun a : Edge X.length=>a.2.val) hb).symm
  subst e
  subst f
  change distinctWriteRaw X i hne π=_
  have hs:=congrArg (fun s : Fin 2→ Fin 2=>TwoWalk.rawInsert r X.length
    (distinctSource X i) (distinctTarget X i) (distinctCopies_ne X i hne)
    (StationaryTwoWalkSource.endpointIndex (distinctSourceEdge X i) (s 0))
    (StationaryTwoWalkSource.endpointIndex (distinctTargetEdge X i) (s 1)) s π
    (distinctBaseRaw X i hne)) (distinctBaseSide_actual X i hne)
  have hp:=congrArg (fun Q : RawPairing r (distinctBaseLength X i)=>TwoWalk.rawInsert r X.length
    (distinctSource X i) (distinctTarget X i) (distinctCopies_ne X i hne)
    (StationaryTwoWalkSource.endpointIndex (distinctSourceEdge X i) 1)
    (StationaryTwoWalkSource.endpointIndex (distinctTargetEdge X i)
      ((cleanCellData r X.length X.raw (X.last i)).2 1))
    (TwoWalk.primarySide (cleanCellData r X.length X.raw (X.last i)).2) π Q)
      (distinctBaseRaw_eq X i hne)
  exact hs.trans hp
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `distinct_raw_reassembly` -/

section

/-! The actual lower reader and the independent recovered port letter
reassemble the complete original raw word. Selected lengths are genuine
computed equalities; no lower word or inverse is a premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left
  setLengths_right setLengths_restore cleanSelectedOriginalEdge_zero cleanSelectedOriginalEdge_one)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

omit [Fintype I] in
theorem selectedRestore (l : I→ℕ) (b c : I) (n k : ℕ)
    (hn : l b=n) (hk : l c=k) : setLengths l b c n k=l:=by
  subst n
  subst k
  exact setLengths_restore l b c

private theorem writerLength_of_chart (X : RawCleanUnitState r α N) (i : Fin N)
    (b c : I) (n k : ℕ) (hn : X.length b=n) (hk : X.length c=k) (e : Fin n) (f : Fin k)
    (ha : (X.last i).val=Sigma.mk b (Fin.cast hn.symm e))
    (hb : (X.mate i).val=Sigma.mk c (Fin.cast hk.symm f)) :
    distinctWriteLength X i=setLengths X.length b c (n+1) (k+1):=by
  subst n
  subst k
  exact distinctWriteLength_of_edges X i b c e f ha hb

private theorem writerRaw_of_chart (X : RawCleanUnitState r α N) (i : Fin N)
    (hne : X.DistinctAt i) (π : Equiv.Perm (Fin 2))
    (b c : I) (hbc : b≠c) (n k : ℕ) (hn : X.length b=n) (hk : X.length c=k) (e : Fin n) (f : Fin k)
    (ha : (X.last i).val=Sigma.mk b (Fin.cast hn.symm e))
    (hb : (X.mate i).val=Sigma.mk c (Fin.cast hk.symm f)) :
    rawLengthCast r (writerLength_of_chart X i b c n k hn hk e f ha hb) (distinctWriteRaw X i hne π)=
      TwoWalk.rawInsert r X.length b c hbc (StationaryTwoWalkSource.endpointIndex e 1)
        (StationaryTwoWalkSource.endpointIndex f ((cleanCellData r X.length X.raw (X.last i)).2 1))
        (TwoWalk.primarySide (cleanCellData r X.length X.raw (X.last i)).2) π
        (rawLengthCast r (selectedRestore X.length b c n k hn hk).symm X.raw):=by
  subst n
  subst k
  exact distinctWriteRaw_of_edges X i hne π b c hbc e f ha hb

omit [Fintype I] in
private theorem setLengths_overwrite (l : I→ℕ) (b c : I) (n k a d : ℕ) :
    setLengths (setLengths l b c n k) b c a d=setLengths l b c a d:=by
  funext j
  simp only [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength]
  split_ifs <;> rfl

section Reassembly
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
local notation "A" => X.last i
local notation "b" => cleanCutSource r X.length X.raw A
local notation "c" => cleanCutTarget r X.length X.raw A
local notation "n" => cleanCutSourceLength r X.length X.raw A
local notation "k" => cleanCutTargetLength r X.length X.raw A
local notation "low" => cleanCutLowerLength r X.length X.raw A
local notation "up" => cleanCutUpperLength r X.length X.raw A
local notation "hbc" => distinctReadCopies_ne X i hne
local notation "e" => distinctReadSourceEdge X i hu hne
local notation "f" => distinctReadTargetEdge X i hu hne
local notation "side" => distinctReadSide X i
local notation "π" => distinctReadLetter X i
local notation "Y" => distinctRead X i hu hne
local notation "hY" => distinctRead_distinct X i hu hne

private theorem read_source_length : (Y).length b=n:=setLengths_left X.length b c hbc n k
private theorem read_target_length : (Y).length c=k:=setLengths_right X.length b c n k

theorem read_last_chart : ((Y).last i).val=Sigma.mk b
    (Fin.cast (read_source_length X i hu hne).symm e):=
  (congrArg Subtype.val (distinctRead_last X i hu hne)).trans
    ((distinctReadAnchor_val X i hu hne 0).trans (cleanSelectedOriginalEdge_zero X.length b c hbc e f))
theorem read_mate_chart : ((Y).mate i).val=Sigma.mk c
    (Fin.cast (read_target_length X i hu hne).symm f):=
  (congrArg Subtype.val (distinctRead_mate X i hu hne)).trans
    ((distinctReadAnchor_val X i hu hne 1).trans (cleanSelectedOriginalEdge_one X.length b c hbc e f))

noncomputable def distinctReadWriteLengthEq : distinctWriteLength (Y) i=X.length:=
  (writerLength_of_chart (Y) i b c n k (read_source_length X i hu hne) (read_target_length X i hu hne)
    e f (read_last_chart X i hu hne) (read_mate_chart X i hu hne)).trans
      ((setLengths_overwrite X.length b c n k (n+1) (k+1)).trans (cleanCutUpperLength_eq r X.length X.raw A))

/-- The actual recovered lower word, with the one actual recovered
port letter, rebuilds every original colored mate. -/
theorem distinctReadWrite_raw : rawLengthCast r (distinctReadWriteLengthEq X i hu hne)
    (distinctWriteRaw (Y) i hY π)=X.raw:=by
  let hl:=selectedRestore (Y).length b c n k (read_source_length X i hu hne) (read_target_length X i hu hne)
  let hw:=writerLength_of_chart (Y) i b c n k (read_source_length X i hu hne) (read_target_length X i hu hne)
    e f (read_last_chart X i hu hne) (read_mate_chart X i hu hne)
  let hU:=setLengths_overwrite X.length b c n k (n+1) (k+1)
  let hO:=cleanCutUpperLength_eq r X.length X.raw A
  have hn:=TwoWalk.rawInsert_lengthCast r X.length (Y).length b c hbc
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π hl.symm hU.symm (Y).raw
  have hwraw:=writerRaw_of_chart (Y) i hY π b c hbc n k
    (read_source_length X i hu hne) (read_target_length X i hu hne)
    e f (read_last_chart X i hu hne) (read_mate_chart X i hu hne)
  have hd:=distinctRead_last_direction X i hu hne
  have hc:=congrArg (fun η : Equiv.Perm (Fin 2)=>TwoWalk.rawInsert r (Y).length b c hbc
    (StationaryTwoWalkSource.endpointIndex e 1) (StationaryTwoWalkSource.endpointIndex f (η 1))
    (TwoWalk.primarySide η) π (rawLengthCast r hl.symm (Y).raw)) hd
  have hh : rawLengthCast r hw (distinctWriteRaw (Y) i hY π)=
      rawLengthCast r hU.symm (distinctReadRebuiltRaw X i hu hne):=
    hwraw.trans (hc.trans hn.symm)
  let he:=hU.trans hO
  have hfinal : rawLengthCast r hO (distinctReadRebuiltRaw X i hu hne)=X.raw:=
    (congrArg (rawLengthCast r hO) (distinctReadRebuiltRaw_eq X i hu hne)).trans
      (rawLengthCast_inverse r hO X.raw)
  exact (rawLengthCast_trans r hw he (distinctWriteRaw (Y) i hY π)).symm.trans
    ((congrArg (rawLengthCast r he) hh).trans
      ((rawLengthCast_trans r hU.symm he (distinctReadRebuiltRaw X i hu hne)).trans hfinal))
end Reassembly
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
