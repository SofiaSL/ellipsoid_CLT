import graph.multi.walk.clean.distinct_raw_reassembly
import graph.multi.walk.clean.edge_cast_algebra
import graph.multi.walk.clean.distinct
import graph.multi.walk.two.walk
import graph.multi.walk.two.walk_clean

/-!
# Distinct unit equiv

This module collects the following parts, each in its own section:

- `distinct_writer_length`: The actual output last pair recovers the complete original copy length function, including every unselected source copy.
- `distinct_writer_metadata`: Every oriented run label retains its two actual copy endpoints; only the chosen component's excess-cell unit changes.
- `distinct_writer_reader_pivots`: The actual fresh Last/mate pair recovers the original two insertion cuts. This includes both terminal gaps, with no endpoint-side choice.
- `distinct_left_inverse_raw`: Reading an actual distinct-copy written unit recovers every original lower mate. The retained layout determines it independently of the new endpoint and port permutations.
- `distinct_writer_retained_labels`: Every retained original clean cell keeps its complete oriented strand label under the actual computed distinct-copy writer.
- `distinct_left_inverse`: The actual distinct-copy reader undoes its writer on the entire original state, including every oriented strand label.
- `distinct_state_reassembly`: The intrinsic distinct-copy writer and reader are a genuine full state reassembly, including every oriented component label.
- `distinct_unit_equiv`: The genuine distinct-copy clean unit equivalence. The sole independent letter is the original two-port permutation; every chart and lower state is computed from original raw data and all oriented stra
-/

/-! ## `distinct_writer_length` -/

section

/-! The actual output last pair recovers the complete original copy
length function, including every unselected source copy. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open CompressedLiftGram.SchurSourcePhysical.TwoWalk
  (setLengths setLengths_left setLengths_right setLengths_other)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N) (i : Fin N) (hne : X.DistinctAt i)
  (π : Equiv.Perm (Fin 2))
local notation "W" => distinctWrite X i hne π
local notation "b" => distinctSource X i
local notation "c" => distinctTarget X i
local notation "hbc" => distinctCopies_ne X i hne

theorem distinctWrite_cutSource :
    cleanCutSource r (W).length (W).raw ((W).last i)=b:=by
  change ((W).last i).val.1=b
  rw [distinctWrite_last]
  rfl

theorem distinctWrite_cutTarget :
    cleanCutTarget r (W).length (W).raw ((W).last i)=c:=by
  change ((W).mate i).val.1=c
  rw [distinctWrite_mate]
  rfl

theorem distinctWrite_cutSourceLength :
    cleanCutSourceLength r (W).length (W).raw ((W).last i)=X.length b:=by
  change (W).length (cleanCutSource r (W).length (W).raw ((W).last i))-1=X.length b
  rw [distinctWrite_cutSource]
  change setLengths X.length b c (X.length b+1) (X.length c+1) b-1=X.length b
  rw [setLengths_left X.length b c hbc]
  omega

theorem distinctWrite_cutTargetLength :
    cleanCutTargetLength r (W).length (W).raw ((W).last i)=X.length c:=by
  change (W).length (cleanCutTarget r (W).length (W).raw ((W).last i))-1=X.length c
  rw [distinctWrite_cutTarget]
  change setLengths X.length b c (X.length b+1) (X.length c+1) c-1=X.length c
  rw [setLengths_right]
  omega

theorem distinctWrite_cutLowerLength :
    cleanCutLowerLength r (W).length (W).raw ((W).last i)=X.length:=by
  unfold cleanCutLowerLength
  rw [distinctWrite_cutSource,distinctWrite_cutTarget,distinctWrite_cutSourceLength,
    distinctWrite_cutTargetLength]
  change setLengths (setLengths X.length b c (X.length b+1) (X.length c+1)) b c
    (X.length b) (X.length c)=X.length
  funext j
  by_cases hjb : j=b
  · subst j
    simp only [setLengths_left _ b c hbc]
  · by_cases hjc : j=c
    · subst j
      simp only [setLengths_right]
    · rw [setLengths_other _ b c j _ _ hjb hjc]
      exact setLengths_other X.length b c j _ _ hjb hjc
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `distinct_writer_metadata` -/

section

/-! Every oriented run label retains its two actual copy endpoints;
only the chosen component's excess-cell unit changes. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N) (i : Fin N) (hne : X.DistinctAt i)
  (π : Equiv.Perm (Fin 2))
local notation "b" => distinctSource X i
local notation "c" => distinctTarget X i
local notation "hbc" => distinctCopies_ne X i hne
local notation "e" => distinctSourceEdge X i
local notation "f" => distinctTargetEdge X i
local notation "side" => distinctBaseSide X i hne
local notation "P" => distinctStationaryRaw X i hne
local notation "low" => distinctBaseLength X i
local notation "anchor" => distinctBaseAnchor X i hne
local notation "ha" => distinctBaseAnchor_val X i hne
local notation "hs" => distinctBaseAnchor_stopped X i hne
local notation "hP" => distinctBase_crossMates X i hne
local notation "A" => distinctBaseLabels X i hne

theorem distinctWrite_source_all (j : Fin N) :
    (distinctWrite X i hne π).source j=X.source j:=by
  have hp:=TwoWalk.cleanPendantRunLabelsEquiv_source r α X.length b c hbc e f side π P hP
    anchor ha hs A j
  have hr:=cleanRunSource_rawEq r α low (distinctBaseRaw_eq X i hne).symm
    (distinctLengthLabels X i) j
  have hl:=cleanRunSource_lengthCast r α (distinctBaseLength_eq X i).symm X.raw X.labels j
  exact hp.trans (hr.trans hl)

theorem distinctWrite_target_all (j : Fin N) :
    (distinctWrite X i hne π).target j=X.target j:=by
  have hp:=TwoWalk.cleanPendantRunLabelsEquiv_target r α X.length b c hbc e f side π P hP
    anchor ha hs A j
  have hr:=cleanRunTarget_rawEq r α low (distinctBaseRaw_eq X i hne).symm
    (distinctLengthLabels X i) j
  have hl:=cleanRunTarget_lengthCast r α (distinctBaseLength_eq X i).symm X.raw X.labels j
  exact hp.trans (hr.trans hl)

theorem distinctWrite_distinctAt_iff (j : Fin N) :
    (distinctWrite X i hne π).DistinctAt j↔X.DistinctAt j:=by
  change (distinctWrite X i hne π).source j≠(distinctWrite X i hne π).target j↔X.source j≠X.target j
  rw [distinctWrite_source_all,distinctWrite_target_all]
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `distinct_writer_reader_pivots` -/

section

/-! The actual fresh Last/mate pair recovers the original two insertion
cuts. This includes both terminal gaps, with no endpoint-side choice. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N) (i : Fin N) (hne : X.DistinctAt i)
  (π : Equiv.Perm (Fin 2))
local notation "Y" => distinctWrite X i hne π
local notation "b" => distinctSource X i
local notation "c" => distinctTarget X i
local notation "e" => distinctSourceEdge X i
local notation "f" => distinctTargetEdge X i
local notation "side" => distinctBaseSide X i hne

theorem distinctWrite_cutSourcePivot :
    Fin.cast (congrArg (fun n : ℕ=>n+1) (distinctWrite_cutSourceLength X i hne π))
      (cleanCutSourcePivot r (Y).length (Y).raw ((Y).last i))=
        StationaryTwoWalkSource.endpointIndex e (side 0):=by
  apply Fin.ext
  change ((Y).last i).val.2.val=(StationaryTwoWalkSource.endpointIndex e (side 0)).val
  rw [distinctWrite_last]
  rfl

theorem distinctWrite_cutTargetPivot :
    Fin.cast (congrArg (fun n : ℕ=>n+1) (distinctWrite_cutTargetLength X i hne π))
      (cleanCutTargetPivot r (Y).length (Y).raw ((Y).last i))=
        StationaryTwoWalkSource.endpointIndex f (side 1):=by
  apply Fin.ext
  change ((Y).mate i).val.2.val=(StationaryTwoWalkSource.endpointIndex f (side 1)).val
  rw [distinctWrite_mate]
  rfl

/-- The sole recovered independent letter is exactly the inserted letter. -/
theorem distinctReadLetter_write : distinctReadLetter Y i=π:=distinctWrite_letter X i hne π
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `distinct_left_inverse_raw` -/

section

/-! Reading an actual distinct-copy written unit recovers every original
lower mate. The retained layout determines it independently of the new
endpoint and port permutations. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section LeftRaw
variable (X : RawCleanUnitState r α N) (i : Fin N) (hne : X.DistinctAt i)
  (π : Equiv.Perm (Fin 2))
local notation "W" => distinctWrite X i hne π
local notation "positive" => distinctWrite_positive X i hne π
local notation "different" => distinctWrite_distinct X i hne π
local notation "b" => distinctSource X i
local notation "c" => distinctTarget X i
local notation "hbc" => distinctCopies_ne X i hne
local notation "n" => X.length b
local notation "k" => X.length c
local notation "side" => distinctBaseSide X i hne
local notation "p" => StationaryTwoWalkSource.endpointIndex (distinctSourceEdge X i) (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex (distinctTargetEdge X i) (side 1)
local notation "P₀" => distinctBaseRaw X i hne
local notation "A" => RawCleanUnitState.last W i
local notation "bR" => cleanCutSource r (distinctWriteLength X i) (distinctWriteRaw X i hne π) A
local notation "cR" => cleanCutTarget r (distinctWriteLength X i) (distinctWriteRaw X i hne π) A
local notation "nR" => cleanCutSourceLength r (distinctWriteLength X i) (distinctWriteRaw X i hne π) A
local notation "kR" => cleanCutTargetLength r (distinctWriteLength X i) (distinctWriteRaw X i hne π) A
local notation "hbcR" => distinctReadCopies_ne W i different
local notation "eR" => distinctReadSourceEdge W i positive different
local notation "fR" => distinctReadTargetEdge W i positive different
local notation "sideR" => distinctReadSide W i
local notation "pR" => StationaryTwoWalkSource.endpointIndex eR (sideR 0)
local notation "qR" => StationaryTwoWalkSource.endpointIndex fR (sideR 1)
local notation "Q₀" => distinctReadBaseRaw W i positive different
local notation "πR" => distinctReadLetter W i
local notation "hL" => distinctWrite_cutLowerLength X i hne π
local notation "hC" => distinctBaseLength_eq X i
local notation "hU" => cleanCutUpperLength_eq r (distinctWriteLength X i) (distinctWriteRaw X i hne π) A

private theorem leftRawLowerLength : cleanCutLowerLength r (W).length (W).raw A=distinctBaseLength X i:=
  (hL).trans (hC).symm
local notation "hLow" => leftRawLowerLength X i hne π

/-- The actual reader of the actual writer has the entire original lower raw word. -/
theorem distinctRead_write_raw :
    rawLengthCast r hL (distinctRead W i positive different).raw=X.raw:=by
  have hp : Fin.cast (congrArg (fun z : ℕ=>z+1) (distinctWrite_cutSourceLength X i hne π)) pR=p:=
    (congrArg (Fin.cast (congrArg (fun z : ℕ=>z+1) (distinctWrite_cutSourceLength X i hne π)))
      (distinctRead_sourcePivot W i positive different).symm).trans (distinctWrite_cutSourcePivot X i hne π)
  have hq : Fin.cast (congrArg (fun z : ℕ=>z+1) (distinctWrite_cutTargetLength X i hne π)) qR=q:=
    (congrArg (Fin.cast (congrArg (fun z : ℕ=>z+1) (distinctWrite_cutTargetLength X i hne π)))
      (distinctRead_targetPivot W i positive different).symm).trans (distinctWrite_cutTargetPivot X i hne π)
  have hnat:=TwoWalk.rawInsert_index_natural r (W).length X.length bR cR b c hbcR hbc
    (distinctWrite_cutSource X i hne π) (distinctWrite_cutTarget X i hne π)
    (distinctWrite_cutSourceLength X i hne π) (distinctWrite_cutTargetLength X i hne π)
    pR qR hLow hU sideR πR Q₀
  rw [hp,hq] at hnat
  have hr:=congrArg (rawLengthCast r hU) (distinctReadRebuiltRaw_eq W i positive different)
  have hu : rawLengthCast r hU (cleanCutNormalizedRaw r (W).length (W).raw A)=(W).raw:=
    rawLengthCast_inverse r hU (W).raw
  have he : TwoWalk.rawInsert r X.length b c hbc p q sideR πR (rawLengthCast r hLow Q₀)=
      TwoWalk.rawInsert r X.length b c hbc p q side π P₀:=hnat.symm.trans (hr.trans hu)
  have hbase:=TwoWalk.rawInsert_old_recover r X.length b c hbc p q sideR side πR π
    (rawLengthCast r hLow Q₀) P₀ he
  apply (rawLengthCast r (hC).symm).injective
  exact (rawLengthCast_trans r hL (hC).symm Q₀).trans (hbase.trans (distinctBaseRaw_eq X i hne))
end LeftRaw
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `distinct_writer_retained_labels` -/

section

/-! Every retained original clean cell keeps its complete oriented
strand label under the actual computed distinct-copy writer. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Retained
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

noncomputable def distinctWriteBaseEdgeEquiv : CleanEdge r X.length X.raw≃CleanEdge r low P₀:=
  (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw).trans
    (cleanEdgeRawEqEquiv r low (distinctBaseRaw_eq X i hne).symm)
noncomputable def distinctWriteOldEdge (a : CleanEdge r X.length X.raw) :
    CleanEdge r (distinctWriteLength X i) (distinctWriteRaw X i hne π):=
  distinctWriteCarrier X i hne π (.inl (distinctWriteBaseEdgeEquiv X i hne a))

theorem distinctWriteOldEdge_val (a : CleanEdge r X.length X.raw) :
    (distinctWriteOldEdge X i hne π a).val=
      CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge X.length b c hbc p q
        (edgeLengthCast (distinctBaseLength_eq X i).symm a.val):=by
  change CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge X.length b c hbc p q
    (cleanEdgeRawEqEquiv r low (distinctBaseRaw_eq X i hne).symm
      (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw a)).val=_
  exact congrArg (CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge X.length b c hbc p q)
    ((cleanEdgeRawEqEquiv_val r low (distinctBaseRaw_eq X i hne).symm _).trans
      (cleanEdgeLengthCast_val r (distinctBaseLength_eq X i).symm X.raw a))

private theorem baseLabels_edge (a : CleanEdge r X.length X.raw) :
    (A).val (Quotient.mk _ (distinctWriteBaseEdgeEquiv X i hne a))=X.labels.val (Quotient.mk _ a):=
  (cleanRunLabelsRawEq_clean_apply r α low (distinctBaseRaw_eq X i hne).symm
    (cleanRunLabelsLengthCastEquiv r α (distinctBaseLength_eq X i).symm X.raw N X.labels)
      (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw a)).trans
        (cleanRunLabelsLengthCast_clean_apply r α (distinctBaseLength_eq X i).symm X.raw X.labels a)

/-- No oriented label is changed on a retained original cell. -/
theorem distinctWriteOldEdge_label (a : CleanEdge r X.length X.raw) :
    (distinctWriteLabels X i hne π).val (Quotient.mk _ (distinctWriteOldEdge X i hne π a))=
      X.labels.val (Quotient.mk _ a):=
  (TwoWalk.cleanPendantRunLabelsEquiv_apply r α X.length b c hbc e f side π P hP anchor ha hs A
    (Quotient.mk _ (distinctWriteOldEdge X i hne π a))).trans
      ((congrArg (A).val (TwoWalk.cleanPendantStrandEquiv_old r α X.length b c hbc e f side π
        P hP anchor ha hs (distinctWriteBaseEdgeEquiv X i hne a))).trans
          (baseLabels_edge X i hne a))
end Retained

private theorem oldOriginalEdge_of_edges (X : RawCleanUnitState r α N) (i : Fin N)
    (hne : X.DistinctAt i) (b c : I) (hbc : b≠c)
    (e : Fin (X.length b)) (f : Fin (X.length c))
    (ha : (X.last i).val=Sigma.mk b e) (hb : (X.mate i).val=Sigma.mk c f)
    (a : Edge X.length) :
    edgeLengthCast (distinctWriteLength_of_edges X i b c e f ha hb)
      (CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge X.length
        (distinctSource X i) (distinctTarget X i) (distinctCopies_ne X i hne)
        (StationaryTwoWalkSource.endpointIndex (distinctSourceEdge X i) (distinctBaseSide X i hne 0))
        (StationaryTwoWalkSource.endpointIndex (distinctTargetEdge X i) (distinctBaseSide X i hne 1))
        (edgeLengthCast (distinctBaseLength_eq X i).symm a))=
      CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge X.length b c hbc
        (StationaryTwoWalkSource.endpointIndex e 1)
        (StationaryTwoWalkSource.endpointIndex f ((cleanCellData r X.length X.raw (X.last i)).2 1))
        (edgeLengthCast (CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths_restore X.length b c).symm a):=by
  have h0 : distinctSource X i=b:=congrArg Sigma.fst ha
  have h1 : distinctTarget X i=c:=congrArg Sigma.fst hb
  let hn:=congrArg X.length h0
  let hk:=congrArg X.length h1
  have hp : Fin.cast (congrArg (fun z : ℕ=>z+1) hn)
      (StationaryTwoWalkSource.endpointIndex (distinctSourceEdge X i) (distinctBaseSide X i hne 0))=
        StationaryTwoWalkSource.endpointIndex e 1:=by
    apply Fin.ext
    have hv : (distinctSourceEdge X i).val=e.val:=congrArg (fun a : Edge X.length=>a.2.val) ha
    have hs : distinctBaseSide X i hne 0=1:=congrFun (distinctBaseSide_actual X i hne) 0
    change (StationaryTwoWalkSource.endpointIndex (distinctSourceEdge X i) (distinctBaseSide X i hne 0)).val=
      (StationaryTwoWalkSource.endpointIndex e 1).val
    rw [hs]
    change (distinctSourceEdge X i).val+1=e.val+1
    exact congrArg (fun z : ℕ=>z+1) hv
  have hq : Fin.cast (congrArg (fun z : ℕ=>z+1) hk)
      (StationaryTwoWalkSource.endpointIndex (distinctTargetEdge X i) (distinctBaseSide X i hne 1))=
        StationaryTwoWalkSource.endpointIndex f ((cleanCellData r X.length X.raw (X.last i)).2 1):=by
    apply Fin.ext
    have hv : (distinctTargetEdge X i).val=f.val:=congrArg (fun a : Edge X.length=>a.2.val) hb
    have hs : distinctBaseSide X i hne 1=(cleanCellData r X.length X.raw (X.last i)).2 1:=
      congrFun (distinctBaseSide_actual X i hne) 1
    change (StationaryTwoWalkSource.endpointIndex (distinctTargetEdge X i) (distinctBaseSide X i hne 1)).val=
      (StationaryTwoWalkSource.endpointIndex f ((cleanCellData r X.length X.raw (X.last i)).2 1)).val
    rw [hs]
    unfold StationaryTwoWalkSource.endpointIndex
    split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega
  let hl : distinctBaseLength X i=
      CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths X.length b c (X.length b) (X.length c):=
    (distinctBaseLength_eq X i).trans
      (CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths_restore X.length b c).symm
  have ht:=TwoWalk.cleanOldEdge_index_cast X.length X.length
    (distinctSource X i) (distinctTarget X i) b c (distinctCopies_ne X i hne) hbc h0 h1 hn hk
    (StationaryTwoWalkSource.endpointIndex (distinctSourceEdge X i) (distinctBaseSide X i hne 0))
    (StationaryTwoWalkSource.endpointIndex (distinctTargetEdge X i) (distinctBaseSide X i hne 1))
    hl (distinctWriteLength_of_edges X i b c e f ha hb)
    (edgeLengthCast (distinctBaseLength_eq X i).symm a)
  rw [hp,hq] at ht
  exact ht.trans (congrArg (CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge X.length b c hbc
    (StationaryTwoWalkSource.endpointIndex e 1)
    (StationaryTwoWalkSource.endpointIndex f ((cleanCellData r X.length X.raw (X.last i)).2 1)))
      (edgeLengthCast_trans (distinctBaseLength_eq X i).symm hl a))

/-- Literal old-edge evaluation in any witnessed actual Last/mate chart. -/
theorem distinctWriteOldEdge_of_edges (X : RawCleanUnitState r α N) (i : Fin N)
    (hne : X.DistinctAt i) (π : Equiv.Perm (Fin 2))
    (b c : I) (hbc : b≠c) (e : Fin (X.length b)) (f : Fin (X.length c))
    (ha : (X.last i).val=Sigma.mk b e) (hb : (X.mate i).val=Sigma.mk c f)
    (a : CleanEdge r X.length X.raw) :
    edgeLengthCast (distinctWriteLength_of_edges X i b c e f ha hb)
      (distinctWriteOldEdge X i hne π a).val=
      CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge X.length b c hbc
        (StationaryTwoWalkSource.endpointIndex e 1)
        (StationaryTwoWalkSource.endpointIndex f ((cleanCellData r X.length X.raw (X.last i)).2 1))
        (edgeLengthCast (CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths_restore X.length b c).symm a.val):=by
  have hv:=congrArg (edgeLengthCast (distinctWriteLength_of_edges X i b c e f ha hb))
    (distinctWriteOldEdge_val X i hne π a)
  exact hv.trans (oldOriginalEdge_of_edges X i hne b c hbc e f ha hb a.val)
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `distinct_left_inverse` -/

section

/-! The actual distinct-copy reader undoes its writer on the entire
original state, including every oriented strand label. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section LeftInverse
variable (X : RawCleanUnitState r α N) (i : Fin N) (hne : X.DistinctAt i)
  (π : Equiv.Perm (Fin 2))
local notation "W" => distinctWrite X i hne π
local notation "positive" => distinctWrite_positive X i hne π
local notation "different" => distinctWrite_distinct X i hne π
local notation "Z" => distinctRead W i positive different
local notation "b" => distinctSource X i
local notation "c" => distinctTarget X i
local notation "hbc" => distinctCopies_ne X i hne
local notation "side" => distinctBaseSide X i hne
local notation "p" => StationaryTwoWalkSource.endpointIndex (distinctSourceEdge X i) (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex (distinctTargetEdge X i) (side 1)
local notation "A" => RawCleanUnitState.last W i
local notation "bR" => cleanCutSource r (distinctWriteLength X i) (distinctWriteRaw X i hne π) A
local notation "cR" => cleanCutTarget r (distinctWriteLength X i) (distinctWriteRaw X i hne π) A
local notation "hbcR" => distinctReadCopies_ne W i different
local notation "eR" => distinctReadSourceEdge W i positive different
local notation "fR" => distinctReadTargetEdge W i positive different
local notation "sideR" => distinctReadSide W i
local notation "pR" => StationaryTwoWalkSource.endpointIndex eR (sideR 0)
local notation "qR" => StationaryTwoWalkSource.endpointIndex fR (sideR 1)
local notation "Q₀" => distinctReadBaseRaw W i positive different
local notation "hL" => distinctWrite_cutLowerLength X i hne π
local notation "hC" => distinctBaseLength_eq X i
local notation "hU" => cleanCutUpperLength_eq r (distinctWriteLength X i) (distinctWriteRaw X i hne π) A
local notation "hr" => distinctRead_write_raw X i hne π

private theorem readWrittenLowerLength : (Z).length=distinctBaseLength X i:=(hL).trans (hC).symm
local notation "hLow" => readWrittenLowerLength X i hne π

private theorem readWrittenBaseRaw : rawLengthCast r hL Q₀=X.raw:=hr
local notation "hRaw" => readWrittenBaseRaw X i hne π

noncomputable def readWrittenDistinctCleanEquiv : CleanEdge r (Z).length (Z).raw≃CleanEdge r X.length X.raw:=
  (cleanEdgeLengthCast r hL Q₀).trans (cleanEdgeRawEqEquiv r X.length hRaw)
local notation "E" => readWrittenDistinctCleanEquiv X i hne π

private theorem readWrittenDistinctClean_normalized_val (a : CleanEdge r (Z).length (Z).raw) :
    edgeLengthCast (hC).symm ((E) a).val=edgeLengthCast hLow a.val:=by
  have he : ((E) a).val=edgeLengthCast hL a.val:=
    (cleanEdgeRawEqEquiv_val r X.length hRaw (cleanEdgeLengthCast r hL Q₀ a)).trans
      (cleanEdgeLengthCast_val r hL Q₀ a)
  exact (congrArg (edgeLengthCast (hC).symm) he).trans (edgeLengthCast_trans hL (hC).symm a.val)

private theorem readWrittenDistinct_oldImage (a : CleanEdge r (Z).length (Z).raw) :
    distinctReadOldEdge W i positive different a=distinctWriteOldEdge X i hne π ((E) a):=by
  apply Subtype.ext
  have ht:=distinctReadOldEdge_normalized_val W i positive different a
  have hread : (distinctReadOldEdge W i positive different a).val=
      edgeLengthCast hU (CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge (W).length bR cR hbcR pR qR a.val):=
    (edgeLengthCast_inverse hU (distinctReadOldEdge W i positive different a).val).symm.trans
      (congrArg (edgeLengthCast hU) ht)
  have hp : Fin.cast (congrArg (fun z : ℕ=>z+1) (distinctWrite_cutSourceLength X i hne π)) pR=p:=
    (congrArg (Fin.cast (congrArg (fun z : ℕ=>z+1) (distinctWrite_cutSourceLength X i hne π)))
      (distinctRead_sourcePivot W i positive different).symm).trans (distinctWrite_cutSourcePivot X i hne π)
  have hq : Fin.cast (congrArg (fun z : ℕ=>z+1) (distinctWrite_cutTargetLength X i hne π)) qR=q:=
    (congrArg (Fin.cast (congrArg (fun z : ℕ=>z+1) (distinctWrite_cutTargetLength X i hne π)))
      (distinctRead_targetPivot W i positive different).symm).trans (distinctWrite_cutTargetPivot X i hne π)
  have hnat:=TwoWalk.cleanOldEdge_index_cast (W).length X.length bR cR b c hbcR hbc
    (distinctWrite_cutSource X i hne π) (distinctWrite_cutTarget X i hne π)
    (distinctWrite_cutSourceLength X i hne π) (distinctWrite_cutTargetLength X i hne π)
    pR qR hLow hU a.val
  rw [hp,hq] at hnat
  have hw:=distinctWriteOldEdge_val X i hne π ((E) a)
  have hb:=congrArg (CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge X.length b c hbc p q)
    (readWrittenDistinctClean_normalized_val X i hne π a)
  exact hread.trans (hnat.trans (hb.symm.trans hw.symm))

private theorem readWrittenDistinct_label (a : CleanEdge r (Z).length (Z).raw) :
    (Z).labels.val (Quotient.mk _ a)=X.labels.val (Quotient.mk _ ((E) a)):=
  (distinctReadOldEdge_label W i positive different a).symm.trans
    ((congrArg (fun d : CleanEdge r (W).length (W).raw=>(W).labels.val (Quotient.mk _ d))
      (readWrittenDistinct_oldImage X i hne π a)).trans (distinctWriteOldEdge_label X i hne π ((E) a)))

/-- The true intrinsic reader recovers all original lower data and labels. -/
theorem distinctRead_write : distinctRead W i positive different=X:=by
  apply eq_of_length_raw_labels Z X hL hr
  apply Subtype.ext
  apply Equiv.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro a
  obtain ⟨a₀,rfl⟩:=(E).surjective a
  exact (cleanRunLabelsRawEq_clean_apply r α X.length hr
    (cleanRunLabelsLengthCastEquiv r α hL (Z).raw N (Z).labels)
    (cleanEdgeLengthCast r hL (Z).raw a₀)).trans
      ((cleanRunLabelsLengthCast_clean_apply r α hL (Z).raw (Z).labels a₀).trans
        (readWrittenDistinct_label X i hne π a₀))
end LeftInverse
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `distinct_state_reassembly` -/

section

/-! The intrinsic distinct-copy writer and reader are a genuine full
state reassembly, including every oriented component label. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right
  setLengths_restore cleanSelectedOriginalEdge_zero cleanSelectedOriginalEdge_one)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

omit [Fintype I] in
private theorem rawCast_injective (r : F→ℕ) {l k : I→ℕ} (h : l=k) :
    Function.Injective (rawLengthCast r h):=by cases h;intro a b he;exact he
omit [Fintype I] in
private theorem edgeCast_cancel {l k m : I→ℕ} (h : l=k) (g : m=k)
    (a : Edge l) (b : Edge m) (he : edgeLengthCast h a=edgeLengthCast g b) :
    edgeLengthCast (h.trans g.symm) a=b:=by cases h;cases g;exact he

private theorem oldEdge_of_chart (X : RawCleanUnitState r α N) (i : Fin N)
    (hne : X.DistinctAt i) (π : Equiv.Perm (Fin 2))
    (b c : I) (hbc : b≠c) (n k : ℕ) (hn : X.length b=n) (hk : X.length c=k) (e : Fin n) (f : Fin k)
    (ha : (X.last i).val=Sigma.mk b (Fin.cast hn.symm e))
    (hb : (X.mate i).val=Sigma.mk c (Fin.cast hk.symm f)) (a : CleanEdge r X.length X.raw) :
    ∃hw : distinctWriteLength X i=setLengths X.length b c (n+1) (k+1),
      edgeLengthCast hw (distinctWriteOldEdge X i hne π a).val=
        CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge X.length b c hbc
          (StationaryTwoWalkSource.endpointIndex e 1)
          (StationaryTwoWalkSource.endpointIndex f ((cleanCellData r X.length X.raw (X.last i)).2 1))
          (edgeLengthCast (selectedRestore X.length b c n k hn hk).symm a.val):=by
  subst n
  subst k
  exact ⟨distinctWriteLength_of_edges X i b c e f ha hb,
    distinctWriteOldEdge_of_edges X i hne π b c hbc e f ha hb a⟩

section Reassembly
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
local notation "A" => X.last i
local notation "b" => cleanCutSource r X.length X.raw A
local notation "c" => cleanCutTarget r X.length X.raw A
local notation "n" => cleanCutSourceLength r X.length X.raw A
local notation "k" => cleanCutTargetLength r X.length X.raw A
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
local notation "T" => TwoWalk.cleanEdgeCarrierEquiv r X.length b c hbc
  (StationaryTwoWalkSource.endpointIndex e (side 0))
  (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P₀
local notation "C" => TwoWalk.cleanPendantStrandEquiv r α X.length b c hbc e f side π P hP anchor ha hs
local notation "L" => TwoWalk.cleanPendantRunLabelsEquiv r α X.length b c hbc e f side π P hP anchor ha hs N
local notation "Y" => distinctRead X i hu hne
local notation "hY" => distinctRead_distinct X i hu hne
local notation "Z" => distinctWrite Y i hY π

noncomputable def distinctReadWritePrimitiveLengthEq : (Z).length=up:=
  (distinctReadWriteLengthEq X i hu hne).trans (hO).symm

noncomputable def distinctReadWritePrimitiveRawEq :
    rawLengthCast r (distinctReadWritePrimitiveLengthEq X i hu hne) (Z).raw=Q:=by
  apply rawCast_injective r (hO)
  have h1 : rawLengthCast r (hO)
      (rawLengthCast r (distinctReadWritePrimitiveLengthEq X i hu hne) (Z).raw)=X.raw:=
    (rawLengthCast_trans r (distinctReadWritePrimitiveLengthEq X i hu hne) (hO) (Z).raw).trans
      (distinctReadWrite_raw X i hu hne)
  have h2 : rawLengthCast r (hO) Q=X.raw:=
    (congrArg (rawLengthCast r (hO)) (distinctReadRebuiltRaw_eq X i hu hne)).trans
      (rawLengthCast_inverse r (hO) X.raw)
  exact h1.trans h2.symm

noncomputable def distinctReadWritePrimitiveCleanEquiv : CleanEdge r (Z).length (Z).raw≃CleanEdge r up Q:=
  (cleanEdgeLengthCast r (distinctReadWritePrimitiveLengthEq X i hu hne) (Z).raw).trans
    (cleanEdgeRawEqEquiv r up (distinctReadWritePrimitiveRawEq X i hu hne))

private theorem read_source_length : (Y).length b=n:=setLengths_left X.length b c hbc n k
private theorem read_target_length : (Y).length c=k:=setLengths_right X.length b c n k

/-- The complete original old-cell embedding is recovered, in original
coordinates, from the actual reader's retained cells. -/
theorem distinctReadWritePrimitiveCleanEquiv_old (a : CleanEdge r low P₀) :
    distinctReadWritePrimitiveCleanEquiv X i hu hne (distinctWriteOldEdge Y i hY π a)=T (.inl a):=by
  obtain ⟨hw,hh⟩:=oldEdge_of_chart Y i hY π b c hbc n k
    (read_source_length X i hu hne) (read_target_length X i hu hne)
    e f (read_last_chart X i hu hne) (read_mate_chart X i hu hne) a
  let hl : setLengths (Y).length b c n k=(Y).length:=by
    rw [←read_source_length X i hu hne,←read_target_length X i hu hne]
    exact setLengths_restore (Y).length b c
  have hd:=distinctRead_last_direction X i hu hne
  have hdv:=congrArg (fun η : Equiv.Perm (Fin 2)=>
    CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge (Y).length b c hbc
      (StationaryTwoWalkSource.endpointIndex e 1) (StationaryTwoWalkSource.endpointIndex f (η 1))
      (edgeLengthCast hl.symm a.val)) hd
  let hU : setLengths (Y).length b c (n+1) (k+1)=up:=by
    change setLengths (setLengths X.length b c n k) b c (n+1) (k+1)=setLengths X.length b c (n+1) (k+1)
    funext j
    simp only [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength]
    split_ifs <;> rfl
  have href:=TwoWalk.cleanOldEdge_lengthCast X.length (Y).length b c hbc
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) hl.symm hU.symm a.val
  have hc : edgeLengthCast hw (distinctWriteOldEdge Y i hY π a).val=
      edgeLengthCast hU.symm (T (.inl a)).val:=hh.trans (hdv.trans href.symm)
  apply Subtype.ext
  change (cleanEdgeRawEqEquiv r up (distinctReadWritePrimitiveRawEq X i hu hne)
    (cleanEdgeLengthCast r (distinctReadWritePrimitiveLengthEq X i hu hne) (Z).raw
      (distinctWriteOldEdge Y i hY π a))).val=_
  exact (cleanEdgeRawEqEquiv_val r up (distinctReadWritePrimitiveRawEq X i hu hne) _).trans
    ((cleanEdgeLengthCast_val r (distinctReadWritePrimitiveLengthEq X i hu hne) (Z).raw _).trans
      (edgeCast_cancel hw hU.symm _ _ hc))

/-- The actual independent-letter writer of the actual reader returns
the original complete labeled state. -/
theorem distinctWrite_read : distinctWrite Y i hY π=X:=by
  apply Eq.trans ?_ (distinctReadRebuiltState_eq X i hu hne)
  apply eq_of_length_raw_labels Z (distinctReadRebuiltState X i hu hne)
    (distinctReadWritePrimitiveLengthEq X i hu hne) (distinctReadWritePrimitiveRawEq X i hu hne)
  apply Subtype.ext
  apply Equiv.ext
  intro z
  obtain ⟨a,haq⟩:=Quotient.exists_rep ((C) z)
  have hz : z=Quotient.mk _ (T (.inl a)):=
    (C).injective (haq.symm.trans (TwoWalk.cleanPendantStrandEquiv_old r α X.length b c hbc
      e f side π P hP anchor ha hs a).symm)
  subst z
  have hcell:=distinctReadWritePrimitiveCleanEquiv_old X i hu hne a
  have hq:=congrArg (Quotient.mk (cleanStrandSetoid r α up Q)) hcell
  have hval:=congrArg (cleanRunLabelsRawEqEquiv r α up (distinctReadWritePrimitiveRawEq X i hu hne) N
    (cleanRunLabelsLengthCastEquiv r α (distinctReadWritePrimitiveLengthEq X i hu hne) (Z).raw N (Z).labels)).val hq
  have hev:=(cleanRunLabelsRawEq_clean_apply r α up (distinctReadWritePrimitiveRawEq X i hu hne)
    (cleanRunLabelsLengthCastEquiv r α (distinctReadWritePrimitiveLengthEq X i hu hne) (Z).raw N (Z).labels)
      (cleanEdgeLengthCast r (distinctReadWritePrimitiveLengthEq X i hu hne) (Z).raw
        (distinctWriteOldEdge Y i hY π a))).trans
          (cleanRunLabelsLengthCast_clean_apply r α (distinctReadWritePrimitiveLengthEq X i hu hne)
            (Z).raw (Z).labels (distinctWriteOldEdge Y i hY π a))
  have hR:=TwoWalk.cleanPendantRunLabelsEquiv_apply r α X.length b c hbc e f side π P hP anchor ha hs
    (distinctReadLabels X i hu hne) (Quotient.mk _ (T (.inl a)))
  have hRC:=congrArg (distinctReadLabels X i hu hne).val
    (TwoWalk.cleanPendantStrandEquiv_old r α X.length b c hbc e f side π P hP anchor ha hs a)
  exact hval.symm.trans (hev.trans ((distinctWriteOldEdge_label Y i hY π a).trans (hRC.symm.trans hR.symm)))
end Reassembly
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `distinct_unit_equiv` -/

section

/-! The genuine distinct-copy clean unit equivalence. The sole independent
letter is the original two-port permutation; every chart and lower state
is computed from original raw data and all oriented strand labels. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

noncomputable def distinctUnitEquiv (i : Fin N) :
    (Equiv.Perm (Fin 2)×{X : RawCleanUnitState r α N // X.DistinctAt i})≃
      {Y : RawCleanUnitState r α N // Y.DistinctAt i ∧ 0< Y.units i} where
  toFun z:=⟨distinctWrite z.2.val i z.2.property z.1,
    distinctWrite_distinct z.2.val i z.2.property z.1,
    distinctWrite_positive z.2.val i z.2.property z.1⟩
  invFun z:=(distinctReadLetter z.val i,
    ⟨distinctRead z.val i z.property.2 z.property.1,
      distinctRead_distinct z.val i z.property.2 z.property.1⟩)
  left_inv:=by
    rintro ⟨π,⟨X,hne⟩⟩
    apply Prod.ext
    · exact distinctReadLetter_write X i hne π
    · exact Subtype.ext (distinctRead_write X i hne π)
  right_inv:=by
    rintro ⟨Y,hne,hu⟩
    exact Subtype.ext (distinctWrite_read Y i hu hne)

@[simp] theorem distinctUnitEquiv_units (i : Fin N) (π : Equiv.Perm (Fin 2))
    (X : {X : RawCleanUnitState r α N // X.DistinctAt i}) (j : Fin N) :
    ((distinctUnitEquiv i) (π,X)).val.units j=X.val.units j+(if i=j then 1 else 0):=
  distinctWrite_units X.val i X.property π j

@[simp] theorem distinctUnitEquiv_apply (i : Fin N) (π : Equiv.Perm (Fin 2))
    (X : {X : RawCleanUnitState r α N // X.DistinctAt i}) :
    ((distinctUnitEquiv i) (π,X)).val=distinctWrite X.val i X.property π:=rfl
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
