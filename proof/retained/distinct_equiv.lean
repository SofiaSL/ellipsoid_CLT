import proof.retained.open_geometry
import proof.retained.open_unit
import graph.multi.walk.clean.edge_cast_algebra
import graph.multi.walk.two.walk_clean_end_guards
import graph.multi.walk.two.walk_clean
import graph.multi.walk.two.walk
import graph.multi.walk.clean.active_pair
import graph.multi.walk.clean.distinct
import graph.multi.walk.clean.open_outward_rebuild
import graph.multi.walk.two.walk_clean_pendant_mate
import graph.multi.walk.clean.stopped_last

/-! The distinct-copy writer chart is computed solely from the actual
ALL-labeled last cell and its mate. Every lower presentation is the
literal full retained-source equivalence, with all labels transported. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left
  setLengths_right setLengths_restore cleanSelectedOriginalEdge
  cleanSelectedOriginalEdge_zero cleanSelectedOriginalEdge_one)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : actualProtectedCleanState r α N) (i : Fin N)

noncomputable def distinctSource : I:=(X.last i).val.1
noncomputable def distinctTarget : I:=(X.mate i).val.1
noncomputable def distinctSourceEdge : Fin (X.length (distinctSource X i)):=(X.last i).val.2
noncomputable def distinctTargetEdge : Fin (X.length (distinctTarget X i)):=(X.mate i).val.2
noncomputable def distinctBaseLength : I→ℕ:=setLengths X.length
  (distinctSource X i) (distinctTarget X i)
  (X.length (distinctSource X i)) (X.length (distinctTarget X i))

theorem distinctBaseLength_eq : distinctBaseLength X i=X.length:=setLengths_restore _ _ _

theorem distinctCopies_ne (hne : X.DistinctAt i) : distinctSource X i≠distinctTarget X i:=
  (X.distinctAt_iff i).mp hne

noncomputable def distinctLengthRaw : RawPairing r (distinctBaseLength X i):=
  rawLengthCast r (distinctBaseLength_eq X i).symm X.raw
noncomputable def distinctLengthLabels : CleanRunLabels r α (distinctBaseLength X i)
    (distinctLengthRaw X i) N:=
  cleanRunLabelsLengthCastEquiv r α (distinctBaseLength_eq X i).symm X.raw N X.labels

variable (hne : X.DistinctAt i)
noncomputable def distinctStationaryRaw :
    StationaryTwoWalkSource.RawPairing
      (TwoWalk.retainedDegree r X.length (distinctSource X i) (distinctTarget X i))
      (X.length (distinctSource X i)) (X.length (distinctTarget X i)):=
  (TwoWalk.rawPairingEquiv r X.length (distinctSource X i) (distinctTarget X i)
    (distinctCopies_ne X i hne) _ _).symm (distinctLengthRaw X i)

noncomputable def distinctBaseRaw : RawPairing r (distinctBaseLength X i):=
  TwoWalk.rawPairingEquiv r X.length (distinctSource X i) (distinctTarget X i)
    (distinctCopies_ne X i hne) _ _ (distinctStationaryRaw X i hne)

theorem distinctBaseRaw_eq : distinctBaseRaw X i hne=distinctLengthRaw X i:=
  Equiv.apply_symm_apply _ _

noncomputable def distinctBaseLabels : CleanRunLabels r α (distinctBaseLength X i)
    (distinctBaseRaw X i hne) N:=
  cleanRunLabelsRawEqEquiv r α (distinctBaseLength X i)
    (distinctBaseRaw_eq X i hne).symm N (distinctLengthLabels X i)
noncomputable def distinctBaseLast : CleanEdge r (distinctBaseLength X i) (distinctBaseRaw X i hne):=
  cleanActiveLast r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
    (distinctBaseLabels X i hne) i
noncomputable def distinctBaseAnchor (j : Fin 2) :
    CleanEdge r (distinctBaseLength X i) (distinctBaseRaw X i hne):=
  cleanActiveAnchor r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
    (distinctBaseLabels X i hne) i j
noncomputable def distinctBaseSide (j : Fin 2) : Fin 2:=
  cleanActiveSide r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
    (distinctBaseLabels X i hne) i j

theorem distinctBaseLast_eq : distinctBaseLast X i hne=
    cleanEdgeRawEqEquiv r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm
      (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw (X.last i)):=by
  unfold distinctBaseLast distinctBaseLabels
  rw [cleanActiveLast_rawEq]
  congr 1
  exact cleanActiveLast_lengthCast r α (distinctBaseLength_eq X i).symm X.raw X.labels i

theorem distinctBaseLast_val : (distinctBaseLast X i hne).val=
    cleanSelectedOriginalEdge X.length (distinctSource X i) (distinctTarget X i)
      (distinctCopies_ne X i hne) (distinctSourceEdge X i) (distinctTargetEdge X i) 0:=by
  have hv:=congrArg Subtype.val (distinctBaseLast_eq X i hne)
  have hr:=cleanEdgeRawEqEquiv_val r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm
    (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw (X.last i))
  have hl:=cleanEdgeLengthCast_val r (distinctBaseLength_eq X i).symm X.raw (X.last i)
  apply (hv.trans (hr.trans hl)).trans
  rw [cleanSelectedOriginalEdge_zero]
  exact congrArg (Sigma.mk (distinctSource X i)) (Fin.ext rfl)

theorem distinctBaseMate_val :
    (cleanMate r (distinctBaseLength X i) (distinctBaseRaw X i hne)
      (distinctBaseLast X i hne)).val=
    cleanSelectedOriginalEdge X.length (distinctSource X i) (distinctTarget X i)
      (distinctCopies_ne X i hne) (distinctSourceEdge X i) (distinctTargetEdge X i) 1:=by
  have h0:=congrArg (cleanMate r (distinctBaseLength X i) (distinctBaseRaw X i hne))
    (distinctBaseLast_eq X i hne)
  have h1:=cleanEdgeRawEqEquiv_mate r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm
    (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw (X.last i))
  have h2:=congrArg (cleanEdgeRawEqEquiv r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm)
    (cleanEdgeLengthCast_mate r (distinctBaseLength_eq X i).symm X.raw (X.last i))
  have hv:=congrArg Subtype.val (h0.trans (h1.trans h2))
  have hr:=cleanEdgeRawEqEquiv_val r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm
    (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw (X.mate i))
  have hl:=cleanEdgeLengthCast_val r (distinctBaseLength_eq X i).symm X.raw (X.mate i)
  apply (hv.trans (hr.trans hl)).trans
  rw [cleanSelectedOriginalEdge_one]
  exact congrArg (Sigma.mk (distinctTarget X i)) (Fin.ext rfl)

theorem distinctBaseAnchor_val (j : Fin 2) : (distinctBaseAnchor X i hne j).val=
    cleanSelectedOriginalEdge X.length (distinctSource X i) (distinctTarget X i)
      (distinctCopies_ne X i hne) (distinctSourceEdge X i) (distinctTargetEdge X i) j:=by
  fin_cases j
  · exact distinctBaseLast_val X i hne
  · exact distinctBaseMate_val X i hne

theorem distinctBaseSide_primary : distinctBaseSide X i hne=
    TwoWalk.primarySide (cleanCellData r (distinctBaseLength X i) (distinctBaseRaw X i hne)
      (distinctBaseLast X i hne)).2:=rfl

theorem distinctBase_crossMates :
    StationaryTwoWalkSource.CrossMates
      (TwoWalk.retainedDegree r X.length (distinctSource X i) (distinctTarget X i))
      (distinctSourceEdge X i) (distinctTargetEdge X i) (distinctBaseSide X i hne)
      (distinctStationaryRaw X i hne):=by
  have h:=TwoWalk.crossMates_of_cleanCell r X.length (distinctSource X i) (distinctTarget X i)
    (distinctCopies_ne X i hne) (distinctSourceEdge X i) (distinctTargetEdge X i)
    (distinctBaseRaw X i hne) (distinctBaseLast X i hne)
    (distinctBaseLast_val X i hne) (distinctBaseMate_val X i hne)
  have hh : StationaryTwoWalkSource.CrossMates
      (TwoWalk.retainedDegree r X.length (distinctSource X i) (distinctTarget X i))
      (distinctSourceEdge X i) (distinctTargetEdge X i) (distinctBaseSide X i hne)
      ((TwoWalk.rawPairingEquiv r X.length (distinctSource X i) (distinctTarget X i)
        (distinctCopies_ne X i hne) _ _).symm (distinctBaseRaw X i hne)):=h
  simpa only [distinctBaseRaw,Equiv.symm_apply_apply] using hh

theorem distinctBaseAnchor_label (j : Fin 2) :
    (distinctBaseLabels X i hne).val (Quotient.mk _ (distinctBaseAnchor X i hne j))=(i,j):=by
  rw [show Quotient.mk _ (distinctBaseAnchor X i hne j)=
    cleanLabeledStrand r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
      (distinctBaseLabels X i hne) i j from
    cleanActiveAnchor_class r α _ _ _ i j]
  exact (distinctBaseLabels X i hne).val.apply_symm_apply _

theorem distinctBaseAnchor_stopped (j : Fin 2)
    (d : CleanEdge r (distinctBaseLength X i) (distinctBaseRaw X i hne)) :
    ¬(CleanGoodEnd r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
        (distinctBaseAnchor X i hne j,distinctBaseSide X i hne j) ∧
      gramChronologicalNeighbor (distinctBaseLength X i) (distinctBaseAnchor X i hne j).val
        (distinctBaseSide X i hne j)=some d.val):=by
  rintro ⟨hG,hn⟩
  exact cleanActiveAnchor_no_enabled r α _ _ _ i j d hG hn

theorem distinctBase_rows : NoSingletonOutsideProtected r α (distinctBaseLength X i) (distinctBaseRaw X i hne):=by
  apply (noSingletonOutsideProtected_rawEq_iff r α _ (distinctBaseRaw_eq X i hne).symm).mpr
  exact (noSingletonOutsideProtected_lengthCast_iff r α (distinctBaseLength_eq X i).symm X.raw).mpr X.rows

theorem distinctBase_units (j : Fin N) :
    cleanRunUnits r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
      (distinctBaseLabels X i hne) j=X.units j:=by
  rw [distinctBaseLabels,cleanRunUnits_rawEq]
  exact cleanRunUnits_lengthCast r α (distinctBaseLength_eq X i).symm X.raw X.labels j

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The actual distinct-copy unit writer. Its only independent datum is
one two-port permutation. The actual chart, full labels, row domain,
last and penultimate all come from the input word. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Writer
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hne : X.DistinctAt i)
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

noncomputable def distinctWrite : actualProtectedCleanState r α N where
  length:=distinctWriteLength X i
  raw:=distinctWriteRaw X i hne π
  labels:=distinctWriteLabels X i hne π
  rows:=(DistinctTransport.rawInsert_domain_iff r α X.length b c hbc e f side π P hP).mpr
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

private theorem multi_walk_clean_distinct_writer_distinctWrite_old_anchor_class :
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
    (multi_walk_clean_distinct_writer_distinctWrite_old_anchor_class X i hne π)).trans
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
      (multi_walk_clean_distinct_writer_distinctWrite_old_anchor_class X i hne π).symm)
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
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Every oriented run label retains its two actual copy endpoints;
only the chosen component's excess-cell unit changes. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open InitialWrapHermite
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hne : X.DistinctAt i)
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
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The actual output last pair recovers the complete original copy
length function, including every unselected source copy. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical.TwoWalk
  (setLengths setLengths_left setLengths_right setLengths_other)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hne : X.DistinctAt i)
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
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The reverse distinct-copy chart restricts the actual last pair and
computes both lower incidences from the actual retained penultimate.
No lower chart, address, state, or inverse is supplied to this reader. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths cleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
local notation "A" => X.last i
local notation "b" => cleanCutSource r X.length X.raw A
local notation "c" => cleanCutTarget r X.length X.raw A
local notation "n" => cleanCutSourceLength r X.length X.raw A
local notation "k" => cleanCutTargetLength r X.length X.raw A
local notation "low" => cleanCutLowerLength r X.length X.raw A
local notation "up" => cleanCutUpperLength r X.length X.raw A
theorem distinctReadCopies_ne (h : X.DistinctAt i) :
    cleanCutSource r X.length X.raw (X.last i)≠cleanCutTarget r X.length X.raw (X.last i):=
  (X.distinctAt_iff i).mp h
local notation "hbc" => distinctReadCopies_ne X i hne
local notation "P₋" => cleanActiveDistinctErasedRaw r α X.length X.raw X.labels i hu hbc
local notation "D" => cleanActiveDistinctLowerAnchor r α X.length X.raw X.labels i hu hbc

noncomputable def distinctReadSourceEdge : Fin n:=
  Classical.choose (cleanActiveDistinct_lower_boundary r α X.length X.raw X.labels i hu hbc)
noncomputable def distinctReadTargetEdge : Fin k:=
  Classical.choose (Classical.choose_spec
    (cleanActiveDistinct_lower_boundary r α X.length X.raw X.labels i hu hbc))

local notation "e" => distinctReadSourceEdge X i hu hne
local notation "f" => distinctReadTargetEdge X i hu hne
noncomputable def distinctReadSide : Fin 2→ Fin 2:=TwoWalk.primarySide (cleanCellData r X.length X.raw A).2
noncomputable def distinctReadLetter : Equiv.Perm (Fin 2):=(cleanCellData r X.length X.raw A).1
local notation "side" => distinctReadSide X i
local notation "π" => distinctReadLetter X i

private theorem multi_walk_clean_distinct_reader_chart_distinctRead_boundary_spec :
    (D).val=cleanSelectedOriginalEdge X.length b c hbc e f 0 ∧
    (cleanMate r low P₋ D).val=cleanSelectedOriginalEdge X.length b c hbc e f 1 ∧
    cleanCutSourcePivot r X.length X.raw A=StationaryTwoWalkSource.endpointIndex e (side 0) ∧
    cleanCutTargetPivot r X.length X.raw A=StationaryTwoWalkSource.endpointIndex f (side 1) ∧
    StationaryTwoWalkSource.CrossMates (TwoWalk.retainedDegree r X.length b c) e f side
      ((TwoWalk.rawPairingEquiv r X.length b c hbc n k).symm P₋):=
  Classical.choose_spec (Classical.choose_spec
    (cleanActiveDistinct_lower_boundary r α X.length X.raw X.labels i hu hbc))

noncomputable def distinctReadStationaryRaw :
    StationaryTwoWalkSource.RawPairing (TwoWalk.retainedDegree r X.length b c) n k:=
  (TwoWalk.rawPairingEquiv r X.length b c hbc n k).symm P₋
noncomputable def distinctReadBaseRaw : RawPairing r low:=
  TwoWalk.rawPairingEquiv r X.length b c hbc n k (distinctReadStationaryRaw X i hu hne)

theorem distinctReadBaseRaw_eq : distinctReadBaseRaw X i hu hne=P₋:=Equiv.apply_symm_apply _ _

noncomputable def distinctReadAnchor (j : Fin 2) : CleanEdge r low (distinctReadBaseRaw X i hu hne):=
  if j=0 then cleanEdgeRawEqEquiv r low (distinctReadBaseRaw_eq X i hu hne).symm D
  else cleanMate r low (distinctReadBaseRaw X i hu hne)
    (cleanEdgeRawEqEquiv r low (distinctReadBaseRaw_eq X i hu hne).symm D)

theorem distinctReadAnchor_val (j : Fin 2) :
    (distinctReadAnchor X i hu hne j).val=cleanSelectedOriginalEdge X.length b c hbc e f j:=by
  fin_cases j
  · change (cleanEdgeRawEqEquiv r low (distinctReadBaseRaw_eq X i hu hne).symm D).val=_
    exact (cleanEdgeRawEqEquiv_val r low (distinctReadBaseRaw_eq X i hu hne).symm D).trans
      (multi_walk_clean_distinct_reader_chart_distinctRead_boundary_spec X i hu hne).1
  · change (cleanMate r low (distinctReadBaseRaw X i hu hne)
      (cleanEdgeRawEqEquiv r low (distinctReadBaseRaw_eq X i hu hne).symm D)).val=_
    have hm:=congrArg Subtype.val
      (cleanEdgeRawEqEquiv_mate r low (distinctReadBaseRaw_eq X i hu hne).symm D)
    exact hm.trans ((cleanEdgeRawEqEquiv_val r low (distinctReadBaseRaw_eq X i hu hne).symm
      (cleanMate r low P₋ D)).trans (multi_walk_clean_distinct_reader_chart_distinctRead_boundary_spec X i hu hne).2.1)

theorem distinctRead_crossMates :
    StationaryTwoWalkSource.CrossMates (TwoWalk.retainedDegree r X.length b c) e f side
      (distinctReadStationaryRaw X i hu hne):=
  (multi_walk_clean_distinct_reader_chart_distinctRead_boundary_spec X i hu hne).2.2.2.2

theorem distinctRead_sourcePivot : cleanCutSourcePivot r X.length X.raw A=
    StationaryTwoWalkSource.endpointIndex e (side 0):=
  (multi_walk_clean_distinct_reader_chart_distinctRead_boundary_spec X i hu hne).2.2.1

theorem distinctRead_targetPivot : cleanCutTargetPivot r X.length X.raw A=
    StationaryTwoWalkSource.endpointIndex f (side 1):=
  (multi_walk_clean_distinct_reader_chart_distinctRead_boundary_spec X i hu hne).2.2.2.1

noncomputable def distinctReadRebuiltRaw : RawPairing r up:=
  TwoWalk.rawInsert r X.length b c hbc
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (distinctReadBaseRaw X i hu hne)

theorem distinctReadRebuiltRaw_eq : distinctReadRebuiltRaw X i hu hne=
    cleanCutNormalizedRaw r X.length X.raw A:=by
  have hbuild:=cleanActiveDistinctErasedRaw_rebuild r α X.length X.raw X.labels i hu hbc
  have hnorm : rawLengthCast r (cleanCutUpperLength_eq r X.length X.raw A)
      (cleanCutNormalizedRaw r X.length X.raw A)=X.raw:=
    rawLengthCast_inverse r (cleanCutUpperLength_eq r X.length X.raw A) X.raw
  apply (rawLengthCast r (cleanCutUpperLength_eq r X.length X.raw A)).injective
  rw [hnorm]
  change rawLengthCast r (cleanCutUpperLength_eq r X.length X.raw A)
    (TwoWalk.rawInsert r X.length b c hbc
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (distinctReadBaseRaw X i hu hne))=X.raw
  rw [distinctReadBaseRaw_eq,←distinctRead_sourcePivot,←distinctRead_targetPivot]
  exact hbuild

noncomputable def distinctReadCarrier : CleanEdge r low (distinctReadBaseRaw X i hu hne)⊕Fin 2≃
    CleanEdge r up (cleanCutNormalizedRaw r X.length X.raw A):=
  (TwoWalk.cleanEdgeCarrierEquiv r X.length b c hbc
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (distinctReadBaseRaw X i hu hne)).trans
      (cleanEdgeRawEqEquiv r up (distinctReadRebuiltRaw_eq X i hu hne))

theorem distinctReadCarrier_fresh_zero : distinctReadCarrier X i hu hne (.inr 0)=
    cleanEdgeLengthCast r (cleanCutUpperLength_eq r X.length X.raw A).symm X.raw A:=by
  apply Subtype.ext
  have hv:=cleanEdgeRawEqEquiv_val r up (distinctReadRebuiltRaw_eq X i hu hne)
    (TwoWalk.cleanEdgeCarrierEquiv r X.length b c hbc
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π
      (distinctReadBaseRaw X i hu hne) (.inr 0))
  apply hv.trans
  change (CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanFreshEdge X.length b c hbc
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) 0)=_
  rw [←distinctRead_sourcePivot,←distinctRead_targetPivot]
  exact congrArg (Sigma.mk b) (Fin.ext rfl)

theorem distinctReadCarrier_mate (z : CleanEdge r low (distinctReadBaseRaw X i hu hne)⊕Fin 2) :
    cleanMate r up (cleanCutNormalizedRaw r X.length X.raw A) (distinctReadCarrier X i hu hne z)=
      distinctReadCarrier X i hu hne (Sum.elim
        (fun d=>Sum.inl (cleanMate r low (distinctReadBaseRaw X i hu hne) d))
        (fun j=>Sum.inr j.rev) z):=by
  let E:=TwoWalk.cleanEdgeCarrierEquiv r X.length b c hbc
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (distinctReadBaseRaw X i hu hne)
  have ht:=cleanEdgeRawEqEquiv_mate r up (distinctReadRebuiltRaw_eq X i hu hne) (E z)
  cases z with
  | inl d=>
    exact ht.trans (congrArg (cleanEdgeRawEqEquiv r up (distinctReadRebuiltRaw_eq X i hu hne))
      (TwoWalk.cleanEdgeCarrier_mate_old r X.length b c hbc
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (distinctReadBaseRaw X i hu hne) d))
  | inr j=>
    exact ht.trans (congrArg (cleanEdgeRawEqEquiv r up (distinctReadRebuiltRaw_eq X i hu hne))
      (TwoWalk.cleanEdgeCarrier_mate_fresh r X.length b c hbc
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (distinctReadBaseRaw X i hu hne) j))

theorem distinctReadCarrier_fresh_anchor (j : Fin 2) : distinctReadCarrier X i hu hne (.inr j)=
    cleanEdgeLengthCast r (cleanCutUpperLength_eq r X.length X.raw A).symm X.raw (X.anchor i j):=by
  fin_cases j
  · exact distinctReadCarrier_fresh_zero X i hu hne
  · have hm:=distinctReadCarrier_mate X i hu hne (.inr 0)
    have hf:=congrArg (cleanMate r up (cleanCutNormalizedRaw r X.length X.raw A))
      (distinctReadCarrier_fresh_zero X i hu hne)
    exact hm.symm.trans (hf.trans
      (cleanEdgeLengthCast_mate r (cleanCutUpperLength_eq r X.length X.raw A).symm X.raw A))

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The actual fresh Last/mate pair recovers the original two insertion
cuts. This includes both terminal gaps, with no endpoint-side choice. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hne : X.DistinctAt i)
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
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Lower stopping and physical-row closure are derived from the
actual upper state before constructing any component or label map. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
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

theorem distinctRead_rows : NoSingletonOutsideProtected r α low P₀:=by
  have hU : NoSingletonOutsideProtected r α up U:=
    (noSingletonOutsideProtected_lengthCast_iff r α (cleanCutUpperLength_eq r X.length X.raw A).symm X.raw).mpr X.rows
  have hQ : NoSingletonOutsideProtected r α up Q:=
    (noSingletonOutsideProtected_rawEq_iff r α up (distinctReadRebuiltRaw_eq X i hu hne)).mp hU
  exact (DistinctTransport.rawInsert_domain_iff r α X.length b c hbc e f side π P
    (distinctRead_crossMates X i hu hne)).mp hQ
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The reverse reader pulls back EVERY oriented component label along
the proved actual class map. Actual stopping makes its lower selected
cell the computed last; no lower labeled state is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open InitialWrapHermite
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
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

private theorem multi_walk_clean_distinct_reader_labels_distinctReadUpperLabels_fresh (j : Fin 2) :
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
  exact hc.symm.trans (hev.symm.trans (heq.trans (multi_walk_clean_distinct_reader_labels_distinctReadUpperLabels_fresh X i hu hne j)))

noncomputable def distinctRead : actualProtectedCleanState r α N where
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

private theorem multi_walk_clean_distinct_reader_labels_distinctReadUpperLabels_units (j : Fin N) :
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
  exact hp.symm.trans (heq.trans (multi_walk_clean_distinct_reader_labels_distinctReadUpperLabels_units X i hu hne j))
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Reading an actual distinct-copy written unit recovers every original
lower mate. The retained layout determines it independently of the new
endpoint and port permutations. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section LeftRaw
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hne : X.DistinctAt i)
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
local notation "A" => actualProtectedCleanState.last W i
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

private theorem multi_walk_clean_distinct_left_inverse_raw_leftRawLowerLength : cleanCutLowerLength r (W).length (W).raw A=distinctBaseLength X i:=
  (hL).trans (hC).symm
local notation "hLow" => multi_walk_clean_distinct_left_inverse_raw_leftRawLowerLength X i hne π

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
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Actual original coordinates evaluate the intrinsic writer. All
coordinates below are witnessed by the genuine computed last/mate;
no chart is retained in the state or independent code. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_restore)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : actualProtectedCleanState r α N) (i : Fin N)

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
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Every retained original clean cell keeps its complete oriented
strand label under the actual computed distinct-copy writer. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open InitialWrapHermite
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Retained
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hne : X.DistinctAt i)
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

private theorem multi_walk_clean_distinct_writer_retained_labels_baseLabels_edge (a : CleanEdge r X.length X.raw) :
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
          (multi_walk_clean_distinct_writer_retained_labels_baseLabels_edge X i hne a))
end Retained

private theorem multi_walk_clean_distinct_writer_retained_labels_oldOriginalEdge_of_edges (X : actualProtectedCleanState r α N) (i : Fin N)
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
theorem distinctWriteOldEdge_of_edges (X : actualProtectedCleanState r α N) (i : Fin N)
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
  exact hv.trans (multi_walk_clean_distinct_writer_retained_labels_oldOriginalEdge_of_edges X i hne b c hbc e f ha hb a.val)
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The actual reader's retained old-cell map preserves every original
oriented label. It is computed from the genuine complete raw rebuild. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

section ReaderOld
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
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
  have hl:=RawCleanUnitState.length_cast_any_clean_apply r α (hO).symm X.raw X.labels
    (cleanEdgeRawEqEquiv r up (distinctReadRebuiltRaw_eq X i hu hne) ((C) (.inl a)))
  have hp:=TwoWalk.cleanPendantRunLabelsEquiv_apply r α X.length b c hbc e f side π P hP anchor ha hs
    (distinctReadLabels X i hu hne) (Quotient.mk _ ((C) (.inl a)))
  have hc:=TwoWalk.cleanPendantStrandEquiv_old r α X.length b c hbc e f side π P hP anchor ha hs a
  have hf:=congrArg (fun D : CleanRunLabels r α up Q N=>D.val (Quotient.mk _ ((C) (.inl a))))
    (distinctReadLabels_forward X i hu hne)
  exact (he.trans hl).symm.trans (hf.symm.trans (hp.trans (congrArg (distinctReadLabels X i hu hne).val hc)))
end ReaderOld
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The actual distinct-copy reader undoes its writer on the entire
original state, including every oriented strand label. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section LeftInverse
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hne : X.DistinctAt i)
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
local notation "A" => actualProtectedCleanState.last W i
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

private theorem multi_walk_clean_distinct_left_inverse_readWrittenLowerLength : (Z).length=distinctBaseLength X i:=(hL).trans (hC).symm
local notation "hLow" => multi_walk_clean_distinct_left_inverse_readWrittenLowerLength X i hne π

private theorem multi_walk_clean_distinct_left_inverse_readWrittenBaseRaw : rawLengthCast r hL Q₀=X.raw:=hr
local notation "hRaw" => multi_walk_clean_distinct_left_inverse_readWrittenBaseRaw X i hne π

noncomputable def readWrittenDistinctCleanEquiv : CleanEdge r (Z).length (Z).raw≃CleanEdge r X.length X.raw:=
  (cleanEdgeLengthCast r hL Q₀).trans (cleanEdgeRawEqEquiv r X.length hRaw)
local notation "E" => readWrittenDistinctCleanEquiv X i hne π

private theorem multi_walk_clean_distinct_left_inverse_readWrittenDistinctClean_normalized_val (a : CleanEdge r (Z).length (Z).raw) :
    edgeLengthCast (hC).symm ((E) a).val=edgeLengthCast hLow a.val:=by
  have he : ((E) a).val=edgeLengthCast hL a.val:=
    (cleanEdgeRawEqEquiv_val r X.length hRaw (cleanEdgeLengthCast r hL Q₀ a)).trans
      (cleanEdgeLengthCast_val r hL Q₀ a)
  exact (congrArg (edgeLengthCast (hC).symm) he).trans (edgeLengthCast_trans hL (hC).symm a.val)

private theorem multi_walk_clean_distinct_left_inverse_readWrittenDistinct_oldImage (a : CleanEdge r (Z).length (Z).raw) :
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
    (multi_walk_clean_distinct_left_inverse_readWrittenDistinctClean_normalized_val X i hne π a)
  exact hread.trans (hnat.trans (hb.symm.trans hw.symm))

private theorem multi_walk_clean_distinct_left_inverse_readWrittenDistinct_label (a : CleanEdge r (Z).length (Z).raw) :
    (Z).labels.val (Quotient.mk _ a)=X.labels.val (Quotient.mk _ ((E) a)):=
  (distinctReadOldEdge_label W i positive different a).symm.trans
    ((congrArg (fun d : CleanEdge r (W).length (W).raw=>(W).labels.val (Quotient.mk _ d))
      (multi_walk_clean_distinct_left_inverse_readWrittenDistinct_oldImage X i hne π a)).trans (distinctWriteOldEdge_label X i hne π ((E) a)))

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
        (multi_walk_clean_distinct_left_inverse_readWrittenDistinct_label X i hne π a₀))
end LeftInverse
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The actual lower reader and the independent recovered port letter
reassemble the complete original raw word. Selected lengths are genuine
computed equalities; no lower word or inverse is a premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left
  setLengths_right setLengths_restore cleanSelectedOriginalEdge_zero cleanSelectedOriginalEdge_one)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

omit [Fintype I] in
private theorem multi_walk_clean_distinct_raw_reassembly_selectedRestore (l : I→ℕ) (b c : I) (n k : ℕ)
    (hn : l b=n) (hk : l c=k) : setLengths l b c n k=l:=by
  subst n
  subst k
  exact setLengths_restore l b c

private theorem multi_walk_clean_distinct_raw_reassembly_writerLength_of_chart (X : actualProtectedCleanState r α N) (i : Fin N)
    (b c : I) (n k : ℕ) (hn : X.length b=n) (hk : X.length c=k) (e : Fin n) (f : Fin k)
    (ha : (X.last i).val=Sigma.mk b (Fin.cast hn.symm e))
    (hb : (X.mate i).val=Sigma.mk c (Fin.cast hk.symm f)) :
    distinctWriteLength X i=setLengths X.length b c (n+1) (k+1):=by
  subst n
  subst k
  exact distinctWriteLength_of_edges X i b c e f ha hb

private theorem multi_walk_clean_distinct_raw_reassembly_writerRaw_of_chart (X : actualProtectedCleanState r α N) (i : Fin N)
    (hne : X.DistinctAt i) (π : Equiv.Perm (Fin 2))
    (b c : I) (hbc : b≠c) (n k : ℕ) (hn : X.length b=n) (hk : X.length c=k) (e : Fin n) (f : Fin k)
    (ha : (X.last i).val=Sigma.mk b (Fin.cast hn.symm e))
    (hb : (X.mate i).val=Sigma.mk c (Fin.cast hk.symm f)) :
    rawLengthCast r (multi_walk_clean_distinct_raw_reassembly_writerLength_of_chart X i b c n k hn hk e f ha hb) (distinctWriteRaw X i hne π)=
      TwoWalk.rawInsert r X.length b c hbc (StationaryTwoWalkSource.endpointIndex e 1)
        (StationaryTwoWalkSource.endpointIndex f ((cleanCellData r X.length X.raw (X.last i)).2 1))
        (TwoWalk.primarySide (cleanCellData r X.length X.raw (X.last i)).2) π
        (rawLengthCast r (multi_walk_clean_distinct_raw_reassembly_selectedRestore X.length b c n k hn hk).symm X.raw):=by
  subst n
  subst k
  exact distinctWriteRaw_of_edges X i hne π b c hbc e f ha hb

omit [Fintype I] in
private theorem multi_walk_clean_distinct_raw_reassembly_setLengths_overwrite (l : I→ℕ) (b c : I) (n k a d : ℕ) :
    setLengths (setLengths l b c n k) b c a d=setLengths l b c a d:=by
  funext j
  simp only [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength]
  split_ifs <;> rfl

section Reassembly
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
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

private theorem multi_walk_clean_distinct_raw_reassembly_read_source_length : (Y).length b=n:=setLengths_left X.length b c hbc n k
private theorem multi_walk_clean_distinct_raw_reassembly_read_target_length : (Y).length c=k:=setLengths_right X.length b c n k

private theorem multi_walk_clean_distinct_raw_reassembly_read_last_chart : ((Y).last i).val=Sigma.mk b
    (Fin.cast (multi_walk_clean_distinct_raw_reassembly_read_source_length X i hu hne).symm e):=
  (congrArg Subtype.val (distinctRead_last X i hu hne)).trans
    ((distinctReadAnchor_val X i hu hne 0).trans (cleanSelectedOriginalEdge_zero X.length b c hbc e f))
private theorem multi_walk_clean_distinct_raw_reassembly_read_mate_chart : ((Y).mate i).val=Sigma.mk c
    (Fin.cast (multi_walk_clean_distinct_raw_reassembly_read_target_length X i hu hne).symm f):=
  (congrArg Subtype.val (distinctRead_mate X i hu hne)).trans
    ((distinctReadAnchor_val X i hu hne 1).trans (cleanSelectedOriginalEdge_one X.length b c hbc e f))

theorem distinctReadWriteLengthEq : distinctWriteLength (Y) i=X.length:=
  (multi_walk_clean_distinct_raw_reassembly_writerLength_of_chart (Y) i b c n k (multi_walk_clean_distinct_raw_reassembly_read_source_length X i hu hne) (multi_walk_clean_distinct_raw_reassembly_read_target_length X i hu hne)
    e f (multi_walk_clean_distinct_raw_reassembly_read_last_chart X i hu hne) (multi_walk_clean_distinct_raw_reassembly_read_mate_chart X i hu hne)).trans
      ((multi_walk_clean_distinct_raw_reassembly_setLengths_overwrite X.length b c n k (n+1) (k+1)).trans (cleanCutUpperLength_eq r X.length X.raw A))

/-- The actual recovered lower word, with the one actual recovered
port letter, rebuilds every original colored mate. -/
theorem distinctReadWrite_raw : rawLengthCast r (distinctReadWriteLengthEq X i hu hne)
    (distinctWriteRaw (Y) i hY π)=X.raw:=by
  let hl:=multi_walk_clean_distinct_raw_reassembly_selectedRestore (Y).length b c n k (multi_walk_clean_distinct_raw_reassembly_read_source_length X i hu hne) (multi_walk_clean_distinct_raw_reassembly_read_target_length X i hu hne)
  let hw:=multi_walk_clean_distinct_raw_reassembly_writerLength_of_chart (Y) i b c n k (multi_walk_clean_distinct_raw_reassembly_read_source_length X i hu hne) (multi_walk_clean_distinct_raw_reassembly_read_target_length X i hu hne)
    e f (multi_walk_clean_distinct_raw_reassembly_read_last_chart X i hu hne) (multi_walk_clean_distinct_raw_reassembly_read_mate_chart X i hu hne)
  let hU:=multi_walk_clean_distinct_raw_reassembly_setLengths_overwrite X.length b c n k (n+1) (k+1)
  let hO:=cleanCutUpperLength_eq r X.length X.raw A
  have hn:=TwoWalk.rawInsert_lengthCast r X.length (Y).length b c hbc
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π hl.symm hU.symm (Y).raw
  have hwraw:=multi_walk_clean_distinct_raw_reassembly_writerRaw_of_chart (Y) i hY π b c hbc n k
    (multi_walk_clean_distinct_raw_reassembly_read_source_length X i hu hne) (multi_walk_clean_distinct_raw_reassembly_read_target_length X i hu hne)
    e f (multi_walk_clean_distinct_raw_reassembly_read_last_chart X i hu hne) (multi_walk_clean_distinct_raw_reassembly_read_mate_chart X i hu hne)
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
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! All original strand labels retain their actual two copy endpoints
through the computed lower reader, on the same external Fin N. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open InitialWrapHermite
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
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
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The actual reader primitive reconstructs the original full labeled
state. Every original label is retained, and the row-domain witness is
proof irrelevant. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section Rebuilt
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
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

noncomputable def distinctReadRebuiltState : actualProtectedCleanState r α N where
  length:=up
  raw:=Q
  labels:=(L) (distinctReadLabels X i hu hne)
  rows:=(DistinctTransport.rawInsert_domain_iff r α X.length b c hbc e f side π P hP).mpr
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
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The intrinsic distinct-copy writer and reader are a genuine full
state reassembly, including every oriented component label. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right
  setLengths_restore cleanSelectedOriginalEdge_zero cleanSelectedOriginalEdge_one)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

omit [Fintype I] in
private theorem multi_walk_clean_distinct_state_reassembly_rawCast_injective (r : F→ℕ) {l k : I→ℕ} (h : l=k) :
    Function.Injective (rawLengthCast r h):=by cases h;intro a b he;exact he
omit [Fintype I] in
private theorem multi_walk_clean_distinct_state_reassembly_edgeCast_cancel {l k m : I→ℕ} (h : l=k) (g : m=k)
    (a : Edge l) (b : Edge m) (he : edgeLengthCast h a=edgeLengthCast g b) :
    edgeLengthCast (h.trans g.symm) a=b:=by cases h;cases g;exact he

private theorem multi_walk_clean_distinct_state_reassembly_oldEdge_of_chart (X : actualProtectedCleanState r α N) (i : Fin N)
    (hne : X.DistinctAt i) (π : Equiv.Perm (Fin 2))
    (b c : I) (hbc : b≠c) (n k : ℕ) (hn : X.length b=n) (hk : X.length c=k) (e : Fin n) (f : Fin k)
    (ha : (X.last i).val=Sigma.mk b (Fin.cast hn.symm e))
    (hb : (X.mate i).val=Sigma.mk c (Fin.cast hk.symm f)) (a : CleanEdge r X.length X.raw) :
    ∃hw : distinctWriteLength X i=setLengths X.length b c (n+1) (k+1),
      edgeLengthCast hw (distinctWriteOldEdge X i hne π a).val=
        CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge X.length b c hbc
          (StationaryTwoWalkSource.endpointIndex e 1)
          (StationaryTwoWalkSource.endpointIndex f ((cleanCellData r X.length X.raw (X.last i)).2 1))
          (edgeLengthCast (multi_walk_clean_distinct_raw_reassembly_selectedRestore X.length b c n k hn hk).symm a.val):=by
  subst n
  subst k
  exact ⟨distinctWriteLength_of_edges X i b c e f ha hb,
    distinctWriteOldEdge_of_edges X i hne π b c hbc e f ha hb a⟩

section Reassembly
variable (X : actualProtectedCleanState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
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

theorem distinctReadWritePrimitiveLengthEq : (Z).length=up:=
  (distinctReadWriteLengthEq X i hu hne).trans (hO).symm

theorem distinctReadWritePrimitiveRawEq :
    rawLengthCast r (distinctReadWritePrimitiveLengthEq X i hu hne) (Z).raw=Q:=by
  apply multi_walk_clean_distinct_state_reassembly_rawCast_injective r (hO)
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

private theorem multi_walk_clean_distinct_state_reassembly_read_source_length : (Y).length b=n:=setLengths_left X.length b c hbc n k
private theorem multi_walk_clean_distinct_state_reassembly_read_target_length : (Y).length c=k:=setLengths_right X.length b c n k
private theorem multi_walk_clean_distinct_state_reassembly_read_last_chart : ((Y).last i).val=Sigma.mk b
    (Fin.cast (multi_walk_clean_distinct_state_reassembly_read_source_length X i hu hne).symm e):=
  (congrArg Subtype.val (distinctRead_last X i hu hne)).trans
    ((distinctReadAnchor_val X i hu hne 0).trans (cleanSelectedOriginalEdge_zero X.length b c hbc e f))
private theorem multi_walk_clean_distinct_state_reassembly_read_mate_chart : ((Y).mate i).val=Sigma.mk c
    (Fin.cast (multi_walk_clean_distinct_state_reassembly_read_target_length X i hu hne).symm f):=
  (congrArg Subtype.val (distinctRead_mate X i hu hne)).trans
    ((distinctReadAnchor_val X i hu hne 1).trans (cleanSelectedOriginalEdge_one X.length b c hbc e f))

/-- The complete original old-cell embedding is recovered, in original
coordinates, from the actual reader's retained cells. -/
theorem distinctReadWritePrimitiveCleanEquiv_old (a : CleanEdge r low P₀) :
    distinctReadWritePrimitiveCleanEquiv X i hu hne (distinctWriteOldEdge Y i hY π a)=T (.inl a):=by
  obtain ⟨hw,hh⟩:=multi_walk_clean_distinct_state_reassembly_oldEdge_of_chart Y i hY π b c hbc n k
    (multi_walk_clean_distinct_state_reassembly_read_source_length X i hu hne) (multi_walk_clean_distinct_state_reassembly_read_target_length X i hu hne)
    e f (multi_walk_clean_distinct_state_reassembly_read_last_chart X i hu hne) (multi_walk_clean_distinct_state_reassembly_read_mate_chart X i hu hne) a
  let hl : setLengths (Y).length b c n k=(Y).length:=by
    rw [←multi_walk_clean_distinct_state_reassembly_read_source_length X i hu hne,←multi_walk_clean_distinct_state_reassembly_read_target_length X i hu hne]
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
      (multi_walk_clean_distinct_state_reassembly_edgeCast_cancel hw hU.symm _ _ hc))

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
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The genuine distinct-copy clean unit equivalence. The sole independent
letter is the original two-port permutation; every chart and lower state
is computed from original raw data and all oriented strand labels. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

noncomputable def distinctUnitEquiv (i : Fin N) :
    (Equiv.Perm (Fin 2)×{X : actualProtectedCleanState r α N // X.DistinctAt i})≃
      {Y : actualProtectedCleanState r α N // Y.DistinctAt i ∧ 0< Y.units i} where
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
    (X : {X : actualProtectedCleanState r α N // X.DistinctAt i}) (j : Fin N) :
    ((distinctUnitEquiv i) (π,X)).val.units j=X.val.units j+(if i=j then 1 else 0):=
  distinctWrite_units X.val i X.property π j

@[simp] theorem distinctUnitEquiv_apply (i : Fin N) (π : Equiv.Perm (Fin 2))
    (X : {X : actualProtectedCleanState r α N // X.DistinctAt i}) :
    ((distinctUnitEquiv i) (π,X)).val=distinctWrite X.val i X.property π:=rfl
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
