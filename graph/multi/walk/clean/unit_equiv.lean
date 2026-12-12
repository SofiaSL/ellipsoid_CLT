import graph.multi.walk.clean.open_writer_reader_sort
import graph.multi.walk.clean.edge_cast_algebra
import graph.multi.walk.clean.distinct_raw_reassembly
import graph.multi.walk.clean.open_right_inverse
import graph.multi.walk.open.raw_index_naturality
import graph.multi.walk.clean.distinct_unit_equiv
import Mathlib.Logic.Equiv.Sum

/-!
# Unit equiv

This module collects the following parts, each in its own section:

- `open_old_labels`: Actual retained clean-edge maps preserve every original oriented label in both intrinsic OPEN directions. No lower label state is supplied.
- `open_left_inverse`: The intrinsic OPEN reader undoes its writer as an equality of complete original raw states, including every oriented strand label.
- `open_unit_equiv`: A genuine intrinsic same-copy clean unit has exactly one independent Fin-2 port permutation. Both directions compute all boundaries from data.
- `unit_equiv`: The two actual intrinsic branches form one complete positive-unit bijection. The branch is computed from the original source/target copies.
-/

/-! ## `open_old_labels` -/

section

/-! Actual retained clean-edge maps preserve every original oriented label
in both intrinsic OPEN directions. No lower label state is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanOldEdge)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

section WriterOld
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
local notation "Y" => writeOpen X i hs π
local notation "C" => writeOpenCarrier X i hs π
local notation "T" => cleanActiveOpenWriterCleanEquiv r α X.length X.raw X.labels i

noncomputable def writeOpenOldEdge (a : CleanEdge r X.length X.raw) :
    CleanEdge r (Y).length (Y).raw:=(C) (.inl ((T) a))

theorem writeOpenOldEdge_val (a : CleanEdge r X.length X.raw) :
    (writeOpenOldEdge X i hs π a).val=openCleanOldEdge X.length b (B).layout ((T) a).val:=rfl

theorem writeOpenOldEdge_label (a : CleanEdge r X.length X.raw) :
    (Y).labels.val (Quotient.mk _ (writeOpenOldEdge X i hs π a))=X.labels.val (Quotient.mk _ a):=by
  have hp:=OpenClean.cleanPendantRunLabelsEquiv_apply («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows A (Quotient.mk _ ((C) (.inl ((T) a))))
  have hc:=OpenClean.cleanPendantStrandEquiv_old («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows ((T) a)
  exact hp.trans ((congrArg (A).val hc).trans
    (cleanActiveOpenWriterLabels_apply r α X.length X.raw X.labels i a))
end WriterOld

section ReaderOld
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
  have hl:=length_cast_any_clean_apply r α (openReadUpperLength_eq X i hs).symm X.raw X.labels
    (cleanEdgeRawEqEquiv r up (openRead_raw_rebuild X i hu hs) ((C) (.inl a₀)))
  have hp:=OpenClean.cleanPendantRunLabelsEquiv_apply («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows (openReadLabels X i hu hs) (Quotient.mk _ ((C) (.inl a₀)))
  have hc:=OpenClean.cleanPendantStrandEquiv_old («n» := n) r α X.length b B π S hP
    anchor ha hstop hrows a₀
  have hf:=congrArg (fun D : CleanRunLabels r α up Z N=>D.val (Quotient.mk _ ((C) (.inl a₀))))
    (openReadLabels_forward X i hu hs)
  exact (he.trans hl).symm.trans (hf.symm.trans (hp.trans (congrArg (openReadLabels X i hu hs).val hc)))
end ReaderOld
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `open_left_inverse` -/

section

/-! The intrinsic OPEN reader undoes its writer as an equality of complete
original raw states, including every oriented strand label. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanOldEdge)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
section LeftInverse
variable (X : RawCleanUnitState r α N) (i : Fin N) (hs : X.source i=X.target i)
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
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `open_unit_equiv` -/

section

/-! A genuine intrinsic same-copy clean unit has exactly one independent
Fin-2 port permutation. Both directions compute all boundaries from data. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

noncomputable def openUnitEquiv (i : Fin N) :
    (Equiv.Perm (Fin 2)×{X : RawCleanUnitState r α N // X.source i=X.target i})≃
      {Y : RawCleanUnitState r α N // Y.source i=Y.target i ∧0< Y.units i} where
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
    (X : {X : RawCleanUnitState r α N // X.source i=X.target i}) (j : Fin N) :
    ((openUnitEquiv i) (π,X)).val.units j=X.val.units j+if i=j then 1 else 0:=
  writeOpen_units X.val i X.property π j

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `unit_equiv` -/

section

/-! The two actual intrinsic branches form one complete positive-unit
bijection. The branch is computed from the original source/target copies. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
local notation "State" => RawCleanUnitState r α N

private noncomputable def unitBranchSplit (i : Fin N) :
    State≃({X : State // X.DistinctAt i}⊕{X : State // X.source i=X.target i}) where
  toFun:=fun X=>if h : X.DistinctAt i then .inl ⟨X,h⟩ else .inr ⟨X,not_not.mp h⟩
  invFun:=Sum.elim Subtype.val Subtype.val
  left_inv:=by
    intro X
    dsimp
    split_ifs <;> rfl
  right_inv:=by
    rintro (⟨X,h⟩|⟨X,h⟩)
    · dsimp
      rw [dite_eq_left h]
    · have hn : ¬X.DistinctAt i:=fun h'=>h' h
      dsimp
      rw [dite_eq_right hn]

private noncomputable def unitPositiveMerge (i : Fin N) :
    ({X : State // X.DistinctAt i ∧0< X.units i}⊕
      {X : State // X.source i=X.target i ∧0< X.units i})≃{X : State // 0< X.units i} where
  toFun:=Sum.elim (fun x=>⟨x.val,x.property.2⟩) (fun x=>⟨x.val,x.property.2⟩)
  invFun:=fun x=>if h : x.val.DistinctAt i then .inl ⟨x.val,h,x.property⟩
    else .inr ⟨x.val,not_not.mp h,x.property⟩
  left_inv:=by
    rintro (⟨X,h,hu⟩|⟨X,h,hu⟩)
    · dsimp
      rw [dite_eq_left h]
    · have hn : ¬X.DistinctAt i:=fun h'=>h' h
      dsimp
      rw [dite_eq_right hn]
  right_inv:=by
    intro x
    apply Subtype.ext
    dsimp
    split_ifs <;> rfl

noncomputable def unitEquiv (i : Fin N) :
    (Equiv.Perm (Fin 2)×State)≃{X : State // 0< X.units i}:=
  ((Equiv.prodCongr (Equiv.refl _) (unitBranchSplit i)).trans
    (Equiv.prodSumDistrib _ _ _)).trans
      ((Equiv.sumCongr (distinctUnitEquiv i) (openUnitEquiv i)).trans (unitPositiveMerge i))

theorem unitEquiv_apply_distinct (i : Fin N) (π : Equiv.Perm (Fin 2))
    (X : State) (h : X.DistinctAt i) :
    ((unitEquiv i) (π,X)).val=((distinctUnitEquiv i) (π,⟨X,h⟩)).val:=by
  simp [unitEquiv,unitBranchSplit,unitPositiveMerge,h]

theorem unitEquiv_apply_same (i : Fin N) (π : Equiv.Perm (Fin 2))
    (X : State) (h : X.source i=X.target i) :
    ((unitEquiv i) (π,X)).val=((openUnitEquiv i) (π,⟨X,h⟩)).val:=by
  have hn : ¬X.DistinctAt i:=fun h'=>h' h
  simp [unitEquiv,unitBranchSplit,unitPositiveMerge,hn]

theorem unitEquiv_units (i : Fin N) (π : Equiv.Perm (Fin 2)) (X : State) (j : Fin N) :
    ((unitEquiv i) (π,X)).val.units j=X.units j+if i=j then 1 else 0:=by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    exact distinctUnitEquiv_units i π ⟨X,h⟩ j
  · rw [unitEquiv_apply_same i π X (not_not.mp h)]
    exact openUnitEquiv_units i π ⟨X,not_not.mp h⟩ j

theorem unitEquiv_source (i : Fin N) (π : Equiv.Perm (Fin 2)) (X : State) (j : Fin N) :
    ((unitEquiv i) (π,X)).val.source j=X.source j:=by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    exact distinctWrite_source_all X i h π j
  · rw [unitEquiv_apply_same i π X (not_not.mp h)]
    exact writeOpen_source X i (not_not.mp h) π j

theorem unitEquiv_target (i : Fin N) (π : Equiv.Perm (Fin 2)) (X : State) (j : Fin N) :
    ((unitEquiv i) (π,X)).val.target j=X.target j:=by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    exact distinctWrite_target_all X i h π j
  · rw [unitEquiv_apply_same i π X (not_not.mp h)]
    exact writeOpen_target X i (not_not.mp h) π j

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
