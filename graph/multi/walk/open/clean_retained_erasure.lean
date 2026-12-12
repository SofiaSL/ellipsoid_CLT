import graph.multi.walk.open.clean_slot_rows
import graph.multi.walk.two.walk_clean_end_guards
import graph.offdiag.schur.two.walk_clean_pendant_components
import graph.multi.walk.two.walk_clean

/-!
# Clean retained erasure

This module collects the following parts, each in its own section:

- `clean_end_guards`: Genuine endpoint continuation guards for same-copy OPEN clean insertion. Physical supports and all-source no-return are computed from actual original mates, including both terminal gaps.
- `clean_retained_erasure`: Every genuine retained clean cell and both original permutations are recovered by the same-copy OPEN restriction, without a row oracle.
-/

/-! ## `clean_end_guards` -/

section

/-! Genuine endpoint continuation guards for same-copy OPEN clean
insertion. Physical supports and all-source no-return are computed from
actual original mates, including both terminal gaps. -/
open scoped Classical
namespace EllipsoidFitting.Graph
namespace MultiWalkSource.OpenClean
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanOldEdge)
open InitialWrapHermite CompressedLiftGram
variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}
section Guards
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv r l b n P
local notation "Q" => rawInsert r l b B.layout B.side π P₀
local notation "E" => cleanEdgeCarrierEquiv r l b B.layout B.side π P₀
include hP

theorem clean_rowPairGood_old_iff (v w : Row R I low) :
    CleanRowPairGood r α up Q (oldRowMap (R:=R) l b B v) (oldRowMap (R:=R) l b B w)↔
      CleanRowPairGood r α low P₀ v w := by
  have hc : (quotientPhysicalSupport (rowSetoid r α up Q) (Quotient.mk _ (oldRowMap (R:=R) l b B v))).card=
      (quotientPhysicalSupport (rowSetoid r α low P₀) (Quotient.mk _ v)).card := by
    rw [←physicalSupport_natCard,←physicalSupport_natCard]
    exact inserted_old_rowFiber_card r α l b B π P hP v
  have hn : oldRowMap (R:=R) l b B w≠oldRowMap (R:=R) l b B v↔w≠v:=by
    constructor
    · intro h he;exact h (congrArg (oldRowMap (R:=R) l b B) he)
    · intro h he;exact h (oldRowMap_injective (R:=R) l b B he)
  unfold CleanRowPairGood
  rw [hc,hn,clean_noReturn_old_iff r α l b B π P hP v,
    clean_noReturn_old_iff r α l b B π P hP w]

theorem clean_rowPairGood_fresh (j : Fin 2) :
    CleanRowPairGood r α up Q (freshRow (R:=R) l b B j) (freshRow (R:=R) l b B j.rev) := by
  refine ⟨⟨?_,?_⟩,clean_noReturn_fresh r α l b B π P hP j,
    clean_noReturn_fresh r α l b B π P hP j.rev⟩
  · rw [←physicalSupport_natCard]
    exact inserted_fresh_rowFiber_card r α l b B π P hP j
  · intro h
    have he:=freshRow_injective (R:=R) l b B h
    fin_cases j <;> norm_num at he

omit hP in
noncomputable def cleanSelectedRow (j : Fin 2) : Row R I low:=
  factorRow α low (slotEquiv r l b n
    (StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint j) 0)).1

omit hP in
omit [Fintype R] in
omit [Fintype I] in
theorem clean_fresh_end_row_state (j t : Fin 2) :
    cleanCellEndRow (R:=R) r up Q (E (.inr j),gramCorePathSidePerm (B.side j) t)=
      if t=0 then oldRowMap (R:=R) l b B (cleanSelectedRow r α l b B j)
      else freshRow (R:=R) l b B j := by
  have h:=clean_new_slot_row_state r α l b B j t 0
  rw [cleanNewSlots_state,gramSlot_row] at h
  exact h

omit hP in
omit [Fintype I] in
theorem clean_fresh_end_mate_state (j t : Fin 2) :
    cleanCellEndMate r up Q (E (.inr j),gramCorePathSidePerm (B.side j) t)=
      (E (.inr j.rev),gramCorePathSidePerm (B.side j.rev) t) := by
  have h0 : cleanCellEndMate r up Q (E (.inr 0),gramCorePathSidePerm (B.side 0) t)=
      (E (.inr 1),gramCorePathSidePerm (B.side 1) t) := by
    unfold cleanCellEndMate
    rw [cleanEdgeCarrier_mate_fresh,cleanEdgeCarrier_data_fresh_zero]
    apply Prod.ext
    · rfl
    · change gramCorePathSidePerm (B.side 1)
        ((gramCorePathSidePerm (B.side 0)).symm (gramCorePathSidePerm (B.side 0) t))=_
      rw [Equiv.symm_apply_apply]
  fin_cases j
  · exact h0
  · have hh:=congrArg (cleanCellEndMate r up Q) h0
    rw [cleanCellEndMate_involutive] at hh
    exact hh.symm

theorem clean_goodEnd_fresh_internal (j : Fin 2) :
    CleanGoodEnd r α up Q (E (.inr j),gramCorePathSidePerm (B.side j) 1) := by
  rw [cleanGoodEnd_eq_rowPair,clean_fresh_end_mate_state,
    clean_fresh_end_row_state r α l b B π P j 1,
    clean_fresh_end_row_state r α l b B π P j.rev 1]
  simp only [show (1 : Fin 2)≠0 by decide,ite_false]
  exact clean_rowPairGood_fresh r α l b B π P hP j

theorem clean_goodEnd_fresh_outer_iff (j : Fin 2) :
    CleanGoodEnd r α up Q (E (.inr j),gramCorePathSidePerm (B.side j) 0)↔
      CleanRowPairGood r α low P₀ (cleanSelectedRow r α l b B j)
        (cleanSelectedRow r α l b B j.rev) := by
  rw [cleanGoodEnd_eq_rowPair,clean_fresh_end_mate_state,
    clean_fresh_end_row_state r α l b B π P j 0,
    clean_fresh_end_row_state r α l b B π P j.rev 0]
  simp only [ite_true]
  exact clean_rowPairGood_old_iff r α l b B π P hP _ _

include α in
omit [Fintype R] in
omit [Fintype I] in
theorem clean_old_end_rows_not_selected (a : CleanEdge r low P₀) (t : Fin 2)
    (hs : ¬StationaryGramSource.OpenClean.SelectedSlot (retainedDegree r l b) B
      ((slotEquiv r l b n).symm (gramSlot r low a.val 0 t))) :
    cleanCellEndRow (R:=R) r up Q (E (.inl a),t)=
      oldRowMap (R:=R) l b B (cleanCellEndRow (R:=R) r low P₀ (a,t)) ∧
    cleanCellEndRow (R:=R) r up Q (cleanCellEndMate r up Q (E (.inl a),t))=
      oldRowMap (R:=R) l b B (cleanCellEndRow (R:=R) r low P₀ (cleanCellEndMate r low P₀ (a,t))) := by
  let z:=(slotEquiv r l b n).symm (gramSlot r low a.val 0 t)
  have hz : slotEquiv r l b n z=gramSlot r low a.val 0 t:=Equiv.apply_symm_apply _ _
  have hm : ¬StationaryGramSource.OpenClean.SelectedSlot (retainedDegree r l b) B (P.val z):=
    fun h=>hs ((StationaryGramSource.OpenClean.crossMates_selected (retainedDegree r l b) B P hP z).mp h)
  have hrow:=clean_old_slot_row_not_selected r α l b B z hs
  rw [hz,oldSlots_gramSlot,gramSlot_row,gramSlot_row] at hrow
  refine ⟨hrow,?_⟩
  have hmate:=clean_old_slot_row_not_selected r α l b B (P.val z) hm
  rw [←rawPairingEquiv_mate r l b n P z,hz] at hmate
  calc
    cleanCellEndRow (R:=R) r up Q (cleanCellEndMate r up Q (E (.inl a),t))=
        factorRow α up ((Q).val (gramSlot r up (E (.inl a)).val 0 t)).1:=
      cleanCellEndMateRow_eq_slotMate r α up Q (E (.inl a)) t 0
    _=factorRow α up (oldSlots r l b B.layout ((P₀).val (gramSlot r low a.val 0 t))).1:=by
      change factorRow α up ((Q).val (gramSlot r up (openCleanOldEdge l b B.layout a.val) 0 t)).1=_
      rw [←oldSlots_gramSlot,oldSlots_mate]
    _=oldRowMap (R:=R) l b B (factorRow α low ((P₀).val (gramSlot r low a.val 0 t)).1):=hmate
    _=oldRowMap (R:=R) l b B
        (cleanCellEndRow (R:=R) r low P₀ (cleanCellEndMate r low P₀ (a,t))):=by
      rw [←cleanCellEndMateRow_eq_slotMate r α low P₀ a t 0]

theorem clean_goodEnd_old_not_selected_iff (a : CleanEdge r low P₀) (t : Fin 2)
    (hs : ¬StationaryGramSource.OpenClean.SelectedSlot (retainedDegree r l b) B
      ((slotEquiv r l b n).symm (gramSlot r low a.val 0 t))) :
    CleanGoodEnd r α up Q (E (.inl a),t)↔CleanGoodEnd r α low P₀ (a,t) := by
  have hr:=clean_old_end_rows_not_selected r α l b B π P hP a t hs
  rw [cleanGoodEnd_eq_rowPair,cleanGoodEnd_eq_rowPair,hr.1,hr.2]
  exact clean_rowPairGood_old_iff r α l b B π P hP _ _
end Guards
end MultiWalkSource.OpenClean
end EllipsoidFitting.Graph

end

/-! ## `clean_retained_erasure` -/

section

/-! Every genuine retained clean cell and both original permutations
are recovered by the same-copy OPEN restriction, without a row oracle. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
variable {F I : Type} [Fintype I]

namespace OpenClean
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanOldEdge openCleanFreshEdge)
section Erased
variable {n : ℕ} (r : F→ℕ) (l : I→ℕ) (b : I)
  (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (U : MultiWalkSource.RawPairing r (setLength l b (n+2)))
  (hnew : StationaryGramSource.OpenClean.CleanFreshMates (retainedDegree r l b) L side π
    ((rawPairingEquiv r l b (n+2)).symm U))
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawEraseClean r l b L side π U hnew

noncomputable def cleanErasedCarrierEquiv :
    CleanEdge r low P₀⊕Fin 2≃CleanEdge r up U:=
  (cleanEdgeCarrierEquiv r l b L side π P₀).trans
    (cleanEdgeRawEqEquiv r up (rawEraseClean_rebuild r l b L side π U hnew))

local notation "E" => cleanErasedCarrierEquiv r l b L side π U hnew

omit [Fintype I] in
@[simp] theorem cleanErasedCarrier_old_val (a : CleanEdge r low P₀) :
    (E (.inl a)).val=openCleanOldEdge l b L a.val:=by
  rw [cleanErasedCarrierEquiv,Equiv.trans_apply,cleanEdgeRawEqEquiv_val]
  rfl

omit [Fintype I] in
@[simp] theorem cleanErasedCarrier_fresh_val (j : Fin 2) :
    (E (.inr j)).val=openCleanFreshEdge l b L j:=by
  rw [cleanErasedCarrierEquiv,Equiv.trans_apply,cleanEdgeRawEqEquiv_val]
  rfl

omit [Fintype I] in
theorem cleanErasedCarrier_data_old (a : CleanEdge r low P₀) :
    cleanCellData r up U (E (.inl a))=cleanCellData r low P₀ a:=by
  rw [cleanErasedCarrierEquiv,Equiv.trans_apply,cleanEdgeRawEqEquiv_data]
  exact cleanEdgeCarrier_data_old r l b L side π P₀ a

omit [Fintype I] in
theorem cleanErasedCarrier_mate_old (a : CleanEdge r low P₀) :
    cleanMate r up U (E (.inl a))=E (.inl (cleanMate r low P₀ a)):=by
  rw [cleanErasedCarrierEquiv,Equiv.trans_apply,cleanEdgeRawEqEquiv_mate,
    cleanEdgeCarrier_mate_old]
  rfl

omit [Fintype I] in
/-- The retained lower cell is recovered from the actual upper original
edge. Both endpoint and coordinate permutations are recovered together. -/
theorem cleanErasedCarrier_retained (z : CleanEdge r up U)
    (hz : ∀j : Fin 2,z.val≠openCleanFreshEdge l b L j) :
    ∃a : CleanEdge r low P₀,
      openCleanOldEdge l b L a.val=z.val ∧
      cleanCellData r low P₀ a=cleanCellData r up U z:=by
  obtain ⟨x,hx⟩:=(E).surjective z
  cases x with
  | inl a=>
    refine ⟨a,?_,?_⟩
    · exact (cleanErasedCarrier_old_val r l b L side π U hnew a).symm.trans
        (congrArg Subtype.val hx)
    · rw [←hx]
      exact (cleanErasedCarrier_data_old r l b L side π U hnew a).symm
  | inr j=>
    exact (hz j ((congrArg Subtype.val hx).symm.trans
      (cleanErasedCarrier_fresh_val r l b L side π U hnew j))).elim
end Erased
end OpenClean
end EllipsoidFitting.Graph.MultiWalkSource

end
