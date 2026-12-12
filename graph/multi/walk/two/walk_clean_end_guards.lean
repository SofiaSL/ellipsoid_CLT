import graph.multi.walk.two.walk_clean_erasure
import graph.offdiag.schur.two.walk_clean_pendant_components
import graph.multi.walk.two.walk_clean
import graph.multi.walk.clean.stopped_last

/-!
# Walk clean end guards

This module collects the following parts, each in its own section:

- `walk_clean_selected_cell`: Genuine selected endpoint charts in the arbitrary retained-source model. A retained actual clean cell yields its literal old crossing.
- `walk_clean_slot_rows`: Literal selected and retained full physical-row charts for the source-independent distinct-copy clean unit.
- `walk_clean_end_guards`: Full actual continuation guards in the retained/fresh physical-row coproduct, with every retained source slot still quantified.
-/

/-! ## `walk_clean_selected_cell` -/

section

/-! Genuine selected endpoint charts in the arbitrary retained-source
model. A retained actual clean cell yields its literal old crossing. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right
  cleanSelectedOriginalEdge cleanSelectedOriginalEdge_zero cleanSelectedOriginalEdge_one)
variable {F I : Type} [Fintype I] {n k : ℕ}

omit [Fintype I] in
theorem clean_endpointSlot_left (r : F→ℕ) (l : I→ℕ)
    (b c : I) (hbc : b≠c) (e : Fin n) (t u : Fin 2) :
    slotEquiv r l b c hbc n k (StationaryTwoWalkSource.endpointSlot (retainedDegree r l b c) (.inl e) t u)=
      gramSlot r (setLengths l b c n k)
        ⟨b,⟨e.val,by simpa only [setLengths_left l b c hbc] using e.isLt⟩⟩ u t := by
  fin_cases t <;> fin_cases u <;> rfl

omit [Fintype I] in
theorem clean_endpointSlot_right (r : F→ℕ) (l : I→ℕ)
    (b c : I) (hbc : b≠c) (f : Fin k) (t u : Fin 2) :
    slotEquiv r l b c hbc n k (StationaryTwoWalkSource.endpointSlot (retainedDegree r l b c) (.inr f) t u)=
      gramSlot r (setLengths l b c n k)
        ⟨c,⟨f.val,by simpa only [setLengths_right] using f.isLt⟩⟩ u t := by
  fin_cases t <;> fin_cases u <;> rfl

omit [Fintype I] in
theorem clean_selectedSlot_actual (r : F→ℕ) (l : I→ℕ)
    (b c : I) (hbc : b≠c) (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (j u : Fin 2) :
    slotEquiv r l b c hbc n k (StationaryTwoWalkSource.selectedSlot (retainedDegree r l b c) e f side j u)=
      gramSlot r (setLengths l b c n k) (cleanSelectedOriginalEdge l b c hbc e f j) u (side j) := by
  fin_cases j
  · change slotEquiv r l b c hbc n k (StationaryTwoWalkSource.selectedSlot _ e f side 0 u)=
      gramSlot r (setLengths l b c n k) (cleanSelectedOriginalEdge l b c hbc e f 0) u (side 0)
    rw [cleanSelectedOriginalEdge_zero]
    exact clean_endpointSlot_left r l b c hbc e (side 0) u
  · change slotEquiv r l b c hbc n k (StationaryTwoWalkSource.selectedSlot _ e f side 1 u)=
      gramSlot r (setLengths l b c n k) (cleanSelectedOriginalEdge l b c hbc e f 1) u (side 1)
    rw [cleanSelectedOriginalEdge_one]
    exact clean_endpointSlot_right r l b c hbc f (side 1) u

omit [Fintype I] in
theorem clean_selected_end_iff (r : F→ℕ) (l : I→ℕ)
    (b c : I) (hbc : b≠c) (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2)
    (a : Edge (setLengths l b c n k)) (t : Fin 2) :
    StationaryTwoWalkSource.Selected (retainedDegree r l b c) e f side
      ((slotEquiv r l b c hbc n k).symm (gramSlot r (setLengths l b c n k) a 0 t))↔
      ∃j : Fin 2,a=cleanSelectedOriginalEdge l b c hbc e f j ∧t=side j := by
  constructor
  · rintro ⟨j,u,he⟩
    have hh:=congrArg (slotEquiv r l b c hbc n k) he
    rw [clean_selectedSlot_actual,Equiv.apply_symm_apply] at hh
    have hd:=gramSlot_injective r (setLengths l b c n k) hh
    exact ⟨j,hd.1.symm,hd.2.2.symm⟩
  · rintro ⟨j,rfl,rfl⟩
    refine ⟨j,0,?_⟩
    apply (slotEquiv r l b c hbc n k).injective
    rw [Equiv.apply_symm_apply,clean_selectedSlot_actual]
omit [Fintype I] in
theorem crossMates_of_cleanCell (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) (P : MultiWalkSource.RawPairing r (setLengths l b c n k))
    (a : CleanEdge r (setLengths l b c n k) P)
    (ha : a.val=cleanSelectedOriginalEdge l b c hbc e f 0)
    (hb : (cleanMate r (setLengths l b c n k) P a).val=
      cleanSelectedOriginalEdge l b c hbc e f 1) :
    StationaryTwoWalkSource.CrossMates (retainedDegree r l b c) e f
      (primarySide (cleanCellData r (setLengths l b c n k) P a).2)
      ((rawPairingEquiv r l b c hbc n k).symm P):=by
  have hm (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n k)) :
      P.val (slotEquiv r l b c hbc n k z)=
        slotEquiv r l b c hbc n k (((rawPairingEquiv r l b c hbc n k).symm P).val z):=by
    simpa only [Equiv.apply_symm_apply] using rawPairingEquiv_mate r l b c hbc n k
      ((rawPairingEquiv r l b c hbc n k).symm P) z
  apply StationaryTwoWalkSource.crossMates_of_left
  intro u
  refine ⟨(cleanCellData r (setLengths l b c n k) P a).1 u,?_⟩
  apply (slotEquiv r l b c hbc n k).injective
  rw [←hm,clean_selectedSlot_actual,clean_selectedSlot_actual]
  change P.val (gramSlot r (setLengths l b c n k) (cleanSelectedOriginalEdge l b c hbc e f 0) u 1)=
    gramSlot r (setLengths l b c n k) (cleanSelectedOriginalEdge l b c hbc e f 1)
      ((cleanCellData r (setLengths l b c n k) P a).1 u)
      ((cleanCellData r (setLengths l b c n k) P a).2 1)
  rw [←ha,←hb]
  exact cleanCellData_mates r (setLengths l b c n k) P a u 1
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_clean_slot_rows` -/

section

/-! Literal selected and retained full physical-row charts for the
source-independent distinct-copy clean unit. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {F R I : Type} [Fintype R] [Fintype I] {n k : ℕ}
section RowCharts
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)

omit [Fintype R] [Fintype I] in
theorem clean_old_slot_row_selected (j u : Fin 2) :
    factorRow α up (oldSlots r l b c hbc p q
      (slotEquiv r l b c hbc n k
        (StationaryTwoWalkSource.selectedSlot (retainedDegree r l b c) e f side j u))).1=
      freshRow (R:=R) l b c hbc e f j := by
  change factorRow α up (slotEquiv r l b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q
      (.inl ((slotEquiv r l b c hbc n k).symm
        (slotEquiv r l b c hbc n k (StationaryTwoWalkSource.selectedSlot
          (retainedDegree r l b c) e f side j u)))))).1=_
  rw [Equiv.symm_apply_apply,←slotRow_chart,StationaryTwoWalkSource.slotRow_old_selected]
  rfl

omit [Fintype R] [Fintype I] in
theorem clean_old_slot_row_not_selected
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n k))
    (hz : ¬StationaryTwoWalkSource.Selected (retainedDegree r l b c) e f side z) :
    factorRow α up (oldSlots r l b c hbc p q (slotEquiv r l b c hbc n k z)).1=
      oldRowMap (R:=R) l b c hbc e f (factorRow α low (slotEquiv r l b c hbc n k z).1) := by
  change factorRow α up (slotEquiv r l b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q
      (.inl ((slotEquiv r l b c hbc n k).symm (slotEquiv r l b c hbc n k z))))).1=_
  rw [Equiv.symm_apply_apply,←slotRow_chart,StationaryTwoWalkSource.slotRow_old_not_selected
    (retainedDegree r l b c) (retainedAttachment α l b c) e f side z hz,←slotRow_chart]
  simp only [oldRowMap,Equiv.symm_apply_apply]

omit [Fintype R] [Fintype I] in
theorem clean_new_slot_row_state (j t u : Fin 2) :
    factorRow α up (cleanNewSlots r l b c hbc p q (gramCorePathNewSlotEquiv side ((j,t),u))).1=
      if t=0 then oldRowMap (R:=R) l b c hbc e f
        (factorRow α low (slotEquiv r l b c hbc n k
          (StationaryTwoWalkSource.selectedSlot (retainedDegree r l b c) e f side j u)).1)
      else freshRow (R:=R) l b c hbc e f j := by
  change factorRow α up (slotEquiv r l b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q
      (.inr (gramCorePathNewSlotEquiv side ((j,t),u))))).1=_
  rw [←slotRow_chart,StationaryTwoWalkSource.slotRow_new_state]
  by_cases ht : t=0
  · rw [ite_eq_left ht,ite_eq_left ht,←slotRow_chart]
    simp only [oldRowMap,Equiv.symm_apply_apply]
  · rw [ite_eq_right ht,ite_eq_right ht]
    rfl
end RowCharts
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_clean_end_guards` -/

section

/-! Full actual continuation guards in the retained/fresh physical-row
coproduct, with every retained source slot still quantified. -/
open scoped Classical
namespace EllipsoidFitting.Graph

namespace MultiWalkSource
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_ne)
variable {F R I : Type} [Fintype R] [Fintype I]

def CleanRowPairGood (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
    (v w : Row R I l) : Prop:=
  ((quotientPhysicalSupport (rowSetoid r α l P) (Quotient.mk _ v)).card=2 ∧w≠v) ∧
    RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (degree r l)=>factorRow α l z.1) P.val v ∧
    RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (degree r l)=>factorRow α l z.1) P.val w

theorem cleanGoodEnd_eq_rowPair (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (P : RawPairing r l) (z : CleanCellEnd r l P) :
    CleanGoodEnd r α l P z↔CleanRowPairGood r α l P
      (cleanCellEndRow (R:=R) r l P z) (cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P z)):=Iff.rfl

omit [Fintype R] [Fintype I] in
theorem cleanCellEndMateRow_eq_slotMate (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (P : RawPairing r l) (a : CleanEdge r l P) (t u : Fin 2) :
    cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P (a,t))=
      factorRow α l (P.val (gramSlot r l a.val u t)).1:=by
  rw [cleanCellData_mates,gramSlot_row]
  rfl

theorem cleanStrandStep_iff_endpoint_row (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (P : RawPairing r l) (a b : CleanEdge r l P) :
    CleanStrandStep r α l P a b↔∃t z : Fin 2,CleanGoodEnd r α l P (a,t) ∧
      cleanCellEndRow (R:=R) r l P (a,t)=cleanCellEndRow (R:=R) r l P (b,z) ∧a≠b:=by
  constructor
  · intro h
    obtain ⟨t,hG,hn⟩:=cleanStrandStep_directed r α l P h
    refine ⟨t,t.rev,hG,chronologicalNeighbor_endpointRow l a.val b.val t hn,?_⟩
    intro he
    exact gramChronologicalNeighbor_ne l a.val b.val t hn (congrArg Subtype.val he).symm
  · rintro ⟨t,z,hG,he,hne⟩
    have hv : a.val≠b.val:=fun h=>hne (Subtype.ext h)
    exact Or.inl ⟨t,hG,(endpointRow_eq_other_edge l a.val b.val t z he hv).1⟩

namespace TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths cleanOldEdge)
variable {n k : ℕ}
section Guards
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree r l b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree r l b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv r l b c hbc n k P
local notation "Q" => rawInsert r l b c hbc p q side π P₀
local notation "E" => cleanEdgeCarrierEquiv r l b c hbc p q side π P₀
include hP

theorem clean_rowPairGood_old_iff (v w : Row R I low) :
    CleanRowPairGood r α up Q (oldRowMap (R:=R) l b c hbc e f v) (oldRowMap (R:=R) l b c hbc e f w)↔
      CleanRowPairGood r α low P₀ v w := by
  have hc : (quotientPhysicalSupport (rowSetoid r α up Q) (Quotient.mk _ (oldRowMap (R:=R) l b c hbc e f v))).card=
      (quotientPhysicalSupport (rowSetoid r α low P₀) (Quotient.mk _ v)).card := by
    rw [←physicalSupport_natCard,←physicalSupport_natCard]
    exact inserted_old_rowFiber_card r α l b c hbc e f side π P hP v
  have hn : oldRowMap (R:=R) l b c hbc e f w≠oldRowMap (R:=R) l b c hbc e f v↔w≠v:=by
    constructor
    · intro h he;exact h (congrArg (oldRowMap (R:=R) l b c hbc e f) he)
    · intro h he;exact h (oldRowMap_injective (R:=R) l b c hbc e f he)
  unfold CleanRowPairGood
  rw [hc,hn,clean_noReturn_old_iff r α l b c hbc e f side π P hP v,
    clean_noReturn_old_iff r α l b c hbc e f side π P hP w]

theorem clean_rowPairGood_fresh (j : Fin 2) :
    CleanRowPairGood r α up Q (freshRow (R:=R) l b c hbc e f j) (freshRow (R:=R) l b c hbc e f j.rev) := by
  refine ⟨⟨?_,?_⟩,clean_noReturn_fresh r α l b c hbc e f side π P hP j,
    clean_noReturn_fresh r α l b c hbc e f side π P hP j.rev⟩
  · rw [←physicalSupport_natCard]
    exact inserted_fresh_rowFiber_card r α l b c hbc e f side π P hP j
  · intro h
    have he:=freshRow_injective (R:=R) l b c hbc e f h
    fin_cases j <;> norm_num at he

omit hP in
noncomputable def cleanSelectedRow (j : Fin 2) : Row R I low:=
  factorRow α low (slotEquiv r l b c hbc n k
    (StationaryTwoWalkSource.selectedSlot (retainedDegree r l b c) e f side j 0)).1

omit hP in
omit [Fintype R] in
omit [Fintype I] in
theorem clean_fresh_end_row_state (j t : Fin 2) :
    cleanCellEndRow (R:=R) r up Q (E (.inr j),gramCorePathSidePerm (side j) t)=
      if t=0 then oldRowMap (R:=R) l b c hbc e f (cleanSelectedRow r α l b c hbc e f side j)
      else freshRow (R:=R) l b c hbc e f j := by
  have h:=clean_new_slot_row_state r α l b c hbc e f side j t 0
  rw [cleanNewSlots_state,gramSlot_row] at h
  exact h

omit hP in
omit [Fintype I] in
theorem clean_fresh_end_mate_state (j t : Fin 2) :
    cleanCellEndMate r up Q (E (.inr j),gramCorePathSidePerm (side j) t)=
      (E (.inr j.rev),gramCorePathSidePerm (side j.rev) t) := by
  have h0 : cleanCellEndMate r up Q (E (.inr 0),gramCorePathSidePerm (side 0) t)=
      (E (.inr 1),gramCorePathSidePerm (side 1) t) := by
    unfold cleanCellEndMate
    rw [cleanEdgeCarrier_mate_fresh,cleanEdgeCarrier_data_fresh_zero]
    apply Prod.ext
    · rfl
    · change gramCorePathSidePerm (side 1)
        ((gramCorePathSidePerm (side 0)).symm (gramCorePathSidePerm (side 0) t))=_
      rw [Equiv.symm_apply_apply]
  fin_cases j
  · exact h0
  · have hh:=congrArg (cleanCellEndMate r up Q) h0
    rw [cleanCellEndMate_involutive] at hh
    exact hh.symm

theorem clean_goodEnd_fresh_internal (j : Fin 2) :
    CleanGoodEnd r α up Q (E (.inr j),gramCorePathSidePerm (side j) 1) := by
  rw [cleanGoodEnd_eq_rowPair,clean_fresh_end_mate_state,
    clean_fresh_end_row_state r α l b c hbc e f side π P j 1,
    clean_fresh_end_row_state r α l b c hbc e f side π P j.rev 1]
  simp only [show (1 : Fin 2)≠0 by decide,ite_false]
  exact clean_rowPairGood_fresh r α l b c hbc e f side π P hP j

theorem clean_goodEnd_fresh_outer_iff (j : Fin 2) :
    CleanGoodEnd r α up Q (E (.inr j),gramCorePathSidePerm (side j) 0)↔
      CleanRowPairGood r α low P₀ (cleanSelectedRow r α l b c hbc e f side j)
        (cleanSelectedRow r α l b c hbc e f side j.rev) := by
  rw [cleanGoodEnd_eq_rowPair,clean_fresh_end_mate_state,
    clean_fresh_end_row_state r α l b c hbc e f side π P j 0,
    clean_fresh_end_row_state r α l b c hbc e f side π P j.rev 0]
  simp only [ite_true]
  exact clean_rowPairGood_old_iff r α l b c hbc e f side π P hP _ _

include α in
omit [Fintype R] in
omit [Fintype I] in
theorem clean_old_end_rows_not_selected (a : CleanEdge r low P₀) (t : Fin 2)
    (hs : ¬StationaryTwoWalkSource.Selected (retainedDegree r l b c) e f side
      ((slotEquiv r l b c hbc n k).symm (gramSlot r low a.val 0 t))) :
    cleanCellEndRow (R:=R) r up Q (E (.inl a),t)=
      oldRowMap (R:=R) l b c hbc e f (cleanCellEndRow (R:=R) r low P₀ (a,t)) ∧
    cleanCellEndRow (R:=R) r up Q (cleanCellEndMate r up Q (E (.inl a),t))=
      oldRowMap (R:=R) l b c hbc e f (cleanCellEndRow (R:=R) r low P₀ (cleanCellEndMate r low P₀ (a,t))) := by
  let z:=(slotEquiv r l b c hbc n k).symm (gramSlot r low a.val 0 t)
  have hz : slotEquiv r l b c hbc n k z=gramSlot r low a.val 0 t:=Equiv.apply_symm_apply _ _
  have hm : ¬StationaryTwoWalkSource.Selected (retainedDegree r l b c) e f side (P.val z):=
    fun h=>hs ((StationaryTwoWalkSource.selected_mate_iff (retainedDegree r l b c) e f side P hP z).mp h)
  have hrow:=clean_old_slot_row_not_selected r α l b c hbc e f side z hs
  rw [hz,oldSlots_gramSlot,gramSlot_row,gramSlot_row] at hrow
  refine ⟨hrow,?_⟩
  have hmate:=clean_old_slot_row_not_selected r α l b c hbc e f side (P.val z) hm
  rw [←rawPairingEquiv_mate r l b c hbc n k P z,hz] at hmate
  calc
    cleanCellEndRow (R:=R) r up Q (cleanCellEndMate r up Q (E (.inl a),t))=
        factorRow α up ((Q).val (gramSlot r up (E (.inl a)).val 0 t)).1:=
      cleanCellEndMateRow_eq_slotMate r α up Q (E (.inl a)) t 0
    _=factorRow α up (oldSlots r l b c hbc p q ((P₀).val (gramSlot r low a.val 0 t))).1:=by
      change factorRow α up ((Q).val (gramSlot r up (cleanOldEdge l b c hbc p q a.val) 0 t)).1=_
      rw [←oldSlots_gramSlot,oldSlots_mate]
    _=oldRowMap (R:=R) l b c hbc e f (factorRow α low ((P₀).val (gramSlot r low a.val 0 t)).1):=hmate
    _=oldRowMap (R:=R) l b c hbc e f
        (cleanCellEndRow (R:=R) r low P₀ (cleanCellEndMate r low P₀ (a,t))):=by
      rw [←cleanCellEndMateRow_eq_slotMate r α low P₀ a t 0]

theorem clean_goodEnd_old_not_selected_iff (a : CleanEdge r low P₀) (t : Fin 2)
    (hs : ¬StationaryTwoWalkSource.Selected (retainedDegree r l b c) e f side
      ((slotEquiv r l b c hbc n k).symm (gramSlot r low a.val 0 t))) :
    CleanGoodEnd r α up Q (E (.inl a),t)↔CleanGoodEnd r α low P₀ (a,t) := by
  have hr:=clean_old_end_rows_not_selected r α l b c hbc e f side π P hP a t hs
  rw [cleanGoodEnd_eq_rowPair,cleanGoodEnd_eq_rowPair,hr.1,hr.2]
  exact clean_rowPairGood_old_iff r α l b c hbc e f side π P hP _ _
end Guards
end TwoWalk
end MultiWalkSource
end EllipsoidFitting.Graph

end
