import graph.offdiag.schur.two.walk_clean_slot_rows
import graph.offdiag.schur.clean.strand_distinct
import graph.offdiag.schur.multi_walk_clean_chart
import graph.finite.row_slot_substitution_no_return
import graph.offdiag.schur.clean.run_units

/-!
# Walk clean pendant components

This module collects the following parts, each in its own section:

- `walk_clean_end_guards`: Actual continuation guards on the physical old/fresh row coproduct. All source slots remain in NoReturn, and every physical support is read from the generated row quotient.
- `walk_clean_selected_ends`: Literal selected original endpoints and exact membership in the four selected slots. These addresses are computed from the original walk indices; they are not an assumed endpoint decoder.
- `walk_clean_pendant_steps`: The literal selected endpoint replacement adds one pendant cell at an actual stopped end of each of the two original strands. The stopped condition refers to genuine chronological neighbors, not a com
- `walk_clean_pendant_components`: The actual old/fresh carrier identifies the real component relation with the literal pendant extension. All component equivalences and cardinality changes therefore follow from the original generators
-/

/-! ## `walk_clean_end_guards` -/

section

/-! Actual continuation guards on the physical old/fresh row coproduct.
All source slots remain in NoReturn, and every physical support is read
from the generated row quotient. -/
open scoped Classical
namespace EllipsoidFitting.Graph
theorem physicalSupport_natCard {V : Type*} [Fintype V] (r : Setoid V) (v : V) :
    Nat.card {w : V // r.r w v}=(quotientPhysicalSupport r (Quotient.mk _ v)).card := by
  let E : {w : V // r.r w v}≃{w : V // Quotient.mk r w=Quotient.mk r v}:=
    Equiv.subtypeEquivRight (fun _=>⟨Quotient.sound,Quotient.exact⟩)
  calc
    Nat.card {w : V // r.r w v}=Nat.card {w : V // Quotient.mk r w=Quotient.mk r v}:=Nat.card_congr E
    _=(quotientPhysicalSupport r (Quotient.mk _ v)).card:=by
      simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,quotientPhysicalSupport,Finset.card_filter]

namespace CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type} [Fintype I]

def CleanGramRowPairGood (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (v w : Row τ l) : Prop:=
  ((quotientPhysicalSupport (rowSetoid τ l s P) (Quotient.mk _ v)).card=2 ∧ w≠v) ∧
    RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (sectorDegree τ l s)=>factorRow τ l z.1) P.val v ∧
    RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (sectorDegree τ l s)=>factorRow τ l z.1) P.val w

theorem cleanGramGoodEnd_eq_rowPair (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (z : CleanGramCellEnd τ l s P) :
    CleanGramGoodEnd τ l s P z↔CleanGramRowPairGood τ l s P
      (cleanGramCellEndRow τ l s P z) (cleanGramCellEndRow τ l s P (cleanGramCellEndMate τ l s P z)):=Iff.rfl

omit [Fintype I] in
theorem cleanGramCellEndMateRow_eq_slotMate (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a : CleanGramEdge τ l s P) (t u : Fin 2) :
    cleanGramCellEndRow τ l s P (cleanGramCellEndMate τ l s P (a,t))=
      factorRow τ l (P.val (gramEdgeSlot τ l s a.val u t)).1 := by
  rw [cleanGramCellData_spec]
  exact (TwoWalk.gramEdgeSlot_endpoint_row τ l s (cleanGramEdgeMate τ l s P a).val
    ((cleanGramCellData τ l s P a).1 u) ((cleanGramCellData τ l s P a).2 t)).symm

/-- The original chronological strand generator is exactly a shared
physical endpoint row with its actual guard. -/
theorem cleanGramStrandStep_iff_endpoint_row (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a b : CleanGramEdge τ l s P) :
    CleanGramStrandStep τ l s P a b↔∃t r : Fin 2,CleanGramGoodEnd τ l s P (a,t) ∧
      cleanGramCellEndRow τ l s P (a,t)=cleanGramCellEndRow τ l s P (b,r) ∧ a≠b := by
  constructor
  · intro h
    obtain ⟨t,hG,hn⟩:=cleanGramStrandStep_directed τ l s P h
    refine ⟨t,t.rev,hG,gramChronologicalNeighbor_endpointRow τ l a.val b.val t hn,?_⟩
    intro he
    exact gramChronologicalNeighbor_ne l a.val b.val t hn (congrArg Subtype.val he).symm
  · rintro ⟨t,r,hG,he,hne⟩
    have hv : a.val≠b.val:=fun h=>hne (Subtype.ext h)
    exact Or.inl ⟨t,hG,(gramEndpointRow_eq_other_edge τ l a.val b.val t r he hv).1⟩

namespace TwoWalk
open InitialWrapHermite
variable {n k : ℕ}
section Guards
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv τ l s b c hbc n k P
local notation "Q" => rawPairingEquiv τ l s b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)
local notation "E" => cleanEdgeCarrierEquiv τ l s b c hbc p q side π P
include hP

theorem clean_rowPairGood_old_iff (v w : Row τ low) :
    CleanGramRowPairGood τ up s Q (oldRowMap τ l b c hbc e f v) (oldRowMap τ l b c hbc e f w)↔
      CleanGramRowPairGood τ low s P₀ v w := by
  have hc : (quotientPhysicalSupport (rowSetoid τ up s Q) (Quotient.mk _ (oldRowMap τ l b c hbc e f v))).card=
      (quotientPhysicalSupport (rowSetoid τ low s P₀) (Quotient.mk _ v)).card := by
    rw [←physicalSupport_natCard,←physicalSupport_natCard]
    exact inserted_old_rowFiber_card τ l s b c hbc e f side π P hP v
  have hn : oldRowMap τ l b c hbc e f w≠oldRowMap τ l b c hbc e f v↔w≠v:=by
    constructor
    · intro h he;exact h (congrArg (oldRowMap τ l b c hbc e f) he)
    · intro h he;exact h (clean_oldRowMap_injective τ l b c hbc e f he)
  unfold CleanGramRowPairGood
  rw [hc,hn,clean_noReturn_old_iff τ l s b c hbc e f side π P hP v,
    clean_noReturn_old_iff τ l s b c hbc e f side π P hP w]

theorem clean_rowPairGood_fresh (j : Fin 2) :
    CleanGramRowPairGood τ up s Q (freshRow τ l b c hbc e f j) (freshRow τ l b c hbc e f j.rev) := by
  refine ⟨⟨?_,?_⟩,clean_noReturn_fresh τ l s b c hbc e f side π P hP j,
    clean_noReturn_fresh τ l s b c hbc e f side π P hP j.rev⟩
  · rw [←physicalSupport_natCard]
    exact inserted_fresh_rowFiber_card τ l s b c hbc e f side π P hP j
  · intro h
    have he:=clean_freshRow_injective τ l b c hbc e f h
    fin_cases j <;> norm_num at he

omit hP in
noncomputable def cleanSelectedRow (j : Fin 2) : Row τ low:=
  factorRow τ low (slotEquiv τ l s b c hbc n k
    (StationaryTwoWalkSource.selectedSlot (retainedDegree τ l s b c) e f side j 0)).1

omit hP in
omit [Fintype I] in
theorem clean_fresh_end_row_state (j t : Fin 2) :
    cleanGramCellEndRow τ up s Q (E (.inr j),gramCorePathSidePerm (side j) t)=
      if t=0 then oldRowMap τ l b c hbc e f (cleanSelectedRow τ l s b c hbc e f side j)
      else freshRow τ l b c hbc e f j := by
  have h:=clean_new_slot_row_state τ l s b c hbc e f side j t 0
  rw [cleanNewSlots_state,gramEdgeSlot_endpoint_row] at h
  exact h

omit hP in
omit [Fintype I] in
theorem clean_fresh_end_mate_state (j t : Fin 2) :
    cleanGramCellEndMate τ up s Q (E (.inr j),gramCorePathSidePerm (side j) t)=
      (E (.inr j.rev),gramCorePathSidePerm (side j.rev) t) := by
  have h0 : cleanGramCellEndMate τ up s Q (E (.inr 0),gramCorePathSidePerm (side 0) t)=
      (E (.inr 1),gramCorePathSidePerm (side 1) t) := by
    unfold cleanGramCellEndMate
    rw [cleanEdgeCarrier_mate_fresh,cleanEdgeCarrier_data_fresh_zero]
    apply Prod.ext
    · rfl
    · change gramCorePathSidePerm (side 1)
        ((gramCorePathSidePerm (side 0)).symm (gramCorePathSidePerm (side 0) t))=_
      rw [Equiv.symm_apply_apply]
  fin_cases j
  · exact h0
  · have hh:=congrArg (cleanGramCellEndMate τ up s Q) h0
    rw [cleanGramCellEndMate_involutive] at hh
    exact hh.symm

theorem clean_goodEnd_fresh_internal (j : Fin 2) :
    CleanGramGoodEnd τ up s Q (E (.inr j),gramCorePathSidePerm (side j) 1) := by
  rw [cleanGramGoodEnd_eq_rowPair,clean_fresh_end_mate_state,
    clean_fresh_end_row_state,clean_fresh_end_row_state]
  simp only [show (1 : Fin 2)≠0 by decide,ite_false]
  exact clean_rowPairGood_fresh τ l s b c hbc e f side π P hP j

theorem clean_goodEnd_fresh_outer_iff (j : Fin 2) :
    CleanGramGoodEnd τ up s Q (E (.inr j),gramCorePathSidePerm (side j) 0)↔
      CleanGramRowPairGood τ low s P₀ (cleanSelectedRow τ l s b c hbc e f side j)
        (cleanSelectedRow τ l s b c hbc e f side j.rev) := by
  rw [cleanGramGoodEnd_eq_rowPair,clean_fresh_end_mate_state,
    clean_fresh_end_row_state,clean_fresh_end_row_state]
  simp only [ite_true]
  exact clean_rowPairGood_old_iff τ l s b c hbc e f side π P hP _ _

omit [Fintype I] in
theorem clean_old_end_rows_not_selected (a : CleanGramEdge τ low s P₀) (t : Fin 2)
    (hs : ¬StationaryTwoWalkSource.Selected (retainedDegree τ l s b c) e f side
      ((slotEquiv τ l s b c hbc n k).symm (gramEdgeSlot τ low s a.val 0 t))) :
    cleanGramCellEndRow τ up s Q (E (.inl a),t)=
      oldRowMap τ l b c hbc e f (cleanGramCellEndRow τ low s P₀ (a,t)) ∧
    cleanGramCellEndRow τ up s Q (cleanGramCellEndMate τ up s Q (E (.inl a),t))=
      oldRowMap τ l b c hbc e f (cleanGramCellEndRow τ low s P₀ (cleanGramCellEndMate τ low s P₀ (a,t))) := by
  let z:=(slotEquiv τ l s b c hbc n k).symm (gramEdgeSlot τ low s a.val 0 t)
  have hz : slotEquiv τ l s b c hbc n k z=gramEdgeSlot τ low s a.val 0 t:=Equiv.apply_symm_apply _ _
  have hm : ¬StationaryTwoWalkSource.Selected (retainedDegree τ l s b c) e f side (P.val z):=
    fun h=>hs ((StationaryTwoWalkSource.selected_mate_iff (retainedDegree τ l s b c) e f side P hP z).mp h)
  have hrow:=clean_old_slot_row_not_selected τ l s b c hbc e f side z hs
  rw [hz,oldSlots_edge,gramEdgeSlot_endpoint_row,gramEdgeSlot_endpoint_row] at hrow
  refine ⟨hrow,?_⟩
  have hmate:=clean_old_slot_row_not_selected τ l s b c hbc e f side (P.val z) hm
  rw [←rawPairingEquiv_mate τ l s b c hbc n k P z,hz] at hmate
  calc
    cleanGramCellEndRow τ up s Q (cleanGramCellEndMate τ up s Q (E (.inl a),t))=
        factorRow τ up ((Q).val (gramEdgeSlot τ up s (E (.inl a)).val 0 t)).1:=
      cleanGramCellEndMateRow_eq_slotMate τ up s Q (E (.inl a)) t 0
    _=factorRow τ up (oldSlots τ l s b c hbc p q ((P₀).val (gramEdgeSlot τ low s a.val 0 t))).1:=by
      change factorRow τ up ((Q).val (gramEdgeSlot τ up s (cleanOldEdge l b c hbc p q a.val) 0 t)).1=_
      rw [←oldSlots_edge,oldSlots_mate]
    _=oldRowMap τ l b c hbc e f (factorRow τ low ((P₀).val (gramEdgeSlot τ low s a.val 0 t)).1):=hmate
    _=oldRowMap τ l b c hbc e f
        (cleanGramCellEndRow τ low s P₀ (cleanGramCellEndMate τ low s P₀ (a,t))):=by
      rw [←cleanGramCellEndMateRow_eq_slotMate τ low s P₀ a t 0]

theorem clean_goodEnd_old_not_selected_iff (a : CleanGramEdge τ low s P₀) (t : Fin 2)
    (hs : ¬StationaryTwoWalkSource.Selected (retainedDegree τ l s b c) e f side
      ((slotEquiv τ l s b c hbc n k).symm (gramEdgeSlot τ low s a.val 0 t))) :
    CleanGramGoodEnd τ up s Q (E (.inl a),t)↔CleanGramGoodEnd τ low s P₀ (a,t) := by
  have hr:=clean_old_end_rows_not_selected τ l s b c hbc e f side π P hP a t hs
  rw [cleanGramGoodEnd_eq_rowPair,cleanGramGoodEnd_eq_rowPair,hr.1,hr.2]
  exact clean_rowPairGood_old_iff τ l s b c hbc e f side π P hP _ _
end Guards
end TwoWalk
end CompressedLiftGram.SchurSourcePhysical
end EllipsoidFitting.Graph

end

/-! ## `walk_clean_selected_ends` -/

section

/-! Literal selected original endpoints and exact membership in the
four selected slots. These addresses are computed from the original
walk indices; they are not an assumed endpoint decoder. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type} [Fintype I] {n k : ℕ}

omit [Fintype I] in
theorem gramEdgeSlot_all_injective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    {a d : OriginalGramEdge l} {u v t r : Fin 2}
    (h : gramEdgeSlot τ l s a u t=gramEdgeSlot τ l s d v r) : a=d ∧u=v ∧t=r := by
  have hh : MultiWalkChart.slotEquiv τ s l
      (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ s) l a u t)=
      MultiWalkChart.slotEquiv τ s l
        (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ s) l d v r):=h
  exact MultiWalkSource.gramSlot_injective (MultiWalkChart.sourceDegree τ s) l
    ((MultiWalkChart.slotEquiv τ s l).injective hh)

noncomputable def cleanSelectedOriginalEdge (l : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) (j : Fin 2) : OriginalGramEdge (setLengths l b c n k):=
  if j=0 then ⟨b,⟨e.val,by simpa only [setLengths_left l b c hbc] using e.isLt⟩⟩
  else ⟨c,⟨f.val,by simpa only [setLengths_right] using f.isLt⟩⟩

omit [Fintype I] in
@[simp] theorem cleanSelectedOriginalEdge_zero (l : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) : cleanSelectedOriginalEdge l b c hbc e f 0=
      ⟨b,⟨e.val,by simpa only [setLengths_left l b c hbc] using e.isLt⟩⟩:=by
  simp only [cleanSelectedOriginalEdge,ite_true]
omit [Fintype I] in
@[simp] theorem cleanSelectedOriginalEdge_one (l : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) : cleanSelectedOriginalEdge l b c hbc e f 1=
      ⟨c,⟨f.val,by simpa only [setLengths_right] using f.isLt⟩⟩:=by
  simp only [cleanSelectedOriginalEdge,show (1 : Fin 2)≠0 by decide,ite_false]

omit [Fintype I] in
theorem clean_endpointSlot_left (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (e : Fin n) (t u : Fin 2) :
    slotEquiv τ l s b c hbc n k (StationaryTwoWalkSource.endpointSlot (retainedDegree τ l s b c) (.inl e) t u)=
      gramEdgeSlot τ (setLengths l b c n k) s
        ⟨b,⟨e.val,by simpa only [setLengths_left l b c hbc] using e.isLt⟩⟩ u t := by
  fin_cases t <;> fin_cases u <;> rfl

omit [Fintype I] in
theorem clean_endpointSlot_right (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (f : Fin k) (t u : Fin 2) :
    slotEquiv τ l s b c hbc n k (StationaryTwoWalkSource.endpointSlot (retainedDegree τ l s b c) (.inr f) t u)=
      gramEdgeSlot τ (setLengths l b c n k) s
        ⟨c,⟨f.val,by simpa only [setLengths_right] using f.isLt⟩⟩ u t := by
  fin_cases t <;> fin_cases u <;> rfl

omit [Fintype I] in
theorem clean_selectedSlot_actual (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (j u : Fin 2) :
    slotEquiv τ l s b c hbc n k (StationaryTwoWalkSource.selectedSlot (retainedDegree τ l s b c) e f side j u)=
      gramEdgeSlot τ (setLengths l b c n k) s (cleanSelectedOriginalEdge l b c hbc e f j) u (side j) := by
  fin_cases j
  · change slotEquiv τ l s b c hbc n k (StationaryTwoWalkSource.selectedSlot _ e f side 0 u)=
      gramEdgeSlot τ (setLengths l b c n k) s (cleanSelectedOriginalEdge l b c hbc e f 0) u (side 0)
    rw [cleanSelectedOriginalEdge_zero]
    exact clean_endpointSlot_left τ l s b c hbc e (side 0) u
  · change slotEquiv τ l s b c hbc n k (StationaryTwoWalkSource.selectedSlot _ e f side 1 u)=
      gramEdgeSlot τ (setLengths l b c n k) s (cleanSelectedOriginalEdge l b c hbc e f 1) u (side 1)
    rw [cleanSelectedOriginalEdge_one]
    exact clean_endpointSlot_right τ l s b c hbc f (side 1) u

omit [Fintype I] in
theorem clean_selected_end_iff (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2)
    (a : OriginalGramEdge (setLengths l b c n k)) (t : Fin 2) :
    StationaryTwoWalkSource.Selected (retainedDegree τ l s b c) e f side
      ((slotEquiv τ l s b c hbc n k).symm (gramEdgeSlot τ (setLengths l b c n k) s a 0 t))↔
      ∃j : Fin 2,a=cleanSelectedOriginalEdge l b c hbc e f j ∧t=side j := by
  constructor
  · rintro ⟨j,u,he⟩
    have hh:=congrArg (slotEquiv τ l s b c hbc n k) he
    rw [clean_selectedSlot_actual,Equiv.apply_symm_apply] at hh
    have hd:=gramEdgeSlot_all_injective τ (setLengths l b c n k) s hh
    exact ⟨j,hd.1.symm,hd.2.2.symm⟩
  · rintro ⟨j,rfl,rfl⟩
    refine ⟨j,0,?_⟩
    apply (slotEquiv τ l s b c hbc n k).injective
    rw [Equiv.apply_symm_apply,clean_selectedSlot_actual]
section SelectedGuards
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv τ l s b c hbc n k P
local notation "Q" => rawPairingEquiv τ l s b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)
local notation "E" => cleanEdgeCarrierEquiv τ l s b c hbc p q side π P

omit [Fintype I] in
theorem clean_selectedRow_port (j u : Fin 2) :
    cleanSelectedRow τ l s b c hbc e f side j=
      factorRow τ low (slotEquiv τ l s b c hbc n k
        (StationaryTwoWalkSource.selectedSlot (retainedDegree τ l s b c) e f side j u)).1 := by
  rw [cleanSelectedRow,←slotRow_chart,←slotRow_chart]
  apply congrArg (rowEquiv τ l b c hbc n k)
  unfold StationaryTwoWalkSource.selectedSlot
  rw [StationaryTwoWalkSource.factorRow_endpoint,StationaryTwoWalkSource.factorRow_endpoint]

include hP

omit [Fintype I] in
theorem clean_selected_end_row_charts (a : CleanGramEdge τ low s P₀) (j : Fin 2)
    (ha : a.val=cleanSelectedOriginalEdge l b c hbc e f j) :
    cleanGramCellEndRow τ low s P₀ (a,side j)=cleanSelectedRow τ l s b c hbc e f side j ∧
    cleanGramCellEndRow τ low s P₀ (cleanGramCellEndMate τ low s P₀ (a,side j))=
      cleanSelectedRow τ l s b c hbc e f side j.rev ∧
    cleanGramCellEndRow τ up s Q (E (.inl a),side j)=freshRow τ l b c hbc e f j ∧
    cleanGramCellEndRow τ up s Q (cleanGramCellEndMate τ up s Q (E (.inl a),side j))=
      freshRow τ l b c hbc e f j.rev := by
  obtain ⟨v,hv⟩:=hP j 0
  have hrev : (if j=0 then (1 : Fin 2) else 0)=j.rev:=by fin_cases j <;> rfl
  have hz : slotEquiv τ l s b c hbc n k
      (StationaryTwoWalkSource.selectedSlot (retainedDegree τ l s b c) e f side j 0)=
        gramEdgeSlot τ low s a.val 0 (side j):=by
    rw [clean_selectedSlot_actual,←ha]
  have hm : (P₀).val (gramEdgeSlot τ low s a.val 0 (side j))=
      slotEquiv τ l s b c hbc n k
        (StationaryTwoWalkSource.selectedSlot (retainedDegree τ l s b c) e f side j.rev v) := by
    have h:=rawPairingEquiv_mate τ l s b c hbc n k P
      (StationaryTwoWalkSource.selectedSlot (retainedDegree τ l s b c) e f side j 0)
    rw [hz,hv,hrev] at h
    exact h
  have hl : cleanGramCellEndRow τ low s P₀ (a,side j)=cleanSelectedRow τ l s b c hbc e f side j := by
    have h:=congrArg (fun z : GlobalSlots (sectorDegree τ low s)=>factorRow τ low z.1) hz
    rw [gramEdgeSlot_endpoint_row] at h
    exact h.symm
  have hlm : cleanGramCellEndRow τ low s P₀ (cleanGramCellEndMate τ low s P₀ (a,side j))=
      cleanSelectedRow τ l s b c hbc e f side j.rev := by
    rw [cleanGramCellEndMateRow_eq_slotMate τ low s P₀ a (side j) 0,hm]
    exact (clean_selectedRow_port τ l s b c hbc e f side j.rev v).symm
  have hu : cleanGramCellEndRow τ up s Q (E (.inl a),side j)=freshRow τ l b c hbc e f j := by
    have h:=clean_old_slot_row_selected τ l s b c hbc e f side j 0
    rw [hz,oldSlots_edge,gramEdgeSlot_endpoint_row] at h
    exact h
  refine ⟨hl,hlm,hu,?_⟩
  calc
    cleanGramCellEndRow τ up s Q (cleanGramCellEndMate τ up s Q (E (.inl a),side j))=
        factorRow τ up ((Q).val (gramEdgeSlot τ up s (E (.inl a)).val 0 (side j))).1:=
      cleanGramCellEndMateRow_eq_slotMate τ up s Q (E (.inl a)) (side j) 0
    _=factorRow τ up (oldSlots τ l s b c hbc p q ((P₀).val (gramEdgeSlot τ low s a.val 0 (side j)))).1:=by
      change factorRow τ up ((Q).val (gramEdgeSlot τ up s (cleanOldEdge l b c hbc p q a.val) 0 (side j))).1=_
      rw [←oldSlots_edge,oldSlots_mate]
    _=factorRow τ up (oldSlots τ l s b c hbc p q (slotEquiv τ l s b c hbc n k
        (StationaryTwoWalkSource.selectedSlot (retainedDegree τ l s b c) e f side j.rev v))).1:=by rw [hm]
    _=freshRow τ l b c hbc e f j.rev:=clean_old_slot_row_selected τ l s b c hbc e f side j.rev v

theorem clean_goodEnd_old_selected (a : CleanGramEdge τ low s P₀) (t : Fin 2)
    (hs : StationaryTwoWalkSource.Selected (retainedDegree τ l s b c) e f side
      ((slotEquiv τ l s b c hbc n k).symm (gramEdgeSlot τ low s a.val 0 t))) :
    CleanGramGoodEnd τ up s Q (E (.inl a),t) := by
  obtain ⟨j,ha,ht⟩:=(clean_selected_end_iff τ l s b c hbc e f side a.val t).mp hs
  rw [ht,cleanGramGoodEnd_eq_rowPair]
  have h:=clean_selected_end_row_charts τ l s b c hbc e f side π P hP a j ha
  rw [h.2.2.1,h.2.2.2]
  exact clean_rowPairGood_fresh τ l s b c hbc e f side π P hP j

theorem clean_goodEnd_fresh_outer_selected_iff (a : CleanGramEdge τ low s P₀) (j : Fin 2)
    (ha : a.val=cleanSelectedOriginalEdge l b c hbc e f j) :
    CleanGramGoodEnd τ up s Q (E (.inr j),gramCorePathSidePerm (side j) 0)↔
      CleanGramGoodEnd τ low s P₀ (a,side j) := by
  rw [clean_goodEnd_fresh_outer_iff τ l s b c hbc e f side π P hP j,cleanGramGoodEnd_eq_rowPair]
  have h:=clean_selected_end_row_charts τ l s b c hbc e f side π P hP a j ha
  rw [h.1,h.2.1]
end SelectedGuards

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_pendant_steps` -/

section

/-! The literal selected endpoint replacement adds one pendant cell at
an actual stopped end of each of the two original strands. The stopped
condition refers to genuine chronological neighbors, not a component
or quotient decoder. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type} [Fintype I] {n k : ℕ}

private theorem finTwo_zero_or_one (u : Fin 2) : u=0 ∨u=1:=by
  fin_cases u <;> simp
section Pendant
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv τ l s b c hbc n k P
local notation "Q" => rawPairingEquiv τ l s b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)
local notation "E" => cleanEdgeCarrierEquiv τ l s b c hbc p q side π P
local notation "SelectedEnd" => fun (a : CleanGramEdge τ low s P₀) (t : Fin 2)=>
  StationaryTwoWalkSource.Selected (retainedDegree τ l s b c) e f side
    (Equiv.symm (slotEquiv τ l s b c hbc n k) (gramEdgeSlot τ low s (Subtype.val a) 0 t))

variable (anchor : Fin 2→ CleanGramEdge τ (setLengths l b c n k) s
    (rawPairingEquiv τ l s b c hbc n k P))
  (ha : ∀j,(anchor j).val=cleanSelectedOriginalEdge l b c hbc e f j)
  (hstop : ∀j (d : CleanGramEdge τ (setLengths l b c n k) s
      (rawPairingEquiv τ l s b c hbc n k P)),
    ¬(CleanGramGoodEnd τ (setLengths l b c n k) s
        (rawPairingEquiv τ l s b c hbc n k P) (anchor j,side j) ∧
      gramChronologicalNeighbor (setLengths l b c n k) (anchor j).val (side j)=some d.val))

include hP ha hstop
private theorem stopped_selected_shared_false (a d : CleanGramEdge τ low s P₀) (t r : Fin 2)
    (hs : SelectedEnd a t) (hG : CleanGramGoodEnd τ low s P₀ (a,t))
    (hr : cleanGramCellEndRow τ low s P₀ (a,t)=cleanGramCellEndRow τ low s P₀ (d,r))
    (hne : a≠d) : False := by
  obtain ⟨j,haj,ht⟩:=(clean_selected_end_iff τ l s b c hbc e f side a.val t).mp hs
  have he : a=anchor j:=Subtype.ext (haj.trans (ha j).symm)
  have hn:=gramEndpointRow_eq_other_edge τ low a.val d.val t r hr
    (fun h=>hne (Subtype.ext h))
  exact hstop j d ⟨by simpa only [he,ht] using hG,by simpa only [he,ht] using hn.1⟩

omit hstop in
private theorem selectedRow_injective : Function.Injective (cleanSelectedRow τ l s b c hbc e f side) := by
  intro i j h
  apply (StationaryTwoWalkSource.selectedRowEmbedding (retainedDegree τ l s b c)
    (retainedAttachment τ l b c) e f side).injective
  apply (rowEquiv τ l b c hbc n k).injective
  change rowEquiv τ l b c hbc n k
      (StationaryTwoWalkSource.factorRow (retainedAttachment τ l b c) n k
        (StationaryTwoWalkSource.selectedSlot (retainedDegree τ l s b c) e f side i 0).1)=
    rowEquiv τ l b c hbc n k
      (StationaryTwoWalkSource.factorRow (retainedAttachment τ l b c) n k
        (StationaryTwoWalkSource.selectedSlot (retainedDegree τ l s b c) e f side j 0).1)
  rw [slotRow_chart,slotRow_chart]
  exact h

omit hstop in
private theorem upper_old_selected_shared_false (a d : CleanGramEdge τ low s P₀) (t r : Fin 2)
    (hs : SelectedEnd a t)
    (hr : cleanGramCellEndRow τ up s Q (E (.inl a),t)=
      cleanGramCellEndRow τ up s Q (E (.inl d),r)) (hne : a≠d) : False := by
  obtain ⟨j,haj,ht⟩:=(clean_selected_end_iff τ l s b c hbc e f side a.val t).mp hs
  have hu:=(clean_selected_end_row_charts τ l s b c hbc e f side π P hP a j haj).2.2.1
  rw [ht,hu] at hr
  by_cases hd : SelectedEnd d r
  · obtain ⟨i,hdi,hi⟩:=(clean_selected_end_iff τ l s b c hbc e f side d.val r).mp hd
    have hv:=(clean_selected_end_row_charts τ l s b c hbc e f side π P hP d i hdi).2.2.1
    rw [hi,hv] at hr
    have hji:=clean_freshRow_injective τ l b c hbc e f hr
    exact hne (Subtype.ext (haj.trans (by rw [hji];exact hdi.symm)))
  · have hv:=(clean_old_end_rows_not_selected τ l s b c hbc e f side π P hP d r hd).1
    rw [hv] at hr
    exact clean_oldRowMap_ne_fresh τ l b c hbc e f _ j hr.symm

/-- Every old chronological generator is retained, and no old generator
is introduced when the selected ends are actual stops. -/
theorem clean_pendant_old_step_iff (a d : CleanGramEdge τ low s P₀) :
    CleanGramStrandStep τ up s Q (E (.inl a)) (E (.inl d))↔
      CleanGramStrandStep τ low s P₀ a d := by
  constructor
  · intro h
    obtain ⟨t,r,hG,hr,hne⟩:=(cleanGramStrandStep_iff_endpoint_row τ up s Q _ _).mp h
    have had : a≠d:=fun he=>hne (congrArg (fun z=>E (.inl z)) he)
    have hs : ¬SelectedEnd a t:=fun hs=>upper_old_selected_shared_false τ l s b c hbc e f side π P hP anchor ha a d t r hs hr had
    have hd : ¬SelectedEnd d r:=fun hd=>upper_old_selected_shared_false τ l s b c hbc e f side π P hP anchor ha d a r t hd hr.symm had.symm
    have haR:=(clean_old_end_rows_not_selected τ l s b c hbc e f side π P hP a t hs).1
    have hdR:=(clean_old_end_rows_not_selected τ l s b c hbc e f side π P hP d r hd).1
    rw [haR,hdR] at hr
    exact (cleanGramStrandStep_iff_endpoint_row τ low s P₀ a d).mpr
      ⟨t,r,(clean_goodEnd_old_not_selected_iff τ l s b c hbc e f side π P hP a t hs).mp hG,
        clean_oldRowMap_injective τ l b c hbc e f hr,had⟩
  · intro h
    obtain ⟨t,r,hG,hr,hne⟩:=(cleanGramStrandStep_iff_endpoint_row τ low s P₀ a d).mp h
    have hn:=gramEndpointRow_eq_other_edge τ low a.val d.val t r hr (fun he=>hne (Subtype.ext he))
    have hD : CleanGramGoodEnd τ low s P₀ (d,r):=by
      rw [hn.2]
      exact cleanGramGoodEnd_neighbor τ low s P₀ t hn.1 hG
    have hs : ¬SelectedEnd a t:=fun hs=>stopped_selected_shared_false τ l s b c hbc e f side P hP anchor ha hstop a d t r hs hG hr hne
    have hd : ¬SelectedEnd d r:=fun hd=>stopped_selected_shared_false τ l s b c hbc e f side P hP anchor ha hstop d a r t hd hD hr.symm hne.symm
    refine (cleanGramStrandStep_iff_endpoint_row τ up s Q _ _).mpr ⟨t,r,?_,?_,?_⟩
    · exact (clean_goodEnd_old_not_selected_iff τ l s b c hbc e f side π P hP a t hs).mpr hG
    · rw [(clean_old_end_rows_not_selected τ l s b c hbc e f side π P hP a t hs).1,
        (clean_old_end_rows_not_selected τ l s b c hbc e f side π P hP d r hd).1,hr]
    · intro he
      exact hne (Sum.inl.inj ((E).injective he))

/-- A fresh internal endpoint attaches to its genuine selected old cell;
the outer endpoint has no continuation because the lower end stopped. -/
theorem clean_pendant_fresh_old_step_iff (j : Fin 2) (a : CleanGramEdge τ low s P₀) :
    CleanGramStrandStep τ up s Q (E (.inr j)) (E (.inl a))↔a=anchor j := by
  constructor
  · intro h
    obtain ⟨t,r,hG,hr,hne⟩:=(cleanGramStrandStep_iff_endpoint_row τ up s Q _ _).mp h
    let u : Fin 2:=(gramCorePathSidePerm (side j)).symm t
    have ht : t=gramCorePathSidePerm (side j) u:=(Equiv.apply_symm_apply _ _).symm
    rw [ht] at hr hG
    rcases finTwo_zero_or_one u with hu|hu
    · rw [hu] at hr hG
      rw [clean_fresh_end_row_state] at hr
      simp only [ite_true] at hr
      by_cases hs : SelectedEnd a r
      · obtain ⟨i,hai,hi⟩:=(clean_selected_end_iff τ l s b c hbc e f side a.val r).mp hs
        have hv:=(clean_selected_end_row_charts τ l s b c hbc e f side π P hP a i hai).2.2.1
        rw [hi,hv] at hr
        exact (clean_oldRowMap_ne_fresh τ l b c hbc e f _ _ hr).elim
      · have hv:=(clean_old_end_rows_not_selected τ l s b c hbc e f side π P hP a r hs).1
        rw [hv] at hr
        have hrow:=clean_oldRowMap_injective τ l b c hbc e f hr
        by_cases he : a=anchor j
        · exact he
        · have hg:=(clean_goodEnd_fresh_outer_selected_iff τ l s b c hbc e f side π P hP (anchor j) j (ha j)).mp hG
          have hstart:=(clean_selected_end_row_charts τ l s b c hbc e f side π P hP (anchor j) j (ha j)).1
          have hshared : cleanGramCellEndRow τ low s P₀ (anchor j,side j)=cleanGramCellEndRow τ low s P₀ (a,r):=
            hstart.trans hrow
          have hn:=gramEndpointRow_eq_other_edge τ low (anchor j).val a.val (side j) r hshared
            (fun hh=>he (Subtype.ext hh).symm)
          exact (hstop j a ⟨hg,hn.1⟩).elim
    · rw [hu] at hr hG
      rw [clean_fresh_end_row_state] at hr
      simp only [show (1 : Fin 2)≠0 by decide,ite_false] at hr
      by_cases hs : SelectedEnd a r
      · obtain ⟨i,hai,hi⟩:=(clean_selected_end_iff τ l s b c hbc e f side a.val r).mp hs
        have hv:=(clean_selected_end_row_charts τ l s b c hbc e f side π P hP a i hai).2.2.1
        rw [hi,hv] at hr
        have hji:=clean_freshRow_injective τ l b c hbc e f hr
        apply Subtype.ext
        exact hai.trans (by rw [←hji];exact (ha j).symm)
      · have hv:=(clean_old_end_rows_not_selected τ l s b c hbc e f side π P hP a r hs).1
        rw [hv] at hr
        exact (clean_oldRowMap_ne_fresh τ l b c hbc e f _ _ hr.symm).elim
  · rintro rfl
    refine (cleanGramStrandStep_iff_endpoint_row τ up s Q _ _).mpr
      ⟨gramCorePathSidePerm (side j) 1,side j,clean_goodEnd_fresh_internal τ l s b c hbc e f side π P hP j,?_,?_⟩
    · rw [clean_fresh_end_row_state]
      simp only [show (1 : Fin 2)≠0 by decide,ite_false]
      exact ((clean_selected_end_row_charts τ l s b c hbc e f side π P hP (anchor j) j (ha j)).2.2.1).symm
    · intro he
      have hh:=(E).injective he
      cases hh

/-- The two new cells are paired by the original Wick involution, but
are never chronological neighbors of one another. -/
theorem clean_pendant_fresh_step_false (i j : Fin 2) :
    ¬CleanGramStrandStep τ up s Q (E (.inr i)) (E (.inr j)) := by
  intro h
  obtain ⟨t,r,hG,hr,hne⟩:=(cleanGramStrandStep_iff_endpoint_row τ up s Q _ _).mp h
  let u : Fin 2:=(gramCorePathSidePerm (side i)).symm t
  let v : Fin 2:=(gramCorePathSidePerm (side j)).symm r
  have ht : t=gramCorePathSidePerm (side i) u:=(Equiv.apply_symm_apply _ _).symm
  have hv : r=gramCorePathSidePerm (side j) v:=(Equiv.apply_symm_apply _ _).symm
  rw [ht,hv,clean_fresh_end_row_state,clean_fresh_end_row_state] at hr
  have hij : i≠j:=fun he=>hne (congrArg (fun z=>E (.inr z)) he)
  rcases finTwo_zero_or_one u with hu|hu <;> rcases finTwo_zero_or_one v with hw|hw
    <;> simp only [hu,hw,ite_true,show (1 : Fin 2)≠0 by decide,ite_false] at hr
  · exact hij (selectedRow_injective τ l s b c hbc e f side P hP anchor ha
      (clean_oldRowMap_injective τ l b c hbc e f hr))
  · exact clean_oldRowMap_ne_fresh τ l b c hbc e f _ _ hr
  · exact clean_oldRowMap_ne_fresh τ l b c hbc e f _ _ hr.symm
  · exact hij (clean_freshRow_injective τ l b c hbc e f hr)
end Pendant
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_pendant_components` -/

section

/-! The actual old/fresh carrier identifies the real component relation
with the literal pendant extension. All component equivalences and
cardinality changes therefore follow from the original generators. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type} [Fintype I] {n k : ℕ}
section Components
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv τ l s b c hbc n k P
local notation "Q" => rawPairingEquiv τ l s b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)
local notation "E" => cleanEdgeCarrierEquiv τ l s b c hbc p q side π P
local notation "R" => CleanGramStrandStep τ low s P₀
variable (anchor : Fin 2→ CleanGramEdge τ (setLengths l b c n k) s
    (rawPairingEquiv τ l s b c hbc n k P))
  (ha : ∀j,(anchor j).val=cleanSelectedOriginalEdge l b c hbc e f j)
  (hstop : ∀j (d : CleanGramEdge τ (setLengths l b c n k) s
      (rawPairingEquiv τ l s b c hbc n k P)),
    ¬(CleanGramGoodEnd τ (setLengths l b c n k) s
        (rawPairingEquiv τ l s b c hbc n k P) (anchor j,side j) ∧
      gramChronologicalNeighbor (setLengths l b c n k) (anchor j).val (side j)=some d.val))
include hP ha hstop

private theorem clean_pendant_generator_related (x y : CleanGramEdge τ low s P₀⊕Fin 2)
    (h : CleanGramStrandStep τ up s Q (E x) (E y)) :
    (PendantComponent.upperSetoid R anchor).r x y := by
  cases x with
  | inl a=>
    cases y with
    | inl d=>exact Relation.EqvGen.rel _ _ (PendantComponent.Step.old
        ((clean_pendant_old_step_iff τ l s b c hbc e f side π P hP anchor ha hstop a d).mp h))
    | inr j=>
      have he:=(clean_pendant_fresh_old_step_iff τ l s b c hbc e f side π P hP anchor ha hstop j a).mp h.symm
      subst a
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (PendantComponent.Step.attach j))
  | inr j=>
    cases y with
    | inl a=>
      have he:=(clean_pendant_fresh_old_step_iff τ l s b c hbc e f side π P hP anchor ha hstop j a).mp h
      subst a
      exact Relation.EqvGen.rel _ _ (PendantComponent.Step.attach j)
    | inr i=>exact (clean_pendant_fresh_step_false τ l s b c hbc e f side π P hP anchor ha hstop j i h).elim

private theorem clean_pendant_upper_le : cleanGramStrandSetoid τ up s Q≤
    Setoid.comap (E).symm (PendantComponent.upperSetoid R anchor) := by
  apply Setoid.eqvGen_le
  intro x y h
  exact clean_pendant_generator_related τ l s b c hbc e f side π P hP anchor ha hstop
    ((E).symm x) ((E).symm y) (by simpa only [Equiv.apply_symm_apply] using h)

private theorem clean_pendant_lower_le : PendantComponent.upperSetoid R anchor≤
    Setoid.comap E (cleanGramStrandSetoid τ up s Q) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | old h=>
    exact Relation.EqvGen.rel _ _ ((clean_pendant_old_step_iff τ l s b c hbc e f side π P hP anchor ha hstop _ _).mpr h)
  | attach j=>
    exact Relation.EqvGen.rel _ _ ((clean_pendant_fresh_old_step_iff τ l s b c hbc e f side π P hP anchor ha hstop j (anchor j)).mpr rfl)

/-- The real generated strand relation agrees exactly with the pendant
relation on the literal old/fresh carrier. -/
theorem clean_pendant_related_iff (x y : CleanGramEdge τ low s P₀⊕Fin 2) :
    (cleanGramStrandSetoid τ up s Q).r (E x) (E y)↔
      (PendantComponent.upperSetoid R anchor).r x y := by
  constructor
  · intro h
    have hh:=clean_pendant_upper_le τ l s b c hbc e f side π P hP anchor ha hstop h
    change (PendantComponent.upperSetoid R anchor).r ((E).symm (E x)) ((E).symm (E y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh
  · intro h
    exact clean_pendant_lower_le τ l s b c hbc e f side π P hP anchor ha hstop h

noncomputable def cleanPendantCarrierQuotientEquiv :
    Quotient (PendantComponent.upperSetoid R anchor)≃CleanGramStrandClass τ up s Q:=
  Quotient.congr E (fun x y=>(clean_pendant_related_iff τ l s b c hbc e f side π P hP anchor ha hstop x y).symm)

/-- Actual upper strand classes are in bijection with actual lower
strand classes; neither the relation nor its inverse is supplied. -/
noncomputable def cleanPendantStrandEquiv :
    CleanGramStrandClass τ up s Q≃CleanGramStrandClass τ low s P₀:=
  (cleanPendantCarrierQuotientEquiv τ l s b c hbc e f side π P hP anchor ha hstop).symm.trans
    (PendantComponent.quotientEquiv R anchor)

noncomputable def cleanPendantComponentEquiv (a : CleanGramEdge τ low s P₀) :
    CleanGramStrandComponent τ up s Q (E (.inl a))≃
      CleanGramStrandComponent τ low s P₀ a⊕
        {j : Fin 2 // (cleanGramStrandSetoid τ low s P₀).r a (anchor j)} := by
  let F : {x : CleanGramEdge τ low s P₀⊕Fin 2 //
      (PendantComponent.upperSetoid R anchor).r (.inl a) x}≃
      CleanGramStrandComponent τ up s Q (E (.inl a)):=
    Equiv.subtypeEquiv E (fun x=>(clean_pendant_related_iff τ l s b c hbc e f side π P hP anchor ha hstop (.inl a) x).symm)
  exact F.symm.trans (PendantComponent.componentFiberEquiv R anchor a)

theorem clean_pendant_component_card (a : CleanGramEdge τ low s P₀) :
    cleanGramStrandLength τ up s Q (E (.inl a))=
      cleanGramStrandLength τ low s P₀ a+
        Nat.card {j : Fin 2 // (cleanGramStrandSetoid τ low s P₀).r a (anchor j)} := by
  rw [←cleanGramStrandComponent_card,
    Nat.card_congr (cleanPendantComponentEquiv τ l s b c hbc e f side π P hP anchor ha hstop a),
    Nat.card_sum,cleanGramStrandComponent_card]

/-- The two actual selected strands lie in different original copies,
so a physical old component receives at most one new cell. -/
theorem clean_pendant_selected_component_card (i : Fin 2) :
    cleanGramStrandLength τ up s Q (E (.inl (anchor i)))=
      cleanGramStrandLength τ low s P₀ (anchor i)+1 := by
  have hc : ∀i j,(cleanGramStrandSetoid τ low s P₀).r (anchor i) (anchor j)→ i=j:=by
    intro i j h
    have hh:=cleanGramStrand_related_copy τ low s P₀ h
    rw [ha i,ha j] at hh
    fin_cases i <;> fin_cases j
    · rfl
    · change (cleanSelectedOriginalEdge l b c hbc e f 0).1=(cleanSelectedOriginalEdge l b c hbc e f 1).1 at hh
      rw [cleanSelectedOriginalEdge_zero,cleanSelectedOriginalEdge_one] at hh
      exact (hbc hh).elim
    · change (cleanSelectedOriginalEdge l b c hbc e f 1).1=(cleanSelectedOriginalEdge l b c hbc e f 0).1 at hh
      rw [cleanSelectedOriginalEdge_zero,cleanSelectedOriginalEdge_one] at hh
      exact (hbc hh.symm).elim
    · rfl
  have hcard : Nat.card {j : Fin 2 // (cleanGramStrandSetoid τ low s P₀).r (anchor i) (anchor j)}=1:=by
    let : Unique {j : Fin 2 // (cleanGramStrandSetoid τ low s P₀).r (anchor i) (anchor j)}:={
      default:=⟨i,(cleanGramStrandSetoid τ low s P₀).refl _⟩
      uniq:=fun j=>Subtype.ext (hc i j.val j.property).symm }
    exact Nat.card_unique
  rw [clean_pendant_component_card τ l s b c hbc e f side π P hP anchor ha hstop,hcard]

/-- Every physical component away from the two selected original
components has exactly the same number of original clean cells. -/
theorem clean_pendant_other_component_card (a : CleanGramEdge τ low s P₀)
    (hother : ∀j,¬(cleanGramStrandSetoid τ low s P₀).r a (anchor j)) :
    cleanGramStrandLength τ up s Q (E (.inl a))=cleanGramStrandLength τ low s P₀ a := by
  let : IsEmpty {j : Fin 2 // (cleanGramStrandSetoid τ low s P₀).r a (anchor j)}:=
    ⟨fun j=>hother j.val j.property⟩
  rw [clean_pendant_component_card τ l s b c hbc e f side π P hP anchor ha hstop]
  simp
end Components
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end
