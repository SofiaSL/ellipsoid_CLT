import graph.offdiag.schur.open.clean_row_fibers
import graph.offdiag.schur.two.walk_clean_pendant_components
import graph.offdiag.schur.clean.strand_distinct
import graph.finite.row_slot_substitution_no_return
import graph.offdiag.schur.clean.run_units
import graph.finite.involution

/-!
# Clean pendant mate

This module collects the following parts, each in its own section:

- `clean_end_guards`: Genuine endpoint continuation guards for same-copy OPEN clean insertion. Physical supports and all-source no-return are computed from actual original mates, including both terminal gaps.
- `clean_selected_ends`: Literal selected-end decoder for a same-copy OPEN insertion. The original edge and its physical endpoint are read directly from the chronologically ordered Boundary, with all old source colors retaine
- `clean_pendant_steps`: The literal selected endpoint replacement adds one pendant cell at an actual stopped end of each of the two original strands. The stopped condition refers to genuine chronological neighbors, not a com
- `clean_pendant_components`: The actual old/fresh carrier identifies the real component relation with the literal pendant extension. All component equivalences and cardinality changes therefore follow from the original generators
- `clean_pendant_mate`: The actual strand quotient equivalence preserves the original mate pairing, including both freshly attached original cells.
-/

/-! ## `clean_end_guards` -/

section

/-! Genuine endpoint continuation guards for same-copy OPEN clean
insertion. Physical supports and all-source no-return are computed from
actual original mates, including both terminal gaps. -/
open scoped Classical
namespace EllipsoidFitting.Graph
namespace CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}
section Guards
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv τ l s b n P
local notation "Q" => openCleanRaw τ l s b B.layout B.side π P
local notation "E" => openCleanEdgeCarrierEquiv τ l s b B.layout B.side π P
include hP

theorem openClean_rowPairGood_old_iff (v w : Row τ low) :
    CleanGramRowPairGood τ up s Q (openCleanOldRowMap τ l b B v) (openCleanOldRowMap τ l b B w)↔
      CleanGramRowPairGood τ low s P₀ v w := by
  have hc : (quotientPhysicalSupport (rowSetoid τ up s Q) (Quotient.mk _ (openCleanOldRowMap τ l b B v))).card=
      (quotientPhysicalSupport (rowSetoid τ low s P₀) (Quotient.mk _ v)).card := by
    rw [←physicalSupport_natCard,←physicalSupport_natCard]
    exact openClean_old_rowFiber_card τ l s b B π P hP v
  have hn : openCleanOldRowMap τ l b B w≠openCleanOldRowMap τ l b B v↔w≠v:=by
    constructor
    · intro h he;exact h (congrArg (openCleanOldRowMap τ l b B) he)
    · intro h he;exact h (openClean_oldRowMap_injective τ l b B he)
  unfold CleanGramRowPairGood
  rw [hc,hn,openClean_noReturn_old_iff τ l s b B π P hP v,
    openClean_noReturn_old_iff τ l s b B π P hP w]

theorem openClean_rowPairGood_fresh (j : Fin 2) :
    CleanGramRowPairGood τ up s Q (openCleanFreshRow τ l b B j) (openCleanFreshRow τ l b B j.rev) := by
  refine ⟨⟨?_,?_⟩,openClean_noReturn_fresh τ l s b B π P hP j,
    openClean_noReturn_fresh τ l s b B π P hP j.rev⟩
  · rw [←physicalSupport_natCard]
    exact openClean_fresh_rowFiber_card τ l s b B π P hP j
  · intro h
    have he:=openClean_freshRow_injective τ l b B h
    fin_cases j <;> norm_num at he

omit hP in
noncomputable def openCleanSelectedRow (j : Fin 2) : Row τ low:=
  factorRow τ low (slotEquiv τ l s b n
    (StationaryGramSource.OpenClean.endpointSlot (retainedDegree τ l s b) (B.endpoint j) 0)).1

omit hP in
omit [Fintype I] in
theorem openClean_fresh_end_row_state (j t : Fin 2) :
    cleanGramCellEndRow τ up s Q (E (.inr j),gramCorePathSidePerm (B.side j) t)=
      if t=0 then openCleanOldRowMap τ l b B (openCleanSelectedRow τ l s b B j)
      else openCleanFreshRow τ l b B j := by
  have h:=openClean_new_slot_row_state τ l s b B j t 0
  rw [openCleanNewSlots_state,TwoWalk.gramEdgeSlot_endpoint_row] at h
  exact h

omit hP in
omit [Fintype I] in
theorem openClean_fresh_end_mate_state (j t : Fin 2) :
    cleanGramCellEndMate τ up s Q (E (.inr j),gramCorePathSidePerm (B.side j) t)=
      (E (.inr j.rev),gramCorePathSidePerm (B.side j.rev) t) := by
  have h0 : cleanGramCellEndMate τ up s Q (E (.inr 0),gramCorePathSidePerm (B.side 0) t)=
      (E (.inr 1),gramCorePathSidePerm (B.side 1) t) := by
    unfold cleanGramCellEndMate
    rw [openCleanEdgeCarrier_mate_fresh,openCleanEdgeCarrier_data_fresh_zero]
    apply Prod.ext
    · rfl
    · change gramCorePathSidePerm (B.side 1)
        ((gramCorePathSidePerm (B.side 0)).symm (gramCorePathSidePerm (B.side 0) t))=_
      rw [Equiv.symm_apply_apply]
  fin_cases j
  · exact h0
  · have hh:=congrArg (cleanGramCellEndMate τ up s Q) h0
    rw [cleanGramCellEndMate_involutive] at hh
    exact hh.symm

theorem openClean_goodEnd_fresh_internal (j : Fin 2) :
    CleanGramGoodEnd τ up s Q (E (.inr j),gramCorePathSidePerm (B.side j) 1) := by
  rw [cleanGramGoodEnd_eq_rowPair,openClean_fresh_end_mate_state,
    openClean_fresh_end_row_state,openClean_fresh_end_row_state]
  simp only [show (1 : Fin 2)≠0 by decide,ite_false]
  exact openClean_rowPairGood_fresh τ l s b B π P hP j

theorem openClean_goodEnd_fresh_outer_iff (j : Fin 2) :
    CleanGramGoodEnd τ up s Q (E (.inr j),gramCorePathSidePerm (B.side j) 0)↔
      CleanGramRowPairGood τ low s P₀ (openCleanSelectedRow τ l s b B j)
        (openCleanSelectedRow τ l s b B j.rev) := by
  rw [cleanGramGoodEnd_eq_rowPair,openClean_fresh_end_mate_state,
    openClean_fresh_end_row_state,openClean_fresh_end_row_state]
  simp only [ite_true]
  exact openClean_rowPairGood_old_iff τ l s b B π P hP _ _

omit [Fintype I] in
theorem openClean_old_end_rows_not_selected (a : CleanGramEdge τ low s P₀) (t : Fin 2)
    (hs : ¬StationaryGramSource.OpenClean.SelectedSlot (retainedDegree τ l s b) B
      ((slotEquiv τ l s b n).symm (gramEdgeSlot τ low s a.val 0 t))) :
    cleanGramCellEndRow τ up s Q (E (.inl a),t)=
      openCleanOldRowMap τ l b B (cleanGramCellEndRow τ low s P₀ (a,t)) ∧
    cleanGramCellEndRow τ up s Q (cleanGramCellEndMate τ up s Q (E (.inl a),t))=
      openCleanOldRowMap τ l b B (cleanGramCellEndRow τ low s P₀ (cleanGramCellEndMate τ low s P₀ (a,t))) := by
  let z:=(slotEquiv τ l s b n).symm (gramEdgeSlot τ low s a.val 0 t)
  have hz : slotEquiv τ l s b n z=gramEdgeSlot τ low s a.val 0 t:=Equiv.apply_symm_apply _ _
  have hm : ¬StationaryGramSource.OpenClean.SelectedSlot (retainedDegree τ l s b) B (P.val z):=
    fun h=>hs ((StationaryGramSource.OpenClean.crossMates_selected (retainedDegree τ l s b) B P hP z).mp h)
  have hrow:=openClean_old_slot_row_not_selected τ l s b B z hs
  rw [←openCleanOldSlots_chart] at hrow
  rw [hz,openCleanOldSlots_edge,TwoWalk.gramEdgeSlot_endpoint_row,TwoWalk.gramEdgeSlot_endpoint_row] at hrow
  refine ⟨hrow,?_⟩
  have hmate:=openClean_old_slot_row_not_selected τ l s b B (P.val z) hm
  rw [←openCleanOldSlots_chart] at hmate
  rw [←rawPairingEquiv_mate τ l s b n P z,hz] at hmate
  calc
    cleanGramCellEndRow τ up s Q (cleanGramCellEndMate τ up s Q (E (.inl a),t))=
        factorRow τ up ((Q).val (gramEdgeSlot τ up s (E (.inl a)).val 0 t)).1:=
      cleanGramCellEndMateRow_eq_slotMate τ up s Q (E (.inl a)) t 0
    _=factorRow τ up (openCleanOldSlots τ l s b B.layout ((P₀).val (gramEdgeSlot τ low s a.val 0 t))).1:=by
      change factorRow τ up ((Q).val (gramEdgeSlot τ up s (openCleanOldEdge l b B.layout a.val) 0 t)).1=_
      rw [←openCleanOldSlots_edge,openCleanOldSlots_mate]
    _=openCleanOldRowMap τ l b B (factorRow τ low ((P₀).val (gramEdgeSlot τ low s a.val 0 t)).1):=hmate
    _=openCleanOldRowMap τ l b B
        (cleanGramCellEndRow τ low s P₀ (cleanGramCellEndMate τ low s P₀ (a,t))):=by
      rw [←cleanGramCellEndMateRow_eq_slotMate τ low s P₀ a t 0]

theorem openClean_goodEnd_old_not_selected_iff (a : CleanGramEdge τ low s P₀) (t : Fin 2)
    (hs : ¬StationaryGramSource.OpenClean.SelectedSlot (retainedDegree τ l s b) B
      ((slotEquiv τ l s b n).symm (gramEdgeSlot τ low s a.val 0 t))) :
    CleanGramGoodEnd τ up s Q (E (.inl a),t)↔CleanGramGoodEnd τ low s P₀ (a,t) := by
  have hr:=openClean_old_end_rows_not_selected τ l s b B π P hP a t hs
  rw [cleanGramGoodEnd_eq_rowPair,cleanGramGoodEnd_eq_rowPair,hr.1,hr.2]
  exact openClean_rowPairGood_old_iff τ l s b B π P hP _ _
end Guards
end CompressedLiftGram.SchurSourcePhysical.Stationary
end EllipsoidFitting.Graph

end

/-! ## `clean_selected_ends` -/

section

/-! Literal selected-end decoder for a same-copy OPEN insertion. The
original edge and its physical endpoint are read directly from the
chronologically ordered Boundary, with all old source colors retained. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}

noncomputable def openCleanSelectedOriginalEdge (l : I→ℕ) (b : I)
    (B : FiniteOpenDoubleGap.Boundary n) (j : Fin 2) : OriginalGramEdge (setLength l b n):=
  ⟨b,⟨(B.endpoint j).1.val,by simpa only [setLength_same] using (B.endpoint j).1.isLt⟩⟩

omit [Fintype I] in
theorem openClean_endpointSlot_actual (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (e : Fin n) (t u : Fin 2) :
    slotEquiv τ l s b n (StationaryGramSource.OpenClean.endpointSlot (retainedDegree τ l s b) (e,t) u)=
      gramEdgeSlot τ (setLength l b n) s
        ⟨b,⟨e.val,by simpa only [setLength_same] using e.isLt⟩⟩ u t:=by
  fin_cases t <;> fin_cases u <;> rfl

omit [Fintype I] in
theorem openClean_selectedSlot_actual (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (B : FiniteOpenDoubleGap.Boundary n) (j u : Fin 2) :
    slotEquiv τ l s b n
      (StationaryGramSource.OpenClean.endpointSlot (retainedDegree τ l s b) (B.endpoint j) u)=
      gramEdgeSlot τ (setLength l b n) s (openCleanSelectedOriginalEdge l b B j) u (B.side j):=by
  exact openClean_endpointSlot_actual τ l s b (B.endpoint j).1 (B.endpoint j).2 u

omit [Fintype I] in
theorem openClean_selected_end_iff (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (B : FiniteOpenDoubleGap.Boundary n)
    (a : OriginalGramEdge (setLength l b n)) (t : Fin 2) :
    StationaryGramSource.OpenClean.SelectedSlot (retainedDegree τ l s b) B
      ((slotEquiv τ l s b n).symm (gramEdgeSlot τ (setLength l b n) s a 0 t))↔
      ∃j : Fin 2,a=openCleanSelectedOriginalEdge l b B j ∧t=B.side j:=by
  constructor
  · rintro ⟨j,u,he⟩
    have hh:=congrArg (slotEquiv τ l s b n) he
    rw [openClean_selectedSlot_actual,Equiv.apply_symm_apply] at hh
    have hd:=TwoWalk.gramEdgeSlot_all_injective τ (setLength l b n) s hh
    exact ⟨j,hd.1,hd.2.2⟩
  · rintro ⟨j,rfl,rfl⟩
    refine ⟨j,0,?_⟩
    apply (slotEquiv τ l s b n).injective
    rw [Equiv.apply_symm_apply,openClean_selectedSlot_actual]
section SelectedGuards
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv τ l s b n P
local notation "Q" => openCleanRaw τ l s b B.layout B.side π P
local notation "E" => openCleanEdgeCarrierEquiv τ l s b B.layout B.side π P

omit [Fintype I] in
theorem openClean_selectedRow_port (j u : Fin 2) :
    openCleanSelectedRow τ l s b B j=
      factorRow τ low (slotEquiv τ l s b n
        (StationaryGramSource.OpenClean.endpointSlot (retainedDegree τ l s b) (B.endpoint j) u)).1 := by
  rw [openCleanSelectedRow,←slotRow_chart,←slotRow_chart]
  apply congrArg (rowEquiv τ l b n)
  rw [StationaryGramSource.OpenClean.factorRow_endpoint,StationaryGramSource.OpenClean.factorRow_endpoint]

omit [Fintype I] in
theorem openClean_selectedRow_eq_physical (j : Fin 2) :
    openCleanSelectedRow τ l s b B j=rowEquiv τ l b n
      (Sum.inr (FiniteOpenDoubleGap.endpointIndex (B.endpoint j))):=by
  rw [openCleanSelectedRow,←slotRow_chart,StationaryGramSource.OpenClean.factorRow_endpoint]

include hP

omit [Fintype I] in
theorem openClean_selected_end_row_charts (a : CleanGramEdge τ low s P₀) (j : Fin 2)
    (ha : a.val=openCleanSelectedOriginalEdge l b B j) :
    cleanGramCellEndRow τ low s P₀ (a,B.side j)=openCleanSelectedRow τ l s b B j ∧
    cleanGramCellEndRow τ low s P₀ (cleanGramCellEndMate τ low s P₀ (a,B.side j))=
      openCleanSelectedRow τ l s b B j.rev ∧
    cleanGramCellEndRow τ up s Q (E (.inl a),B.side j)=openCleanFreshRow τ l b B j ∧
    cleanGramCellEndRow τ up s Q (cleanGramCellEndMate τ up s Q (E (.inl a),B.side j))=
      openCleanFreshRow τ l b B j.rev := by
  obtain ⟨v,hv⟩:=hP j 0
  have hz : slotEquiv τ l s b n
      (StationaryGramSource.OpenClean.endpointSlot (retainedDegree τ l s b) (B.endpoint j) 0)=
        gramEdgeSlot τ low s a.val 0 (B.side j):=by
    rw [openClean_selectedSlot_actual,←ha]
  have hm : (P₀).val (gramEdgeSlot τ low s a.val 0 (B.side j))=
      slotEquiv τ l s b n
        (StationaryGramSource.OpenClean.endpointSlot (retainedDegree τ l s b) (B.endpoint j.rev) v) := by
    have h:=rawPairingEquiv_mate τ l s b n P
      (StationaryGramSource.OpenClean.endpointSlot (retainedDegree τ l s b) (B.endpoint j) 0)
    rw [hz,hv] at h
    exact h
  have hl : cleanGramCellEndRow τ low s P₀ (a,B.side j)=openCleanSelectedRow τ l s b B j := by
    have h:=congrArg (fun z : GlobalSlots (sectorDegree τ low s)=>factorRow τ low z.1) hz
    rw [TwoWalk.gramEdgeSlot_endpoint_row] at h
    exact h.symm
  have hlm : cleanGramCellEndRow τ low s P₀ (cleanGramCellEndMate τ low s P₀ (a,B.side j))=
      openCleanSelectedRow τ l s b B j.rev := by
    rw [cleanGramCellEndMateRow_eq_slotMate τ low s P₀ a (B.side j) 0,hm]
    exact (openClean_selectedRow_port τ l s b B j.rev v).symm
  have hu : cleanGramCellEndRow τ up s Q (E (.inl a),B.side j)=openCleanFreshRow τ l b B j := by
    have h:=openClean_old_slot_row_selected τ l s b B j 0
    rw [←openCleanOldSlots_chart,hz,openCleanOldSlots_edge,TwoWalk.gramEdgeSlot_endpoint_row] at h
    exact h
  refine ⟨hl,hlm,hu,?_⟩
  calc
    cleanGramCellEndRow τ up s Q (cleanGramCellEndMate τ up s Q (E (.inl a),B.side j))=
        factorRow τ up ((Q).val (gramEdgeSlot τ up s (E (.inl a)).val 0 (B.side j))).1:=
      cleanGramCellEndMateRow_eq_slotMate τ up s Q (E (.inl a)) (B.side j) 0
    _=factorRow τ up (openCleanOldSlots τ l s b B.layout ((P₀).val (gramEdgeSlot τ low s a.val 0 (B.side j)))).1:=by
      change factorRow τ up ((Q).val (gramEdgeSlot τ up s (openCleanOldEdge l b B.layout a.val) 0 (B.side j))).1=_
      rw [←openCleanOldSlots_edge,openCleanOldSlots_mate]
    _=factorRow τ up (openCleanOldSlots τ l s b B.layout (slotEquiv τ l s b n
        (StationaryGramSource.OpenClean.endpointSlot (retainedDegree τ l s b) (B.endpoint j.rev) v))).1:=by rw [hm]
    _=openCleanFreshRow τ l b B j.rev:=by
      rw [openCleanOldSlots_chart]
      exact openClean_old_slot_row_selected τ l s b B j.rev v

theorem openClean_goodEnd_old_selected (a : CleanGramEdge τ low s P₀) (t : Fin 2)
    (hs : StationaryGramSource.OpenClean.SelectedSlot (retainedDegree τ l s b) B
      ((slotEquiv τ l s b n).symm (gramEdgeSlot τ low s a.val 0 t))) :
    CleanGramGoodEnd τ up s Q (E (.inl a),t) := by
  obtain ⟨j,ha,ht⟩:=(openClean_selected_end_iff τ l s b B a.val t).mp hs
  rw [ht,cleanGramGoodEnd_eq_rowPair]
  have h:=openClean_selected_end_row_charts τ l s b B π P hP a j ha
  rw [h.2.2.1,h.2.2.2]
  exact openClean_rowPairGood_fresh τ l s b B π P hP j

theorem openClean_goodEnd_fresh_outer_selected_iff (a : CleanGramEdge τ low s P₀) (j : Fin 2)
    (ha : a.val=openCleanSelectedOriginalEdge l b B j) :
    CleanGramGoodEnd τ up s Q (E (.inr j),gramCorePathSidePerm (B.side j) 0)↔
      CleanGramGoodEnd τ low s P₀ (a,B.side j) := by
  rw [openClean_goodEnd_fresh_outer_iff τ l s b B π P hP j,cleanGramGoodEnd_eq_rowPair]
  have h:=openClean_selected_end_row_charts τ l s b B π P hP a j ha
  rw [h.1,h.2.1]
omit [Fintype I] in
/-- Literal selected endpoint cross-mates identify the actual clean
mate and its endpoint direction. -/
theorem openClean_selected_anchor_mate
    (anchor : Fin 2→ CleanGramEdge τ low s P₀)
    (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j) (j : Fin 2) :
    cleanGramEdgeMate τ low s P₀ (anchor j)=anchor j.rev ∧
      (cleanGramCellData τ low s P₀ (anchor j)).2 (B.side j)=B.side j.rev:=by
  obtain ⟨v,hv⟩:=hP j 0
  have hh:=rawPairingEquiv_mate τ l s b n P
    (StationaryGramSource.OpenClean.endpointSlot (retainedDegree τ l s b) (B.endpoint j) 0)
  rw [openClean_selectedSlot_actual,hv,openClean_selectedSlot_actual,←ha j,←ha j.rev] at hh
  have hs:=cleanGramCellData_spec τ low s P₀ (anchor j) 0 (B.side j)
  have he:=TwoWalk.gramEdgeSlot_all_injective τ low s (hs.symm.trans hh)
  exact ⟨Subtype.ext he.1,he.2.2⟩

/-- Even in one copy the two selected actual components are distinct:
they are genuine mates, and a guarded strand cannot be self-paired. -/
theorem openClean_selected_anchor_classes_injective
    (anchor : Fin 2→ CleanGramEdge τ low s P₀)
    (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j) :
    ∀i j,(cleanGramStrandSetoid τ low s P₀).r (anchor i) (anchor j)→ i=j:=by
  intro i j h
  by_cases hij : i=j
  · exact hij
  have hj : j=i.rev:=by
    fin_cases i <;> fin_cases j <;> simp_all
  subst j
  apply False.elim
  apply cleanGramStrand_not_related_mate τ low s P₀ (anchor i)
  rw [(openClean_selected_anchor_mate τ l s b B P hP anchor ha i).1]
  exact h

omit [Fintype I] in
/-- The actual nonsingleton-row domain excludes the equal-gap cap.
The excluded branch is detected by the true selected clean cell, not
by an externally supplied gap mask. -/
theorem openClean_distinct_gaps_of_noSingleton
    (hrows : NoSingletonPhysicalRows τ low s P₀)
    (a : CleanGramEdge τ low s P₀) (ha : a.val=openCleanSelectedOriginalEdge l b B 0) :
    B.layout.leftGap≠B.layout.rightGap:=by
  change FiniteOpenDoubleGap.endpointIndex (B.endpoint 0)≠
    FiniteOpenDoubleGap.endpointIndex (B.endpoint 1)
  intro he
  have hr:=openClean_selected_end_row_charts τ l s b B (Equiv.refl _) P hP a 0 ha
  simp only [show (0 : Fin 2).rev=1 by decide] at hr
  have hn:=cleanGramCellEndRow_mate_ne_of_noSingleton τ low s P₀ hrows (a,B.side 0)
  apply hn
  rw [hr.1,hr.2.1,openClean_selectedRow_eq_physical,openClean_selectedRow_eq_physical]
  change rowEquiv τ l b n (Sum.inr (FiniteOpenDoubleGap.endpointIndex (B.endpoint 1)))=
    rowEquiv τ l b n (Sum.inr (FiniteOpenDoubleGap.endpointIndex (B.endpoint 0)))
  rw [he]

end SelectedGuards
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_pendant_steps` -/

section

/-! The literal selected endpoint replacement adds one pendant cell at
an actual stopped end of each of the two original strands. The stopped
condition refers to genuine chronological neighbors, not a component
or quotient decoder. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}

private theorem finTwo_zero_or_one (u : Fin 2) : u=0 ∨u=1:=by
  fin_cases u <;> simp
section Pendant
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv τ l s b n P
local notation "Q" => openCleanRaw τ l s b B.layout B.side π P
local notation "E" => openCleanEdgeCarrierEquiv τ l s b B.layout B.side π P
local notation "SelectedEnd" => fun (a : CleanGramEdge τ low s P₀) (t : Fin 2)=>
  StationaryGramSource.OpenClean.SelectedSlot (retainedDegree τ l s b) B
    (Equiv.symm (slotEquiv τ l s b n) (gramEdgeSlot τ low s (Subtype.val a) 0 t))

variable (anchor : Fin 2→ CleanGramEdge τ (setLength l b n) s
    (rawPairingEquiv τ l s b n P))
  (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
  (hstop : ∀j (d : CleanGramEdge τ (setLength l b n) s
      (rawPairingEquiv τ l s b n P)),
    ¬(CleanGramGoodEnd τ (setLength l b n) s
        (rawPairingEquiv τ l s b n P) (anchor j,B.side j) ∧
      gramChronologicalNeighbor (setLength l b n) (anchor j).val (B.side j)=some d.val))

include hP ha hstop
private theorem stopped_selected_shared_false (a d : CleanGramEdge τ low s P₀) (t r : Fin 2)
    (hs : SelectedEnd a t) (hG : CleanGramGoodEnd τ low s P₀ (a,t))
    (hr : cleanGramCellEndRow τ low s P₀ (a,t)=cleanGramCellEndRow τ low s P₀ (d,r))
    (hne : a≠d) : False := by
  obtain ⟨j,haj,ht⟩:=(openClean_selected_end_iff τ l s b B a.val t).mp hs
  have he : a=anchor j:=Subtype.ext (haj.trans (ha j).symm)
  have hn:=gramEndpointRow_eq_other_edge τ low a.val d.val t r hr
    (fun h=>hne (Subtype.ext h))
  exact hstop j d ⟨by simpa only [he,ht] using hG,by simpa only [he,ht] using hn.1⟩

omit hstop in
omit [Fintype I] in
private theorem selectedRow_injective
    (hrows : NoSingletonPhysicalRows τ low s P₀) :
    Function.Injective (openCleanSelectedRow τ l s b B):=by
  have hg:=openClean_distinct_gaps_of_noSingleton τ l s b B P hP hrows (anchor 0) (ha 0)
  change FiniteOpenDoubleGap.endpointIndex (B.endpoint 0)≠
    FiniteOpenDoubleGap.endpointIndex (B.endpoint 1) at hg
  intro i j h
  rw [openClean_selectedRow_eq_physical,openClean_selectedRow_eq_physical] at h
  have he:=Sum.inr.inj ((rowEquiv τ l b n).injective h)
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hg he).elim
  · exact (hg he.symm).elim
  · rfl

omit hstop in
private theorem upper_old_selected_shared_false (a d : CleanGramEdge τ low s P₀) (t r : Fin 2)
    (hs : SelectedEnd a t)
    (hr : cleanGramCellEndRow τ up s Q (E (.inl a),t)=
      cleanGramCellEndRow τ up s Q (E (.inl d),r)) (hne : a≠d) : False := by
  obtain ⟨j,haj,ht⟩:=(openClean_selected_end_iff τ l s b B a.val t).mp hs
  have hu:=(openClean_selected_end_row_charts τ l s b B π P hP a j haj).2.2.1
  rw [ht,hu] at hr
  by_cases hd : SelectedEnd d r
  · obtain ⟨i,hdi,hi⟩:=(openClean_selected_end_iff τ l s b B d.val r).mp hd
    have hv:=(openClean_selected_end_row_charts τ l s b B π P hP d i hdi).2.2.1
    rw [hi,hv] at hr
    have hji:=openClean_freshRow_injective τ l b B hr
    exact hne (Subtype.ext (haj.trans (by rw [hji];exact hdi.symm)))
  · have hv:=(openClean_old_end_rows_not_selected τ l s b B π P hP d r hd).1
    rw [hv] at hr
    exact openClean_oldRowMap_ne_fresh τ l b B _ j hr.symm

/-- Every old chronological generator is retained, and no old generator
is introduced when the selected ends are actual stops. -/
theorem openClean_pendant_old_step_iff (a d : CleanGramEdge τ low s P₀) :
    CleanGramStrandStep τ up s Q (E (.inl a)) (E (.inl d))↔
      CleanGramStrandStep τ low s P₀ a d := by
  constructor
  · intro h
    obtain ⟨t,r,hG,hr,hne⟩:=(cleanGramStrandStep_iff_endpoint_row τ up s Q _ _).mp h
    have had : a≠d:=fun he=>hne (congrArg (fun z=>E (.inl z)) he)
    have hs : ¬SelectedEnd a t:=fun hs=>upper_old_selected_shared_false τ l s b B π P hP anchor ha a d t r hs hr had
    have hd : ¬SelectedEnd d r:=fun hd=>upper_old_selected_shared_false τ l s b B π P hP anchor ha d a r t hd hr.symm had.symm
    have haR:=(openClean_old_end_rows_not_selected τ l s b B π P hP a t hs).1
    have hdR:=(openClean_old_end_rows_not_selected τ l s b B π P hP d r hd).1
    rw [haR,hdR] at hr
    exact (cleanGramStrandStep_iff_endpoint_row τ low s P₀ a d).mpr
      ⟨t,r,(openClean_goodEnd_old_not_selected_iff τ l s b B π P hP a t hs).mp hG,
        openClean_oldRowMap_injective τ l b B hr,had⟩
  · intro h
    obtain ⟨t,r,hG,hr,hne⟩:=(cleanGramStrandStep_iff_endpoint_row τ low s P₀ a d).mp h
    have hn:=gramEndpointRow_eq_other_edge τ low a.val d.val t r hr (fun he=>hne (Subtype.ext he))
    have hD : CleanGramGoodEnd τ low s P₀ (d,r):=by
      rw [hn.2]
      exact cleanGramGoodEnd_neighbor τ low s P₀ t hn.1 hG
    have hs : ¬SelectedEnd a t:=fun hs=>stopped_selected_shared_false τ l s b B P hP anchor ha hstop a d t r hs hG hr hne
    have hd : ¬SelectedEnd d r:=fun hd=>stopped_selected_shared_false τ l s b B P hP anchor ha hstop d a r t hd hD hr.symm hne.symm
    refine (cleanGramStrandStep_iff_endpoint_row τ up s Q _ _).mpr ⟨t,r,?_,?_,?_⟩
    · exact (openClean_goodEnd_old_not_selected_iff τ l s b B π P hP a t hs).mpr hG
    · rw [(openClean_old_end_rows_not_selected τ l s b B π P hP a t hs).1,
        (openClean_old_end_rows_not_selected τ l s b B π P hP d r hd).1,hr]
    · intro he
      exact hne (Sum.inl.inj ((E).injective he))

/-- A fresh internal endpoint attaches to its genuine selected old cell;
the outer endpoint has no continuation because the lower end stopped. -/
theorem openClean_pendant_fresh_old_step_iff (j : Fin 2) (a : CleanGramEdge τ low s P₀) :
    CleanGramStrandStep τ up s Q (E (.inr j)) (E (.inl a))↔a=anchor j := by
  constructor
  · intro h
    obtain ⟨t,r,hG,hr,hne⟩:=(cleanGramStrandStep_iff_endpoint_row τ up s Q _ _).mp h
    let u : Fin 2:=(gramCorePathSidePerm (B.side j)).symm t
    have ht : t=gramCorePathSidePerm (B.side j) u:=(Equiv.apply_symm_apply _ _).symm
    rw [ht] at hr hG
    rcases finTwo_zero_or_one u with hu|hu
    · rw [hu] at hr hG
      rw [openClean_fresh_end_row_state] at hr
      simp only [ite_true] at hr
      by_cases hs : SelectedEnd a r
      · obtain ⟨i,hai,hi⟩:=(openClean_selected_end_iff τ l s b B a.val r).mp hs
        have hv:=(openClean_selected_end_row_charts τ l s b B π P hP a i hai).2.2.1
        rw [hi,hv] at hr
        exact (openClean_oldRowMap_ne_fresh τ l b B _ _ hr).elim
      · have hv:=(openClean_old_end_rows_not_selected τ l s b B π P hP a r hs).1
        rw [hv] at hr
        have hrow:=openClean_oldRowMap_injective τ l b B hr
        by_cases he : a=anchor j
        · exact he
        · have hg:=(openClean_goodEnd_fresh_outer_selected_iff τ l s b B π P hP (anchor j) j (ha j)).mp hG
          have hstart:=(openClean_selected_end_row_charts τ l s b B π P hP (anchor j) j (ha j)).1
          have hshared : cleanGramCellEndRow τ low s P₀ (anchor j,B.side j)=cleanGramCellEndRow τ low s P₀ (a,r):=
            hstart.trans hrow
          have hn:=gramEndpointRow_eq_other_edge τ low (anchor j).val a.val (B.side j) r hshared
            (fun hh=>he (Subtype.ext hh).symm)
          exact (hstop j a ⟨hg,hn.1⟩).elim
    · rw [hu] at hr hG
      rw [openClean_fresh_end_row_state] at hr
      simp only [show (1 : Fin 2)≠0 by decide,ite_false] at hr
      by_cases hs : SelectedEnd a r
      · obtain ⟨i,hai,hi⟩:=(openClean_selected_end_iff τ l s b B a.val r).mp hs
        have hv:=(openClean_selected_end_row_charts τ l s b B π P hP a i hai).2.2.1
        rw [hi,hv] at hr
        have hji:=openClean_freshRow_injective τ l b B hr
        apply Subtype.ext
        exact hai.trans (by rw [←hji];exact (ha j).symm)
      · have hv:=(openClean_old_end_rows_not_selected τ l s b B π P hP a r hs).1
        rw [hv] at hr
        exact (openClean_oldRowMap_ne_fresh τ l b B _ _ hr.symm).elim
  · rintro rfl
    refine (cleanGramStrandStep_iff_endpoint_row τ up s Q _ _).mpr
      ⟨gramCorePathSidePerm (B.side j) 1,B.side j,openClean_goodEnd_fresh_internal τ l s b B π P hP j,?_,?_⟩
    · rw [openClean_fresh_end_row_state]
      simp only [show (1 : Fin 2)≠0 by decide,ite_false]
      exact ((openClean_selected_end_row_charts τ l s b B π P hP (anchor j) j (ha j)).2.2.1).symm
    · intro he
      have hh:=(E).injective he
      cases hh

/-- The two new cells are paired by the original Wick involution, but
are never chronological neighbors of one another. -/
theorem openClean_pendant_fresh_step_false
    (hrows : NoSingletonPhysicalRows τ low s P₀) (i j : Fin 2) :
    ¬CleanGramStrandStep τ up s Q (E (.inr i)) (E (.inr j)) := by
  intro h
  obtain ⟨t,r,hG,hr,hne⟩:=(cleanGramStrandStep_iff_endpoint_row τ up s Q _ _).mp h
  let u : Fin 2:=(gramCorePathSidePerm (B.side i)).symm t
  let v : Fin 2:=(gramCorePathSidePerm (B.side j)).symm r
  have ht : t=gramCorePathSidePerm (B.side i) u:=(Equiv.apply_symm_apply _ _).symm
  have hv : r=gramCorePathSidePerm (B.side j) v:=(Equiv.apply_symm_apply _ _).symm
  rw [ht,hv,openClean_fresh_end_row_state,openClean_fresh_end_row_state] at hr
  have hij : i≠j:=fun he=>hne (congrArg (fun z=>E (.inr z)) he)
  rcases finTwo_zero_or_one u with hu|hu <;> rcases finTwo_zero_or_one v with hw|hw
    <;> simp only [hu,hw,ite_true,show (1 : Fin 2)≠0 by decide,ite_false] at hr
  · exact hij (selectedRow_injective τ l s b B P hP anchor ha hrows
      (openClean_oldRowMap_injective τ l b B hr))
  · exact openClean_oldRowMap_ne_fresh τ l b B _ _ hr
  · exact openClean_oldRowMap_ne_fresh τ l b B _ _ hr.symm
  · exact hij (openClean_freshRow_injective τ l b B hr)
end Pendant
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_pendant_components` -/

section

/-! The actual old/fresh carrier identifies the real component relation
with the literal pendant extension. All component equivalences and
cardinality changes therefore follow from the original generators. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}
section Components
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv τ l s b n P
local notation "Q" => openCleanRaw τ l s b B.layout B.side π P
local notation "E" => openCleanEdgeCarrierEquiv τ l s b B.layout B.side π P
local notation "R" => CleanGramStrandStep τ low s P₀
variable (anchor : Fin 2→ CleanGramEdge τ (setLength l b n) s
    (rawPairingEquiv τ l s b n P))
  (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
  (hstop : ∀j (d : CleanGramEdge τ (setLength l b n) s
      (rawPairingEquiv τ l s b n P)),
    ¬(CleanGramGoodEnd τ (setLength l b n) s
        (rawPairingEquiv τ l s b n P) (anchor j,B.side j) ∧
      gramChronologicalNeighbor (setLength l b n) (anchor j).val (B.side j)=some d.val))
variable (hrows : NoSingletonPhysicalRows τ (setLength l b n) s
    (rawPairingEquiv τ l s b n P))
include hP ha hstop hrows

private theorem openClean_pendant_generator_related (x y : CleanGramEdge τ low s P₀⊕Fin 2)
    (h : CleanGramStrandStep τ up s Q (E x) (E y)) :
    (PendantComponent.upperSetoid R anchor).r x y := by
  cases x with
  | inl a=>
    cases y with
    | inl d=>exact Relation.EqvGen.rel _ _ (PendantComponent.Step.old
        ((openClean_pendant_old_step_iff τ l s b B π P hP anchor ha hstop a d).mp h))
    | inr j=>
      have he:=(openClean_pendant_fresh_old_step_iff τ l s b B π P hP anchor ha hstop j a).mp h.symm
      subst a
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (PendantComponent.Step.attach j))
  | inr j=>
    cases y with
    | inl a=>
      have he:=(openClean_pendant_fresh_old_step_iff τ l s b B π P hP anchor ha hstop j a).mp h
      subst a
      exact Relation.EqvGen.rel _ _ (PendantComponent.Step.attach j)
    | inr i=>exact (openClean_pendant_fresh_step_false τ l s b B π P hP anchor ha hstop hrows j i h).elim

private theorem openClean_pendant_upper_le : cleanGramStrandSetoid τ up s Q≤
    Setoid.comap (E).symm (PendantComponent.upperSetoid R anchor) := by
  apply Setoid.eqvGen_le
  intro x y h
  exact openClean_pendant_generator_related τ l s b B π P hP anchor ha hstop hrows
    ((E).symm x) ((E).symm y) (by simpa only [Equiv.apply_symm_apply] using h)

private theorem openClean_pendant_lower_le : PendantComponent.upperSetoid R anchor≤
    Setoid.comap E (cleanGramStrandSetoid τ up s Q) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | old h=>
    exact Relation.EqvGen.rel _ _ ((openClean_pendant_old_step_iff τ l s b B π P hP anchor ha hstop _ _).mpr h)
  | attach j=>
    exact Relation.EqvGen.rel _ _ ((openClean_pendant_fresh_old_step_iff τ l s b B π P hP anchor ha hstop j (anchor j)).mpr rfl)

/-- The real generated strand relation agrees exactly with the pendant
relation on the literal old/fresh carrier. -/
theorem openClean_pendant_related_iff (x y : CleanGramEdge τ low s P₀⊕Fin 2) :
    (cleanGramStrandSetoid τ up s Q).r (E x) (E y)↔
      (PendantComponent.upperSetoid R anchor).r x y := by
  constructor
  · intro h
    have hh:=openClean_pendant_upper_le τ l s b B π P hP anchor ha hstop hrows h
    change (PendantComponent.upperSetoid R anchor).r ((E).symm (E x)) ((E).symm (E y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh
  · intro h
    exact openClean_pendant_lower_le τ l s b B π P hP anchor ha hstop hrows h

noncomputable def openCleanPendantCarrierQuotientEquiv :
    Quotient (PendantComponent.upperSetoid R anchor)≃CleanGramStrandClass τ up s Q:=
  Quotient.congr E (fun x y=>(openClean_pendant_related_iff τ l s b B π P hP anchor ha hstop hrows x y).symm)

/-- Actual upper strand classes are in bijection with actual lower
strand classes; neither the relation nor its inverse is supplied. -/
noncomputable def openCleanPendantStrandEquiv :
    CleanGramStrandClass τ up s Q≃CleanGramStrandClass τ low s P₀:=
  (openCleanPendantCarrierQuotientEquiv τ l s b B π P hP anchor ha hstop hrows).symm.trans
    (PendantComponent.quotientEquiv R anchor)

noncomputable def openCleanPendantComponentEquiv (a : CleanGramEdge τ low s P₀) :
    CleanGramStrandComponent τ up s Q (E (.inl a))≃
      CleanGramStrandComponent τ low s P₀ a⊕
        {j : Fin 2 // (cleanGramStrandSetoid τ low s P₀).r a (anchor j)} := by
  let F : {x : CleanGramEdge τ low s P₀⊕Fin 2 //
      (PendantComponent.upperSetoid R anchor).r (.inl a) x}≃
      CleanGramStrandComponent τ up s Q (E (.inl a)):=
    Equiv.subtypeEquiv E (fun x=>(openClean_pendant_related_iff τ l s b B π P hP anchor ha hstop hrows (.inl a) x).symm)
  exact F.symm.trans (PendantComponent.componentFiberEquiv R anchor a)

theorem openClean_pendant_component_card (a : CleanGramEdge τ low s P₀) :
    cleanGramStrandLength τ up s Q (E (.inl a))=
      cleanGramStrandLength τ low s P₀ a+
        Nat.card {j : Fin 2 // (cleanGramStrandSetoid τ low s P₀).r a (anchor j)} := by
  rw [←cleanGramStrandComponent_card,
    Nat.card_congr (openCleanPendantComponentEquiv τ l s b B π P hP anchor ha hstop hrows a),
    Nat.card_sum,cleanGramStrandComponent_card]

/-- Genuine mate separation excludes self-paired strands even in one copy,
so each selected actual component receives exactly one new cell. -/
theorem openClean_pendant_selected_component_card (i : Fin 2) :
    cleanGramStrandLength τ up s Q (E (.inl (anchor i)))=
      cleanGramStrandLength τ low s P₀ (anchor i)+1 := by
  have hc:=openClean_selected_anchor_classes_injective τ l s b B P hP anchor ha
  have hcard : Nat.card {j : Fin 2 // (cleanGramStrandSetoid τ low s P₀).r (anchor i) (anchor j)}=1:=by
    let : Unique {j : Fin 2 // (cleanGramStrandSetoid τ low s P₀).r (anchor i) (anchor j)}:={
      default:=⟨i,(cleanGramStrandSetoid τ low s P₀).refl _⟩
      uniq:=fun j=>Subtype.ext (hc i j.val j.property).symm }
    exact Nat.card_unique
  rw [openClean_pendant_component_card τ l s b B π P hP anchor ha hstop hrows,hcard]

/-- Every physical component away from the two selected original
components has exactly the same number of original clean cells. -/
theorem openClean_pendant_other_component_card (a : CleanGramEdge τ low s P₀)
    (hother : ∀j,¬(cleanGramStrandSetoid τ low s P₀).r a (anchor j)) :
    cleanGramStrandLength τ up s Q (E (.inl a))=cleanGramStrandLength τ low s P₀ a := by
  let : IsEmpty {j : Fin 2 // (cleanGramStrandSetoid τ low s P₀).r a (anchor j)}:=
    ⟨fun j=>hother j.val j.property⟩
  rw [openClean_pendant_component_card τ l s b B π P hP anchor ha hstop hrows]
  simp
end Components
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_pendant_mate` -/

section

/-! The actual strand quotient equivalence preserves the original
mate pairing, including both freshly attached original cells. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}
section Mate
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv τ l s b n P
local notation "Q" => openCleanRaw τ l s b B.layout B.side π P
local notation "E" => openCleanEdgeCarrierEquiv τ l s b B.layout B.side π P
variable (anchor : Fin 2→ CleanGramEdge τ (setLength l b n) s
    (rawPairingEquiv τ l s b n P))
  (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
  (hstop : ∀j (d : CleanGramEdge τ (setLength l b n) s
      (rawPairingEquiv τ l s b n P)),
    ¬(CleanGramGoodEnd τ (setLength l b n) s
        (rawPairingEquiv τ l s b n P) (anchor j,B.side j) ∧
      gramChronologicalNeighbor (setLength l b n) (anchor j).val (B.side j)=some d.val))
variable (hrows : NoSingletonPhysicalRows τ (setLength l b n) s
    (rawPairingEquiv τ l s b n P))
include hP ha hstop hrows
local notation "C" => openCleanPendantStrandEquiv τ l s b B π P hP anchor ha hstop hrows

@[simp] theorem openCleanPendantStrandEquiv_old (a : CleanGramEdge τ low s P₀) :
    C (Quotient.mk _ (E (.inl a)))=Quotient.mk _ a := by
  change PendantComponent.quotientEquiv (CleanGramStrandStep τ low s P₀) anchor
    ((openCleanPendantCarrierQuotientEquiv τ l s b B π P hP anchor ha hstop hrows).symm
      (Quotient.mk _ (E (.inl a))))=_
  rw [show (openCleanPendantCarrierQuotientEquiv τ l s b B π P hP anchor ha hstop hrows).symm
      (Quotient.mk _ (E (.inl a)))=Quotient.mk _ (.inl a) from
    (openCleanPendantCarrierQuotientEquiv τ l s b B π P hP anchor ha hstop hrows).symm_apply_apply (Quotient.mk _ (.inl a))]; rfl

@[simp] theorem openCleanPendantStrandEquiv_fresh (j : Fin 2) :
    C (Quotient.mk _ (E (.inr j)))=Quotient.mk _ (anchor j) := by
  change PendantComponent.quotientEquiv (CleanGramStrandStep τ low s P₀) anchor
    ((openCleanPendantCarrierQuotientEquiv τ l s b B π P hP anchor ha hstop hrows).symm
      (Quotient.mk _ (E (.inr j))))=_
  rw [show (openCleanPendantCarrierQuotientEquiv τ l s b B π P hP anchor ha hstop hrows).symm
      (Quotient.mk _ (E (.inr j)))=Quotient.mk _ (.inr j) from
    (openCleanPendantCarrierQuotientEquiv τ l s b B π P hP anchor ha hstop hrows).symm_apply_apply (Quotient.mk _ (.inr j))]; rfl

/-- The component bijection commutes with the true Wick mate. Hence
all oriented finite run labels transport without relabeling indices. -/
theorem openCleanPendantStrandEquiv_mate (z : CleanGramStrandClass τ up s Q) :
    C (cleanGramStrandMate τ up s Q z)=cleanGramStrandMate τ low s P₀ (C z) := by
  refine Quotient.inductionOn z ?_
  intro a
  obtain ⟨x,rfl⟩:=(E).surjective a
  cases x with
  | inl a=>
    change C (Quotient.mk _ (cleanGramEdgeMate τ up s Q (E (.inl a)) ))=_
    rw [openCleanEdgeCarrier_mate_old,openCleanPendantStrandEquiv_old,openCleanPendantStrandEquiv_old]
    rfl
  | inr j=>
    change C (Quotient.mk _ (cleanGramEdgeMate τ up s Q (E (.inr j)) ))=_
    rw [openCleanEdgeCarrier_mate_fresh,openCleanPendantStrandEquiv_fresh,openCleanPendantStrandEquiv_fresh]
    change Quotient.mk _ (anchor j.rev)=Quotient.mk _ (cleanGramEdgeMate τ low s P₀ (anchor j))
    rw [(openClean_selected_anchor_mate τ l s b B P hP anchor ha j).1]

/-- All oriented run labels, with the same external finite carrier,
are transported by the genuine component/mate equivalence. -/
noncomputable def openCleanPendantRunLabelsEquiv (N : ℕ) :
    CleanGramRunLabels τ low s P₀ N≃CleanGramRunLabels τ up s Q N:=
  (FinitePairedInvolution.involutionTagTransportEquiv
    (cleanGramStrandMate τ up s Q) (cleanGramStrandMate τ low s P₀) C
    (openCleanPendantStrandEquiv_mate τ l s b B π P hP anchor ha hstop hrows)).symm

@[simp] theorem openCleanPendantRunLabelsEquiv_apply {N : ℕ} (A : CleanGramRunLabels τ low s P₀ N)
    (z : CleanGramStrandClass τ up s Q) :
    (openCleanPendantRunLabelsEquiv τ l s b B π P hP anchor ha hstop hrows N A).val z=A.val (C z):=rfl
end Mate
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
