import graph.critical.repeated_circle_completion
import graph.critical.R_incoming

/-!
# Boundary

This module collects the following parts, each in its own section:

- `boundary_reference_ports`: Actual critical saved circle slots
- `boundary_mate_completion`: Actual incoming boundary completion from the critical saved slots
-/

/-! ## `boundary_reference_ports` -/

section

/-!
# Actual critical saved circle slots

Keep every slot at an internal S-middle circle. At an S block with both
boundaries middle, keep its two boundary slots as well. Critical saturation
makes these alternatives disjoint at the budget level: either one internal
circle costs two slots, or both boundaries cost two slots. Their total is
at most the actual S-middle-circle count C.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def DoubleMiddleBoundary {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Prop :=
  BlockMiddleCircle p i (τ i).left ∧ BlockMiddleCircle p i (τ i).right

noncomputable def criticalBoundaryCircles {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Finset (Fin (τ i).circles) :=
  if DoubleMiddleBoundary p i then {(τ i).left,(τ i).right} else ∅

noncomputable def criticalReferenceCircles {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Finset (Fin (τ i).circles) :=
  internalMiddleCircles p i ∪ criticalBoundaryCircles p i

noncomputable def criticalReferenceSlots {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (FourierSlotOccurrence τ) :=
  Finset.univ.filter (fun s => MiddleBlockStep p s.1.1 ∧
    s.1.2.2 ∈ criticalReferenceCircles p s.1.1)

theorem criticalReferenceCircles_subset_middle {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) (i : Fin k) :
    criticalReferenceCircles p i ⊆ middleCircles p i := by
  classical
  intro c hc
  rcases Finset.mem_union.mp hc with hc | hc
  · exact internalMiddleCircles_subset p i hc
  · by_cases hd : DoubleMiddleBoundary p i
    · rw [criticalBoundaryCircles,ite_eq_left hd] at hc
      rcases Finset.mem_insert.mp hc with hc | hc
      · exact hc.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd.1⟩
      · exact (Finset.mem_singleton.mp hc).symm ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd.2⟩
    · simp only [criticalBoundaryCircles,hd,ite_false,Finset.notMem_empty] at hc

theorem criticalReferenceSlots_subset_defectCircleSlots {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    criticalReferenceSlots p ⊆ defectCircleSlots p := by
  intro s hs
  obtain ⟨hS,hc⟩ := (Finset.mem_filter.mp hs).2
  have hm := (Finset.mem_filter.mp (criticalReferenceCircles_subset_middle p s.1.1 hc)).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS,hm⟩⟩

theorem internalMiddleCircles_card_add_two_le_of_double {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k)
    (hd : DoubleMiddleBoundary p i) :
    (internalMiddleCircles p i).card + 2 ≤ (middleCircles p i).card := by
  classical
  have hl : (Shapes ts i).left ∉ internalMiddleCircles p i := by
    intro hh
    exact (Finset.mem_filter.mp hh).2.1 rfl
  have hr : (Shapes ts i).right ∉ internalMiddleCircles p i := by
    intro hh
    exact (Finset.mem_filter.mp hh).2.2 rfl
  have hrl : (Shapes ts i).right ≠ (Shapes ts i).left :=
    (Cactus.encode (ts i)).boundary_distinct.symm
  have hr' : (Shapes ts i).right ∉ insert (Shapes ts i).left (internalMiddleCircles p i) := by
    simpa only [Finset.mem_insert,not_or] using And.intro hrl hr
  have hsub : insert (Shapes ts i).right
      (insert (Shapes ts i).left (internalMiddleCircles p i)) ⊆ middleCircles p i := by
    intro c hc
    rcases Finset.mem_insert.mp hc with hc | hc
    · exact hc.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd.2⟩
    · rcases Finset.mem_insert.mp hc with hc | hc
      · exact hc.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd.1⟩
      · exact internalMiddleCircles_subset p i hc
  have hh := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hr',Finset.card_insert_of_notMem hl] at hh
  omega

theorem critical_local_reference_budget {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hcritical : (middleStepCount p : ℤ) = 2*dimensionDeficit ts p)
    (i : Fin k) (hS : MiddleBlockStep p i) :
    2*(internalMiddleCircles p i).card +
      (if DoubleMiddleBoundary p i then 2 else 0) ≤ (middleCircles p i).card := by
  classical
  by_cases hd : DoubleMiddleBoundary p i
  · simp only [hd,ite_true]
    have hh := internalMiddleCircles_card_add_two_le_of_double ts p i hd
    have hw := S_step_weight_eq_two_of_critical ts d p h hcritical i hS
    omega
  · simp only [hd,ite_false,add_zero]
    exact twice_internalMiddleCircles_card_le_of_critical ts d p h hcritical i hS

abbrev CriticalLocalReferencePort {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k) :=
  Σ c : criticalReferenceCircles p i, ColumnSlot ts ⟨i,c.val⟩

theorem criticalLocalReferencePort_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k) :
    Nat.card (CriticalLocalReferencePort ts p i) =
      2*(internalMiddleCircles p i).card + if DoubleMiddleBoundary p i then 2 else 0 := by
  classical
  let w := fun c : Fin (Shapes ts i).circles => Nat.card (ColumnSlot ts ⟨i,c⟩)
  have hd : Disjoint (internalMiddleCircles p i) (criticalBoundaryCircles p i) := by
    apply Finset.disjoint_left.mpr
    intro c hc hb
    have hi := (Finset.mem_filter.mp hc).2
    by_cases hD : DoubleMiddleBoundary p i
    · rw [criticalBoundaryCircles,ite_eq_left hD] at hb
      rcases Finset.mem_insert.mp hb with hb | hb
      · exact hi.1 hb
      · exact hi.2 (Finset.mem_singleton.mp hb)
    · simp only [criticalBoundaryCircles,hD,ite_false,Finset.notMem_empty] at hb
  have hI : (∑ c ∈ internalMiddleCircles p i, w c) =
      2*(internalMiddleCircles p i).card := by
    calc
      _ = ∑ _c ∈ internalMiddleCircles p i, 2 := by
        apply Finset.sum_congr rfl
        intro c hc
        have hci := (Finset.mem_filter.mp hc).2
        simp only [w,columnSlot_card,hci.1,hci.2,or_self,ite_false]
      _ = _ := by
        simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
        omega
  have hB : (∑ c ∈ criticalBoundaryCircles p i, w c) =
      if DoubleMiddleBoundary p i then 2 else 0 := by
    by_cases hD : DoubleMiddleBoundary p i
    · rw [criticalBoundaryCircles,ite_eq_left hD,ite_eq_left hD]
      have hne := (Cactus.encode (ts i)).boundary_distinct
      rw [Finset.sum_pair hne]
      dsimp only [w]
      rw [columnSlot_card,columnSlot_card]
      simp only [true_or,or_true,ite_true]
    · simp only [criticalBoundaryCircles,hD,ite_false,Finset.sum_empty]
  calc
    _ = ∑ c : criticalReferenceCircles p i, w c.val := by
      simp only [CriticalLocalReferencePort,Nat.card_sigma,w]
    _ = ∑ c ∈ criticalReferenceCircles p i, w c :=
      Finset.sum_coe_sort (criticalReferenceCircles p i) w
    _ = _ := by rw [criticalReferenceCircles,Finset.sum_union hd,hI,hB]

abbrev CriticalGlobalReferencePort {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) :=
  Σ i : Finset.univ.filter (MiddleBlockStep p), CriticalLocalReferencePort ts p i.val

noncomputable def criticalReferenceSlotEquiv {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) :
    criticalReferenceSlots p ≃ CriticalGlobalReferencePort ts p where
  toFun s := by
    rcases s with ⟨⟨⟨i,b,c⟩,n⟩,hs⟩
    exact ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2.1⟩⟩,
      ⟨⟨c,(Finset.mem_filter.mp hs).2.2⟩,b,n⟩⟩
  invFun x := by
    rcases x with ⟨⟨i,hi⟩,⟨⟨c,hc⟩,b,n⟩⟩
    exact ⟨⟨⟨i,b,c⟩,n⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2,hc⟩⟩
  left_inv s := by rcases s with ⟨⟨⟨i,b,c⟩,n⟩,hs⟩; rfl
  right_inv x := by rcases x with ⟨⟨i,hi⟩,⟨⟨c,hc⟩,b,n⟩⟩; rfl

/-- This is the cardinality of the actual saved original slot subset. -/
theorem criticalReferenceSlots_card_le_middleStepCircles {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hcritical : (middleStepCount p : ℤ) = 2*dimensionDeficit ts p) :
    (criticalReferenceSlots p).card ≤ (middleStepCircleOccurrences p).card := by
  classical
  calc
    _ = Nat.card (criticalReferenceSlots p) := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
    _ = Nat.card (CriticalGlobalReferencePort ts p) :=
      Nat.card_congr (criticalReferenceSlotEquiv ts p)
    _ = ∑ i : Finset.univ.filter (MiddleBlockStep p),
        Nat.card (CriticalLocalReferencePort ts p i.val) := Nat.card_sigma
    _ ≤ ∑ i : Finset.univ.filter (MiddleBlockStep p), (middleCircles p i.val).card := by
      apply Finset.sum_le_sum
      intro i _
      rw [criticalLocalReferencePort_card]
      exact critical_local_reference_budget ts d p h hcritical i.val
        (Finset.mem_filter.mp i.property).2
    _ = ∑ i ∈ Finset.univ.filter (MiddleBlockStep p), (middleCircles p i).card :=
      Finset.sum_coe_sort _ (fun i => (middleCircles p i).card)
    _ = _ := by rw [middleStepCircleOccurrences_card,Finset.sum_filter]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `boundary_mate_completion` -/

section

/-!
# Actual incoming boundary completion from the critical saved slots

An incoming LAST-root port which is middle is saved at a double-middle
boundary block. Otherwise it is a LAST circle. Its preceding physical
slot is exceptional, an earlier regular-LAST row, or a FIRST row. The
FIRST case either has a saved outgoing boundary or an adjacent FIRST/LAST
circle, whose mate is the intrinsic swap. Hence no additional boundary
image is supplied. The reconstruction theorem itself does not assume
criticality; criticality supplies the saved-slot cardinal bound separately.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem criticalBoundary_root_index {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (c : Fin (Shapes ts i).circles)
    (hc : c = (Shapes ts i).left ∨ c = (Shapes ts i).right) :
    (Shapes ts i).index (encodedRootRow ts i) c = 1 := by
  exact (encoded_boundary_circle_index ts i c hc (encodedRootRow ts i)).trans
    (ite_eq_left rfl)

noncomputable def criticalLeftBoundarySlot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k) :
    FourierSlotOccurrence (Shapes ts) :=
  ⟨⟨i,encodedRootRow ts i,(Shapes ts i).left⟩,
    ⟨0,by rw [criticalBoundary_root_index ts i _ (Or.inl rfl)]; decide⟩⟩

noncomputable def criticalRightBoundarySlot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k) :
    FourierSlotOccurrence (Shapes ts) :=
  ⟨⟨i,encodedRootRow ts i,(Shapes ts i).right⟩,
    ⟨0,by rw [criticalBoundary_root_index ts i _ (Or.inr rfl)]; decide⟩⟩

theorem criticalLeftBoundarySlot_mem_reference {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k)
    (hS : MiddleBlockStep p i) (hd : DoubleMiddleBoundary p i) :
    criticalLeftBoundarySlot ts i ∈ criticalReferenceSlots p := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,hS,Finset.mem_union.mpr (Or.inr ?_)⟩
  change (Shapes ts i).left ∈ criticalBoundaryCircles p i
  simp only [criticalBoundaryCircles,hd,ite_true,Finset.mem_insert_self]

theorem criticalRightBoundarySlot_mem_reference {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k)
    (hS : MiddleBlockStep p i) (hd : DoubleMiddleBoundary p i) :
    criticalRightBoundarySlot ts i ∈ criticalReferenceSlots p := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,hS,Finset.mem_union.mpr (Or.inr ?_)⟩
  change (Shapes ts i).right ∈ criticalBoundaryCircles p i
  rw [criticalBoundaryCircles,ite_eq_left hd]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem first_root_outgoing_middle_double_boundary {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hf : squareFirst p ⟨i,encodedRootRow ts i⟩ = i)
    (hm : BlockMiddleCircle p i (Shapes ts i).right) :
    MiddleBlockStep p i ∧ DoubleMiddleBoundary p i := by
  have hnotF : ¬FirstBlockStep p i := by
    intro hF
    exact (ne_of_lt hm.1) (hF.2 _ (Cactus.encode (ts i)).boundary_distinct.symm)
  have hnotR : ¬LastBlockStep p i := by
    intro hR
    have hh := square_first_lt_last d p (fun j => Cactus.encode_index_le_two (ts j))
      (fun j => Cactus.encode_square_not_isolated (ts j)) h ⟨i,encodedRootRow ts i⟩
    rw [hf,hR.1] at hh
    exact (lt_irrefl i) hh
  have hS : MiddleBlockStep p i := ⟨hnotF,hnotR⟩
  have hfuture := first_square_forces_circle_future d p
    (fun j => Cactus.encode_index_le_two (ts j)) h i (encodedRootRow ts i)
    (Shapes ts i).left (by rw [criticalBoundary_root_index ts i _ (Or.inl rfl)]; decide) hf
  exact ⟨hS,⟨(S_boundary_circle_past_future ts p i hS).1,hfuture⟩,hm⟩

theorem last_root_incoming_middle_double_boundary {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hl : squareLast p ⟨i,encodedRootRow ts i⟩ = i)
    (hm : BlockMiddleCircle p i (Shapes ts i).left) :
    MiddleBlockStep p i ∧ DoubleMiddleBoundary p i := by
  have hnotF : ¬FirstBlockStep p i := by
    intro hF
    have hh := square_first_lt_last d p (fun j => Cactus.encode_index_le_two (ts j))
      (fun j => Cactus.encode_square_not_isolated (ts j)) h ⟨i,encodedRootRow ts i⟩
    rw [hF.1,hl] at hh
    exact (lt_irrefl i) hh
  have hnotR : ¬LastBlockStep p i := by
    intro hR
    exact (ne_of_lt hm.2) (hR.2 _ (Cactus.encode (ts i)).boundary_distinct).symm
  have hS : MiddleBlockStep p i := ⟨hnotF,hnotR⟩
  have hpast := last_square_forces_circle_past d p
    (fun j => Cactus.encode_index_le_two (ts j)) h i (encodedRootRow ts i)
    (Shapes ts i).right (by rw [criticalBoundary_root_index ts i _ (Or.inr rfl)]; decide) hl
  exact ⟨hS,hm,hpast,(S_boundary_circle_past_future ts p i hS).2⟩

theorem critical_incoming_swap_eq_previous_right {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i j : Fin k)
    (hij : j.val = i.val+1) :
    circleSlotSwap ts (criticalLeftBoundarySlot ts j) = criticalRightBoundarySlot ts i := by
  have hn : nextIndex i = j := by
    apply Fin.ext
    change (i.val+1)%k = j.val
    rw [← hij,Nat.mod_eq_of_lt j.isLt]
  have hl : slotNode ts (criticalLeftBoundarySlot ts j) = Sum.inr i := by
    change occurrenceNode ts ⟨j,(Shapes ts j).left⟩ = Sum.inr i
    exact (occurrenceNode_outgoing_iff ts _ i).mpr (Or.inr (by rw [hn]))
  have hr : slotNode ts (criticalRightBoundarySlot ts i) = Sum.inr i :=
    (occurrenceNode_outgoing_iff ts _ i).mpr (Or.inl rfl)
  apply circleSlotSwap_eq_of_node_eq_of_ne ts _ _ (hl.trans hr.symm)
  intro he
  have hh := congrArg (fun x : FourierSlotOccurrence (Shapes ts) => x.1.1.val) he
  change j.val = i.val at hh
  omega

theorem criticalBoundary_regular_first_or_last {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k)
    (a : Fin (Shapes ts i).squares) (hr : RegularSquare ts p ⟨i,a⟩) :
    squareFirst p ⟨i,a⟩ = i ∨ squareLast p ⟨i,a⟩ = i := by
  apply square_first_or_last_of_not_middle p i a
  intro hm
  have hmem : (⟨i,a⟩ : SquareOccurrence (Shapes ts)) ∈
      middleOccurrences p.square Sigma.fst :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
  exact hr (Finset.mem_filter.mp
    (middleOccurrences_subset_exceptionalOccurrences p.square Sigma.fst hmem)).2

/-- Actual incoming LAST-root mates use only the saved slots and the
already decoded exceptional/earlier-LAST data. No C0, shared middle-circle
classification, entering image, or NoAdjacentFR hypothesis is supplied. -/
theorem incoming_root_mates_eq_of_referenceSlots {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p q : TraceOverlapPattern (Shapes ts)} (hp : overlapMoment d p ≠ 0)
    (hq : overlapMoment d q ≠ 0) (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (hdir : ∀ b, RegularSquare ts p b →
      (squareLast p b = b.1 ↔ squareLast q b = b.1))
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → W.mate x = V.mate x)
    (hsaved : ∀ x : FourierSlotOccurrence (Shapes ts),
      x ∈ criticalReferenceSlots p ∨ x ∈ criticalReferenceSlots q → W.mate x = V.mate x)
    (j : Fin k) (hj : RegularSquare ts p ⟨j,encodedRootRow ts j⟩)
    (hjl : squareLast p ⟨j,encodedRootRow ts j⟩ = j)
    (hprior : ∀ x : FourierSlotOccurrence (Shapes ts), x.1.1 < j →
      RegularSquare ts p (slotSquare ts x) → squareLast p (slotSquare ts x) = x.1.1 →
        W.mate x = V.mate x) :
    W.mate (criticalLeftBoundarySlot ts j) = V.mate (criticalLeftBoundarySlot ts j) := by
  classical
  have hjlq := (hdir ⟨j,encodedRootRow ts j⟩ hj).mp hjl
  by_cases hmp : BlockMiddleCircle p j (Shapes ts j).left
  · obtain ⟨hS,hd⟩ := last_root_incoming_middle_double_boundary ts d p hp j hjl hmp
    exact hsaved _ (Or.inl (criticalLeftBoundarySlot_mem_reference ts p j hS hd))
  by_cases hmq : BlockMiddleCircle q j (Shapes ts j).left
  · obtain ⟨hS,hd⟩ := last_root_incoming_middle_double_boundary ts d q hq j hjlq hmq
    exact hsaved _ (Or.inr (criticalLeftBoundarySlot_mem_reference ts q j hS hd))
  have hlp := last_circle_of_last_square_not_middle ts d p hp
    (criticalLeftBoundarySlot ts j) hjl hmp
  have hlq := last_circle_of_last_square_not_middle ts d q hq
    (criticalLeftBoundarySlot ts j) hjlq hmq
  have hj0 : 0 < j.val := by
    by_contra hn
    have hz : j.val = 0 := by omega
    have hF := firstBlockStep_of_val_zero p j hz
    have hh := square_first_lt_last d p (fun i => Cactus.encode_index_le_two (ts i))
      (fun i => Cactus.encode_square_not_isolated (ts i)) hp ⟨j,encodedRootRow ts j⟩
    rw [hF.1,hjl] at hh
    exact (lt_irrefl j) hh
  let i : Fin k := ⟨j.val-1,by have := j.isLt; omega⟩
  have hij : j.val = i.val+1 := by dsimp only [i]; omega
  have hijlt : i < j := by change i.val < j.val; omega
  have hswap := critical_incoming_swap_eq_previous_right ts i j hij
  have hcomplete (hh : W.mate (criticalRightBoundarySlot ts i) =
      V.mate (criticalRightBoundarySlot ts i)) :
      W.mate (criticalLeftBoundarySlot ts j) = V.mate (criticalLeftBoundarySlot ts j) := by
    apply last_circle_mate_forced_by_prior_last_rows ts W V hreg hdir hex _ hlp hlq
    · exact hprior
    · simpa only [hswap] using hh
  by_cases hi : RegularSquare ts p ⟨i,encodedRootRow ts i⟩
  · by_cases hil : squareLast p ⟨i,encodedRootRow ts i⟩ = i
    · exact hcomplete (hprior _ hijlt hi hil)
    · have hif := (criticalBoundary_regular_first_or_last ts p i _ hi).resolve_right hil
      have hiq := (hreg ⟨i,encodedRootRow ts i⟩).mp hi
      have hilq : squareLast q ⟨i,encodedRootRow ts i⟩ ≠ i :=
        fun hh => hil ((hdir _ hi).mpr hh)
      have hifq := (criticalBoundary_regular_first_or_last ts q i _ hiq).resolve_right hilq
      by_cases hmrp : BlockMiddleCircle p i (Shapes ts i).right
      · obtain ⟨hS,hd⟩ := first_root_outgoing_middle_double_boundary ts d p hp i hif hmrp
        exact hcomplete (hsaved _ (Or.inl (criticalRightBoundarySlot_mem_reference ts p i hS hd)))
      by_cases hmrq : BlockMiddleCircle q i (Shapes ts i).right
      · obtain ⟨hS,hd⟩ := first_root_outgoing_middle_double_boundary ts d q hq i hifq hmrq
        exact hcomplete (hsaved _ (Or.inr (criticalRightBoundarySlot_mem_reference ts q i hS hd)))
      have hfirstp : circleFirst p ⟨i,(Shapes ts i).right⟩ = i := by
        by_contra hn
        exact hmrp ⟨lt_of_le_of_ne (circleFirst_le_block p i _) hn,
          first_square_forces_circle_future d p (fun n => Cactus.encode_index_le_two (ts n))
            hp i _ _ (by rw [criticalBoundary_root_index ts i _ (Or.inr rfl)]; decide) hif⟩
      have hfirstq : circleFirst q ⟨i,(Shapes ts i).right⟩ = i := by
        by_contra hn
        exact hmrq ⟨lt_of_le_of_ne (circleFirst_le_block q i _) hn,
          first_square_forces_circle_future d q (fun n => Cactus.encode_index_le_two (ts n))
            hq i _ _ (by rw [criticalBoundary_root_index ts i _ (Or.inr rfl)]; decide) hifq⟩
      rw [adjacent_first_last_boundary_mate_eq_swap ts W i j hij hfirstp hlp _ rfl,
        adjacent_first_last_boundary_mate_eq_swap ts V i j hij hfirstq hlq _ rfl]
  · exact hcomplete (hex _ hi)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
