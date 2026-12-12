import graph.critical.boundary
import graph.exceptional.zero

/-!
# Joint degree

This module collects the following parts, each in its own section:

- `excess_budget`: Saved-reference capacity away from exact critical deficit
- `joint_degree`: Joint endpoint/Wick and saved-reference address degree
-/

/-! ## `excess_budget` -/

section

/-! # Saved-reference capacity away from exact critical deficit -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- The extra reference cost is bounded by the local middle-weight surplus. -/
theorem local_reference_budget_with_surplus {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hS : MiddleBlockStep p i) :
    (Nat.card (CriticalLocalReferencePort ts p i) : ℤ) ≤
      (middleCircles p i).card +
        (2 * (middleSquares p i).card + (middleCircles p i).card - 2 : ℤ) := by
  classical
  rw [criticalLocalReferencePort_card]
  have hsub := Finset.card_le_card (internalMiddleCircles_subset p i)
  by_cases hD : DoubleMiddleBoundary p i
  · have hb := internalMiddleCircles_card_add_two_le_of_double ts p i hD
    simp only [hD,ite_true,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    omega
  · simp only [hD,ite_false,Nat.add_zero,Nat.cast_mul,Nat.cast_ofNat]
    by_cases hM : (middleSquares p i).card = 0
    · have hb := internalMiddleCircles_card_add_one_le_of_no_middle_squares ts d p h i hS hM
      omega
    · omega

/-- All saved original slots fit in C plus the total S-weight surplus. -/
theorem referenceSlots_card_le_middle_surplus {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0) :
    ((criticalReferenceSlots p).card : ℤ) ≤
      (middleStepCircleOccurrences p).card + (middleStepWeight p : ℤ) -
        2 * (middleStepCount p : ℤ) := by
  classical
  have hc : (criticalReferenceSlots p).card =
      ∑ i : Finset.univ.filter (MiddleBlockStep p), Nat.card (CriticalLocalReferencePort ts p i.val) := by
    calc
      _ = Nat.card (criticalReferenceSlots p) := by
        simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
      _ = Nat.card (CriticalGlobalReferencePort ts p) := Nat.card_congr (criticalReferenceSlotEquiv ts p)
      _ = _ := Nat.card_sigma
  rw [hc]
  have hb := Finset.sum_le_sum (s := Finset.univ)
    (fun i (_ : i ∈ (Finset.univ : Finset (Finset.univ.filter (MiddleBlockStep p)))) =>
      local_reference_budget_with_surplus ts d p h i.val (Finset.mem_filter.mp i.property).2)
  have hC : (∑ i : Finset.univ.filter (MiddleBlockStep p),
      ((middleCircles p i.val).card : ℤ)) = (middleStepCircleOccurrences p).card := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (MiddleBlockStep p), ((middleCircles p i).card : ℤ) :=
        Finset.sum_coe_sort _ _
      _ = _ := by
        rw [middleStepCircleOccurrences_card,Finset.sum_filter]
        push_cast
        rfl
  have hW : (∑ i : Finset.univ.filter (MiddleBlockStep p),
      (2 * ((middleSquares p i.val).card : ℤ) + (middleCircles p i.val).card)) =
        (middleStepWeight p : ℤ) := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (MiddleBlockStep p),
          (2 * ((middleSquares p i).card : ℤ) + (middleCircles p i).card) :=
        Finset.sum_coe_sort _ _
      _ = _ := by
        rw [middleStepWeight,Finset.sum_filter]
        push_cast
        rfl
  have hN : (∑ _i : Finset.univ.filter (MiddleBlockStep p), (2 : ℤ)) =
      2 * (middleStepCount p : ℤ) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,middleStepCount]
    ring
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hC,hW,hN] at hb
  push_cast
  linarith only [hb]

theorem referenceSlots_card_le_deficit_excess {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d q : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hS : 2 * q ≤ middleStepCount p) :
    ((criticalReferenceSlots p).card : ℤ) ≤
      (middleStepCircleOccurrences p).card + 4 * (dimensionDeficit ts p - q) := by
  have hr := referenceSlots_card_le_middle_surplus ts d p h
  have hw := middleStepWeight_le_four_deficit ts d p h
  omega

/-- Every S block is present in either the exceptional-row dictionary or
in the literal source blocks of the saved-reference lookup. -/
theorem middle_block_exceptional_or_reference {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hS : MiddleBlockStep p i) :
    (∃ b : Fin (Shapes ts i).squares,
      (⟨i,b⟩ : SquareOccurrence (Shapes ts)) ∈ exceptionalSquareOccurrences p) ∨
    (∃ x ∈ criticalReferenceSlots p, x.1.1 = i) := by
  classical
  by_cases hE : ∃ b : Fin (Shapes ts i).squares,
      (⟨i,b⟩ : SquareOccurrence (Shapes ts)) ∈ exceptionalSquareOccurrences p
  · exact Or.inl hE
  right
  have hM : (middleSquares p i).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    have hm : (⟨i,b⟩ : SquareOccurrence (Shapes ts)) ∈ middleOccurrences p.square Sigma.fst :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2⟩
    exact hE ⟨b,middleOccurrences_subset_exceptionalOccurrences p.square Sigma.fst hm⟩
  have hC := encoded_S_step_weighted_middle_separator ts d p h i hS
  have hex : ∃ c, c ∈ criticalReferenceCircles p i := by
    by_cases hI : (internalMiddleCircles p i).Nonempty
    · obtain ⟨c,hc⟩ := hI
      exact ⟨c,Finset.mem_union_left _ hc⟩
    · have hI0 : internalMiddleCircles p i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
      have hbound : ∀ c ∈ middleCircles p i,
          c = (Shapes ts i).left ∨ c = (Shapes ts i).right := by
        intro c hc
        by_contra hn
        have hne := not_or.mp hn
        have hi : c ∈ internalMiddleCircles p i := Finset.mem_filter.mpr ⟨hc,hne⟩
        simp only [hI0,Finset.notMem_empty] at hi
      have hleft : BlockMiddleCircle p i (Shapes ts i).left := by
        by_contra hn
        have hs : middleCircles p i ⊆ {(Shapes ts i).right} := by
          intro c hc
          rcases hbound c hc with he | he
          · subst c
            exact False.elim (hn (Finset.mem_filter.mp hc).2)
          · exact Finset.mem_singleton.mpr he
        have hh := Finset.card_le_card hs
        simp only [Finset.card_singleton] at hh
        omega
      have hright : BlockMiddleCircle p i (Shapes ts i).right := by
        by_contra hn
        have hs : middleCircles p i ⊆ {(Shapes ts i).left} := by
          intro c hc
          rcases hbound c hc with he | he
          · exact Finset.mem_singleton.mpr he
          · subst c
            exact False.elim (hn (Finset.mem_filter.mp hc).2)
        have hh := Finset.card_le_card hs
        simp only [Finset.card_singleton] at hh
        omega
      refine ⟨(Shapes ts i).left,Finset.mem_union_right _ ?_⟩
      simp only [criticalBoundaryCircles,show DoubleMiddleBoundary p i from ⟨hleft,hright⟩,
        ite_true,Finset.mem_insert,true_or]
  obtain ⟨c,hc⟩ := hex
  obtain ⟨b,hb⟩ := Cactus.encode_circle_not_isolated (ts i) c
  let x : FourierSlotOccurrence (Shapes ts) := ⟨⟨i,b,c⟩,⟨0,Nat.pos_of_ne_zero hb⟩⟩
  exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS,hc⟩,rfl⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `joint_degree` -/

section

/-! # Joint endpoint/Wick and saved-reference address degree -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Square middles occur only at S steps, so the actual local capacities
have this exact global decomposition. -/
theorem middleStepWeight_eq_square_circle_capacity {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    middleStepWeight p = 2*(∑ i, (middleSquares p i).card) +
      (middleStepCircleOccurrences p).card := by
  classical
  rw [middleStepWeight,middleStepCircleOccurrences_card,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hS : MiddleBlockStep p i
  · simp only [hS,ite_true]
  · have hz : middleSquares p i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact hS (middleSquare_forces_middleBlock p i b (Finset.mem_filter.mp hb).2)
    simp only [hS,ite_false,hz,Finset.card_empty,Nat.mul_zero,Nat.add_zero]

/-- The degree-two joint square-class/Wick packet and all saved circle
references share degree 4q; each excess deficit costs only eight more. -/
theorem joint_row_reference_degree_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d q : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hS : 2*q ≤ middleStepCount p) :
    ((2*(∑ i, (middleSquares p i).card) + (criticalReferenceSlots p).card : ℕ) : ℤ) ≤
      (4*q : ℤ) + 8*(dimensionDeficit ts p - q) := by
  have hr := referenceSlots_card_le_deficit_excess ts d q p h hS
  have hw := middleStepWeight_le_four_deficit ts d p h
  rw [middleStepWeight_eq_square_circle_capacity] at hw
  push_cast at hw ⊢
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
