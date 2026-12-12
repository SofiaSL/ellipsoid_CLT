import graph.middle.gap_budget
import graph.exceptional.zero
import graph.first.reuse

/-!
# Endpoint balance

This module collects the following parts, each in its own section:

- `defect_budget`: Square middle occurrences spend only dimension deficit
- `endpoint_balance`: Exact square endpoint balance for the actual F/R/S blocks
-/

/-! ## `defect_budget` -/

section

/-!
# Square middle occurrences spend only dimension deficit

Trace-boundary middle appearances belong to circles. Every middle square
forces its block to be S, so square middles and repeatedly occurring square
classes have a deficit budget without the arity baseline.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem middleSquare_forces_middleBlock {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (b : Fin (τ i).squares)
    (hb : BlockMiddleSquare p i b) : MiddleBlockStep p i := by
  constructor
  · intro hF
    have hfirst := hF.1 b
    exact (ne_of_lt hb.1) hfirst
  · intro hR
    have hlast := hR.1 b
    exact (ne_of_lt hb.2) hlast.symm

theorem twice_middleSquares_le_middleStepWeight {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    2 * (∑ i, (middleSquares p i).card) ≤ middleStepWeight p := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hS : MiddleBlockStep p i
  · simp only [hS, ite_true]
    omega
  · have hz : middleSquares p i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact hS (middleSquare_forces_middleBlock p i b (Finset.mem_filter.mp hb).2)
    simp [hz, hS]

/-- No factor depending on the trace arity is charged for square middles. -/
theorem middleSquares_total_le_twice_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((∑ i, (middleSquares p i).card : ℕ) : ℤ) ≤ 2 * dimensionDeficit ts p := by
  have hs : 2 * ((∑ i, (middleSquares p i).card : ℕ) : ℤ) ≤ middleStepWeight p := by
    exact_mod_cast twice_middleSquares_le_middleStepWeight p
  have hg := middleStepWeight_le_four_deficit ts d p h
  omega

theorem exceptionalSquares_card_le_twice_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((exceptionalSquares p).card : ℤ) ≤ 2 * dimensionDeficit ts p := by
  have hs : ((exceptionalSquares p).card : ℤ) ≤
      ((∑ i, (middleSquares p i).card : ℕ) : ℤ) := by
    exact_mod_cast exceptionalSquares_card_le_middle p
  exact hs.trans (middleSquares_total_le_twice_deficit ts d p h)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `endpoint_balance` -/

section

/-!
# Exact square endpoint balance for the actual F/R/S blocks

Every quotient square has one first and one last occurrence. At a nonzero
encoded overlap the endpoints are different. Consequently an R block's
whole square cost is paid by F blocks and first-square occurrences at S
blocks. This retains costs, rather than multiplying source counts by a
second graph-size budget.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable def firstBlockPositions {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (Fin k) :=
  Finset.univ.filter (FirstBlockStep p)

noncomputable def lastBlockPositions {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (Fin k) :=
  Finset.univ.filter (LastBlockStep p)

noncomputable def blockFirstSquareCount {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun b : Fin (τ i).squares => squareFirst p ⟨i, b⟩ = i)).card

noncomputable def blockLastSquareCount {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun b : Fin (τ i).squares => squareLast p ⟨i, b⟩ = i)).card

private theorem encoded_square_univ_card (t : Quantitative.DerivationTree) :
    (Finset.univ : Finset (Fin (Cactus.encode t).toShape.squares)).card = t.cost := by
  calc
    _ = Fintype.card (Fin (Cactus.encode t).toShape.squares) := Finset.card_univ
    _ = (Cactus.encode t).toShape.squares := Fintype.card_fin _
    _ = t.cost := Cactus.encode_squares t

private theorem squareEndpoint_total {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (endpoint : Quotient p.square → Fin k)
    (hmem : ∀ C, endpoint C ∈ appearanceBlocks p.square Sigma.fst C) :
    (∑ i, (Finset.univ.filter (fun b : Fin (τ i).squares =>
      endpoint (Quotient.mk p.square ⟨i, b⟩) = i)).card) =
        Nat.card (Quotient p.square) := by
  classical
  let : Fintype (Quotient p.square) := Fintype.ofFinite _
  let E := Finset.univ.filter (fun a : SquareOccurrence τ =>
    endpoint (Quotient.mk p.square a) = a.1)
  have hbij : Function.Bijective (fun a : E => Quotient.mk p.square (a : SquareOccurrence τ)) := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have htime : a.val.1 = b.val.1 :=
        (Finset.mem_filter.mp a.property).2.symm.trans
          ((congrArg endpoint hab).trans (Finset.mem_filter.mp b.property).2)
      rcases a with ⟨⟨i, u⟩, ha⟩
      rcases b with ⟨⟨j, v⟩, hb⟩
      change i = j at htime
      subst j
      have huv := p.square_injective i u v (Quotient.exact hab)
      subst v
      rfl
    · intro C
      obtain ⟨a, htime, hclass⟩ := (Finset.mem_filter.mp (hmem C)).2
      refine ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hclass⟩
      rw [hclass]
      exact htime.symm
  have hcard : E.card = Nat.card (Quotient p.square) := by
    simpa only [Fintype.card_coe, Nat.card_eq_fintype_card] using
      Fintype.card_congr (Equiv.ofBijective _ hbij)
  have hsigma : E.card = ∑ i, (Finset.univ.filter (fun b : Fin (τ i).squares =>
      endpoint (Quotient.mk p.square ⟨i, b⟩) = i)).card := by
    have hb := (Finset.sum_boole (R := ℕ)
      (fun a : SquareOccurrence τ => endpoint (Quotient.mk p.square a) = a.1)
      Finset.univ).symm
    change E.card = _ at hb
    rw [hb, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Nat.cast_id] using Finset.sum_boole (R := ℕ)
      (fun b : Fin (τ i).squares => endpoint (Quotient.mk p.square ⟨i, b⟩) = i)
      Finset.univ
  exact hsigma.symm.trans hcard

theorem total_firstSquareCount_eq_lastSquareCount {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    (∑ i, blockFirstSquareCount p i) = ∑ i, blockLastSquareCount p i := by
  have hf := squareEndpoint_total p (firstAppearance p.square Sigma.fst)
    (fun C => Finset.min'_mem _ _)
  have hl := squareEndpoint_total p (lastAppearance p.square Sigma.fst)
    (fun C => Finset.max'_mem _ _)
  exact hf.trans hl.symm

theorem firstBlock_squareCounts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hF : FirstBlockStep p i) :
    blockFirstSquareCount p i = (ts i).cost ∧ blockLastSquareCount p i = 0 := by
  classical
  constructor
  · have hs : Finset.univ.filter (fun b : Fin (Cactus.encode (ts i)).toShape.squares =>
        squareFirst p ⟨i, b⟩ = i) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun b _ => hF.1 b)
    calc
      _ = (Finset.univ : Finset (Fin (Cactus.encode (ts i)).toShape.squares)).card :=
        congrArg Finset.card hs
      _ = _ := encoded_square_univ_card (ts i)
  · unfold blockLastSquareCount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    have hlt := square_first_lt_last d p (fun j => Cactus.encode_index_le_two (ts j))
      (fun j => Cactus.encode_square_not_isolated (ts j)) h ⟨i, b⟩
    rw [hF.1 b, (Finset.mem_filter.mp hb).2] at hlt
    exact (lt_irrefl i) hlt

theorem lastBlock_squareCounts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hR : LastBlockStep p i) :
    blockFirstSquareCount p i = 0 ∧ blockLastSquareCount p i = (ts i).cost := by
  classical
  constructor
  · unfold blockFirstSquareCount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    have hlt := square_first_lt_last d p (fun j => Cactus.encode_index_le_two (ts j))
      (fun j => Cactus.encode_square_not_isolated (ts j)) h ⟨i, b⟩
    rw [(Finset.mem_filter.mp hb).2, hR.1 b] at hlt
    exact (lt_irrefl i) hlt
  · have hs : Finset.univ.filter (fun b : Fin (Cactus.encode (ts i)).toShape.squares =>
        squareLast p ⟨i, b⟩ = i) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun b _ => hR.1 b)
    calc
      _ = (Finset.univ : Finset (Fin (Cactus.encode (ts i)).toShape.squares)).card :=
        congrArg Finset.card hs
      _ = _ := encoded_square_univ_card (ts i)

/-- Total R cost is controlled by actual F cost and the square capacity of S
steps. In particular the last term is at most `2*T*delta`. -/
theorem lastBlock_cost_le_firstBlock_cost_add_middle {k T : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T) :
    (∑ i ∈ lastBlockPositions p, (ts i).cost) ≤
      (∑ i ∈ firstBlockPositions p, (ts i).cost) + T * middleStepCount p := by
  classical
  have hfirst (i : Fin k) : blockFirstSquareCount p i =
      (if FirstBlockStep p i then (ts i).cost else 0) +
      (if MiddleBlockStep p i then blockFirstSquareCount p i else 0) := by
    rcases blockStep_trichotomy p i with hF | hR | hS
    · have hnR : ¬LastBlockStep p i := fun hr => encoded_first_last_disjoint ts d p h i ⟨hF, hr⟩
      simp [hF, MiddleBlockStep, (firstBlock_squareCounts ts d p h i hF).1]
    · have hnF : ¬FirstBlockStep p i := fun hf => encoded_first_last_disjoint ts d p h i ⟨hf, hR⟩
      simp [hR, hnF, MiddleBlockStep, (lastBlock_squareCounts ts d p h i hR).1]
    · simp [hS.1, hS]
  have hlast (i : Fin k) : blockLastSquareCount p i =
      (if LastBlockStep p i then (ts i).cost else 0) +
      (if MiddleBlockStep p i then blockLastSquareCount p i else 0) := by
    rcases blockStep_trichotomy p i with hF | hR | hS
    · have hnR : ¬LastBlockStep p i := fun hr => encoded_first_last_disjoint ts d p h i ⟨hF, hr⟩
      simp [hF, hnR, MiddleBlockStep, (firstBlock_squareCounts ts d p h i hF).2]
    · simp [hR, MiddleBlockStep, (lastBlock_squareCounts ts d p h i hR).2]
    · simp [hS.2, hS]
  have htotal := total_firstSquareCount_eq_lastSquareCount p
  have hfirstSum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hfirst i)
  have hlastSum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hlast i)
  simp only [Finset.sum_add_distrib] at hfirstSum hlastSum
  rw [hfirstSum, hlastSum] at htotal
  have hS : (∑ i, if MiddleBlockStep p i then blockFirstSquareCount p i else 0) ≤
      T * middleStepCount p := by
    calc
      _ ≤ ∑ i : Fin k, if MiddleBlockStep p i then T else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : MiddleBlockStep p i
        · simp only [hi, ite_true]
          have hc := Finset.card_le_card (Finset.filter_subset
            (fun b : Fin (Cactus.encode (ts i)).toShape.squares => squareFirst p ⟨i, b⟩ = i)
            Finset.univ)
          have hb : blockFirstSquareCount p i ≤ (ts i).cost := by
            exact hc.trans_eq (encoded_square_univ_card (ts i))
          exact hb.trans (hsize i)
        · simp [hi]
      _ = _ := by
        simp only [middleStepCount, ← Finset.sum_filter, Finset.sum_const,
          smul_eq_mul, Nat.mul_comm]
  have hFsum : (∑ i ∈ firstBlockPositions p, (ts i).cost) =
      ∑ i, if FirstBlockStep p i then (ts i).cost else 0 := by
    simp only [firstBlockPositions, Finset.sum_filter]
  have hRsum : (∑ i ∈ lastBlockPositions p, (ts i).cost) =
      ∑ i, if LastBlockStep p i then (ts i).cost else 0 := by
    simp only [lastBlockPositions, Finset.sum_filter]
  rw [hFsum, hRsum]
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
