import graph.trace.overlap
import graph.hermite_geometry
import random_matrix.gaussian
import Mathlib.Data.Finset.Max

/-!
# Actual block appearances of nonzero Gaussian overlap patterns

An active coordinate edge cannot occur in just one block, because its scalar
Hermite expectation would vanish. For encoded cactus factors every vertex is
incident to an active edge, so every vertex class has distinct first and last
blocks. The first/last endpoint count also proves the capacity-two part of the
gap-witness charging argument.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

theorem integral_sampleHermite_eq_zero (d n : ℕ) (hn : 0 < n) (hn₂ : n ≤ 2) :
    (∫ x : ℝ, (sampleHermite d n).eval x
      ∂gaussianReal 0 (d : ℝ≥0)⁻¹) = 0 := by
  have hne : (⟨n, by omega⟩ : Fin 3) ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_zero] at hval
    omega
  simpa [hne] using sampleHermite_orthogonal d (⟨n, by omega⟩ : Fin 3) 0

noncomputable def overlapCoordinateMoment {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (s : Quotient p.square) (c : Quotient p.circle) : ℝ :=
  ∫ x : ℝ, ∏ i, ∏ b : Fin (τ i).squares, ∏ e : Fin (τ i).circles,
    if Quotient.mk p.square ⟨i, b⟩ = s ∧ Quotient.mk p.circle ⟨i, e⟩ = c
    then (sampleHermite d ((τ i).index b e)).eval x else 1
    ∂gaussianReal 0 (d : ℝ≥0)⁻¹

theorem overlapCoordinateMoment_ne_zero {k : ℕ} {τ : Fin k → BipartiteShape}
    {d : ℕ} (p : TraceOverlapPattern τ) (h : overlapMoment d p ≠ 0)
    (s : Quotient p.square) (c : Quotient p.circle) :
    overlapCoordinateMoment d p s c ≠ 0 := by
  unfold overlapMoment at h
  exact Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp h s (Finset.mem_univ _))
    c (Finset.mem_univ _)

theorem overlapMoment_ne_zero_of_weight_ne_zero {k : ℕ} {τ : Fin k → BipartiteShape}
    (d m : ℕ) (p : TraceOverlapPattern τ) (h : overlapWeight d m p ≠ 0) :
    overlapMoment d p ≠ 0 := by
  intro hz
  apply h
  unfold overlapWeight
  change (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
    (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * overlapMoment d p = 0
  rw [hz, mul_zero]

def ActiveCoordinateAt {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Quotient p.square) (c : Quotient p.circle)
    (i : Fin k) : Prop :=
  ∃ b e, 0 < (τ i).index b e ∧
    Quotient.mk p.square ⟨i, b⟩ = s ∧ Quotient.mk p.circle ⟨i, e⟩ = c

theorem coordinateProduct_eq_singleton {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (s : Quotient p.square) (c : Quotient p.circle)
    (i : Fin k) (b : Fin (τ i).squares) (e : Fin (τ i).circles)
    (hs : Quotient.mk p.square ⟨i, b⟩ = s)
    (hc : Quotient.mk p.circle ⟨i, e⟩ = c)
    (hunique : ∀ j, ActiveCoordinateAt p s c j → j = i) (x : ℝ) :
    (∏ j, ∏ b' : Fin (τ j).squares, ∏ e' : Fin (τ j).circles,
      if Quotient.mk p.square ⟨j, b'⟩ = s ∧ Quotient.mk p.circle ⟨j, e'⟩ = c
      then (sampleHermite d ((τ j).index b' e')).eval x else 1) =
        (sampleHermite d ((τ i).index b e)).eval x := by
  classical
  rw [Finset.prod_eq_single i]
  · rw [Finset.prod_eq_single b]
    · rw [Finset.prod_eq_single e]
      · simp [hs, hc]
      · intro e' _ he'
        have hec : Quotient.mk p.circle ⟨i, e'⟩ ≠ c := by
          intro h
          exact he' (p.circle_injective i e' e (Quotient.exact (h.trans hc.symm)))
        simp [hec]
      · simp
    · intro b' _ hb'
      have hbs : Quotient.mk p.square ⟨i, b'⟩ ≠ s := by
        intro h
        exact hb' (p.square_injective i b' b (Quotient.exact (h.trans hs.symm)))
      exact Finset.prod_eq_one (fun _ _ => by simp [hbs])
    · simp
  · intro j _ hji
    apply Finset.prod_eq_one
    intro b' _
    apply Finset.prod_eq_one
    intro e' _
    split_ifs with h
    · have hz : (τ j).index b' e' = 0 := by
        by_contra hn
        exact hji (hunique j ⟨b', e', Nat.pos_of_ne_zero hn, h.1, h.2⟩)
      simp [hz]
    · rfl
  · simp

/-- The Gaussian support condition: every active coordinate-edge class in a
nonzero overlap moment must also occur in a different graph block. -/
theorem active_coordinate_repeats {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ i b e, (τ i).index b e ≤ 2) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (b : Fin (τ i).squares) (e : Fin (τ i).circles)
    (hpos : 0 < (τ i).index b e) :
    ∃ j, j ≠ i ∧ ActiveCoordinateAt p
      (Quotient.mk p.square ⟨i, b⟩) (Quotient.mk p.circle ⟨i, e⟩) j := by
  classical
  by_contra hn
  have hunique : ∀ j, ActiveCoordinateAt p
      (Quotient.mk p.square ⟨i, b⟩) (Quotient.mk p.circle ⟨i, e⟩) j → j = i := by
    intro j hj
    by_contra hji
    exact hn ⟨j, hji, hj⟩
  have hz : overlapCoordinateMoment d p
      (Quotient.mk p.square ⟨i, b⟩) (Quotient.mk p.circle ⟨i, e⟩) = 0 := by
    unfold overlapCoordinateMoment
    simp_rw [coordinateProduct_eq_singleton d p _ _ i b e rfl rfl hunique]
    exact integral_sampleHermite_eq_zero d _ hpos (hindex i b e)
  exact overlapCoordinateMoment_ne_zero p h _ _ hz

theorem square_occurrence_repeats {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ i b e, (τ i).index b e ≤ 2)
    (hnonisolated : ∀ i b, ∃ e, (τ i).index b e ≠ 0)
    (h : overlapMoment d p ≠ 0) (i : Fin k) (b : Fin (τ i).squares) :
    ∃ j, j ≠ i ∧ ∃ b', p.square.r ⟨i, b⟩ ⟨j, b'⟩ := by
  obtain ⟨e, he⟩ := hnonisolated i b
  obtain ⟨j, hji, b', e', _, hbs, _⟩ :=
    active_coordinate_repeats d p hindex h i b e (Nat.pos_of_ne_zero he)
  exact ⟨j, hji, b', Quotient.exact hbs.symm⟩

theorem circle_occurrence_repeats {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ i b e, (τ i).index b e ≤ 2)
    (hnonisolated : ∀ i e, ∃ b, (τ i).index b e ≠ 0)
    (h : overlapMoment d p ≠ 0) (i : Fin k) (e : Fin (τ i).circles) :
    ∃ j, j ≠ i ∧ ∃ e', p.circle.r ⟨i, e⟩ ⟨j, e'⟩ := by
  obtain ⟨b, hb⟩ := hnonisolated i e
  obtain ⟨j, hji, b', e', _, _, hec⟩ :=
    active_coordinate_repeats d p hindex h i b e (Nat.pos_of_ne_zero hb)
  exact ⟨j, hji, e', Quotient.exact hec.symm⟩

/-- All encoded-cactus vertex classes therefore have two distinct block
appearances whenever their overlap contribution is nonzero. -/
theorem encoded_occurrences_repeat {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (d : ℕ) (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (∀ i b, ∃ j, j ≠ i ∧ ∃ b', p.square.r ⟨i, b⟩ ⟨j, b'⟩) ∧
      (∀ i e, ∃ j, j ≠ i ∧ ∃ e', p.circle.r ⟨i, e⟩ ⟨j, e'⟩) := by
  exact ⟨square_occurrence_repeats d p (fun i => Cactus.encode_index_le_two (ts i))
      (fun i => Cactus.encode_square_not_isolated (ts i)) h,
    circle_occurrence_repeats d p (fun i => Cactus.encode_index_le_two (ts i))
      (fun i => Cactus.encode_circle_not_isolated (ts i)) h⟩

section Appearances

variable {ι : Type*} [Fintype ι] {k : ℕ}

noncomputable def appearanceBlocks (r : Setoid ι) (block : ι → Fin k)
    (C : Quotient r) : Finset (Fin k) :=
  Finset.univ.filter (fun i => ∃ a, block a = i ∧ Quotient.mk r a = C)

theorem appearanceBlocks_nonempty (r : Setoid ι) (block : ι → Fin k) (C : Quotient r) :
    (appearanceBlocks r block C).Nonempty := by
  induction C using Quotient.inductionOn with
  | h a => exact ⟨block a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl, rfl⟩⟩

noncomputable def firstAppearance (r : Setoid ι) (block : ι → Fin k) (C : Quotient r) : Fin k :=
  (appearanceBlocks r block C).min' (appearanceBlocks_nonempty r block C)

noncomputable def lastAppearance (r : Setoid ι) (block : ι → Fin k) (C : Quotient r) : Fin k :=
  (appearanceBlocks r block C).max' (appearanceBlocks_nonempty r block C)

def MiddleAppearance (r : Setoid ι) (block : ι → Fin k) (C : Quotient r) (i : Fin k) : Prop :=
  firstAppearance r block C < i ∧ i < lastAppearance r block C

theorem firstAppearance_le (r : Setoid ι) (block : ι → Fin k) (a : ι) :
    firstAppearance r block (Quotient.mk r a) ≤ block a := by
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl, rfl⟩)

theorem le_lastAppearance (r : Setoid ι) (block : ι → Fin k) (a : ι) :
    block a ≤ lastAppearance r block (Quotient.mk r a) := by
  exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl, rfl⟩)

theorem firstAppearance_lt_lastAppearance (r : Setoid ι) (block : ι → Fin k)
    (hrepeat : ∀ a, ∃ b, block b ≠ block a ∧ r.r a b) (C : Quotient r) :
    firstAppearance r block C < lastAppearance r block C := by
  induction C using Quotient.inductionOn with
  | h a =>
    obtain ⟨b, hba, hab⟩ := hrepeat a
    exact (appearanceBlocks r block (Quotient.mk r a)).min'_lt_max'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl, rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, rfl, (Quotient.sound hab).symm⟩)
      (Ne.symm hba)

/-- Each actual vertex class has only two endpoint blocks. This is the
capacity-two conclusion used after assigning a coefficient to an endpoint
witness in the simultaneous-appearance/closure argument. -/
theorem endpoint_witness_load_le_two (r : Setoid ι) (block : ι → Fin k) (C : Quotient r) :
    (Finset.univ.filter (fun i => i = firstAppearance r block C ∨
      i = lastAppearance r block C)).card ≤ 2 := by
  classical
  have hs : Finset.univ.filter (fun i => i = firstAppearance r block C ∨
      i = lastAppearance r block C) ⊆
        {firstAppearance r block C, lastAppearance r block C} := by
    intro i hi
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans (by simp))

end Appearances

noncomputable def squareFirst {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (a : SquareOccurrence τ) : Fin k :=
  firstAppearance p.square Sigma.fst (Quotient.mk p.square a)

noncomputable def squareLast {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (a : SquareOccurrence τ) : Fin k :=
  lastAppearance p.square Sigma.fst (Quotient.mk p.square a)

noncomputable def circleFirst {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (a : CircleOccurrence τ) : Fin k :=
  firstAppearance p.circle Sigma.fst (Quotient.mk p.circle a)

noncomputable def circleLast {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (a : CircleOccurrence τ) : Fin k :=
  lastAppearance p.circle Sigma.fst (Quotient.mk p.circle a)

def FirstBlockStep {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Prop :=
  (∀ b, squareFirst p ⟨i, b⟩ = i) ∧
    ∀ e, e ≠ (τ i).left → circleFirst p ⟨i, e⟩ = i

def LastBlockStep {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Prop :=
  (∀ b, squareLast p ⟨i, b⟩ = i) ∧
    ∀ e, e ≠ (τ i).right → circleLast p ⟨i, e⟩ = i

def MiddleBlockStep {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Prop :=
  ¬FirstBlockStep p i ∧ ¬LastBlockStep p i

theorem blockStep_trichotomy {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) :
    FirstBlockStep p i ∨ LastBlockStep p i ∨ MiddleBlockStep p i := by
  classical
  by_cases hf : FirstBlockStep p i
  · exact Or.inl hf
  · by_cases hr : LastBlockStep p i
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr ⟨hf, hr⟩)

theorem square_first_lt_last {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ i b e, (τ i).index b e ≤ 2)
    (hnonisolated : ∀ i b, ∃ e, (τ i).index b e ≠ 0)
    (h : overlapMoment d p ≠ 0) (a : SquareOccurrence τ) :
    squareFirst p a < squareLast p a := by
  apply firstAppearance_lt_lastAppearance
  intro a'
  obtain ⟨j, hji, b', hab⟩ := square_occurrence_repeats d p hindex hnonisolated h a'.1 a'.2
  exact ⟨⟨j, b'⟩, hji, hab⟩

theorem circle_first_lt_last {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ i b e, (τ i).index b e ≤ 2)
    (hnonisolated : ∀ i e, ∃ b, (τ i).index b e ≠ 0)
    (h : overlapMoment d p ≠ 0) (a : CircleOccurrence τ) :
    circleFirst p a < circleLast p a := by
  apply firstAppearance_lt_lastAppearance
  intro a'
  obtain ⟨j, hji, e', hab⟩ := circle_occurrence_repeats d p hindex hnonisolated h a'.1 a'.2
  exact ⟨⟨j, e'⟩, hji, hab⟩

/-- An active edge at a first-appearance square must be used again in the
future; its incident circle is therefore not at its last appearance. -/
theorem first_square_forces_circle_future {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ i b e, (τ i).index b e ≤ 2) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (b : Fin (τ i).squares) (e : Fin (τ i).circles)
    (hpos : 0 < (τ i).index b e) (hf : squareFirst p ⟨i, b⟩ = i) :
    i < circleLast p ⟨i, e⟩ := by
  obtain ⟨j, hji, b', e', _, hbs, hec⟩ :=
    active_coordinate_repeats d p hindex h i b e hpos
  have hmin := firstAppearance_le p.square Sigma.fst (⟨j, b'⟩ : SquareOccurrence τ)
  change squareFirst p ⟨j, b'⟩ ≤ j at hmin
  have hfs : squareFirst p ⟨j, b'⟩ = squareFirst p ⟨i, b⟩ :=
    congrArg (firstAppearance p.square Sigma.fst) hbs
  rw [hfs, hf] at hmin
  have hmax := le_lastAppearance p.circle Sigma.fst (⟨j, e'⟩ : CircleOccurrence τ)
  have hcl : lastAppearance p.circle Sigma.fst (Quotient.mk p.circle ⟨j, e'⟩) =
      circleLast p ⟨i, e⟩ := congrArg (lastAppearance p.circle Sigma.fst) hec
  rw [hcl] at hmax
  exact (lt_of_le_of_ne hmin (Ne.symm hji)).trans_le hmax

/-- The dual last-appearance statement supplies a previous occurrence of the
circle endpoint of every active edge. -/
theorem last_square_forces_circle_past {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ i b e, (τ i).index b e ≤ 2) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (b : Fin (τ i).squares) (e : Fin (τ i).circles)
    (hpos : 0 < (τ i).index b e) (hr : squareLast p ⟨i, b⟩ = i) :
    circleFirst p ⟨i, e⟩ < i := by
  obtain ⟨j, hji, b', e', _, hbs, hec⟩ :=
    active_coordinate_repeats d p hindex h i b e hpos
  have hmax := le_lastAppearance p.square Sigma.fst (⟨j, b'⟩ : SquareOccurrence τ)
  have hsr : lastAppearance p.square Sigma.fst (Quotient.mk p.square ⟨j, b'⟩) =
      squareLast p ⟨i, b⟩ := congrArg (lastAppearance p.square Sigma.fst) hbs
  rw [hsr, hr] at hmax
  have hmin := firstAppearance_le p.circle Sigma.fst (⟨j, e'⟩ : CircleOccurrence τ)
  have hcf : firstAppearance p.circle Sigma.fst (Quotient.mk p.circle ⟨j, e'⟩) =
      circleFirst p ⟨i, e⟩ := congrArg (firstAppearance p.circle Sigma.fst) hec
  rw [hcf] at hmin
  exact hmin.trans_lt (lt_of_le_of_ne hmax hji)

/-- On a nonzero encoded-cactus overlap, an F block and an R block are
different cases, so the F/R/S classification is disjoint. -/
theorem encoded_first_last_disjoint {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) :
    ¬(FirstBlockStep p i ∧ LastBlockStep p i) := by
  intro hi
  have hs : 0 < (Cactus.encode (ts i)).toShape.squares := by
    simpa only [FramedShape.toShape_squares, Cactus.encode_squares] using (ts i).cost_pos
  let b : Fin (Cactus.encode (ts i)).toShape.squares := ⟨0, hs⟩
  have hlt := square_first_lt_last d p (fun j => Cactus.encode_index_le_two (ts j))
    (fun j => Cactus.encode_square_not_isolated (ts j)) h (⟨i, b⟩ : SquareOccurrence _)
  rw [hi.1.1 b, hi.2.1 b] at hlt
  exact (lt_irrefl i) hlt

end EllipsoidFitting.Graph.OriginalEstimatesProof

