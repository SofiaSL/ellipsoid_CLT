import graph.greedy.peak_word_code
import graph.small_coefficient_word_budget

/-!
# Deficit

This module collects the following parts, each in its own section:

- `deficit_core`: Positive deficit selects the actual nonempty no-peak core
- `deficit_mass`: The actual overlap contribution with positive dimension deficit
-/

/-! ## `deficit_core` -/

section

/-!
# Positive deficit selects the actual nonempty no-peak core

The greedy constructor never deletes a nonempty trace into an empty one.
A positive arity at most two has no strict middle appearances, so a nonzero
encoded overlap there has arity exactly two and deficit zero. Consequently
an actual nonempty positive-deficit input produces a core with no adjacent
F/R peak. The empty overlap, whose deficit is one, is not used as a base
case for this implication.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Positivity comes from the actual recursive construction: two-block
terminal peaks are retained and every recursive deletion leaves n+1 blocks. -/
theorem greedyActualPeakCore_arity_pos (d : ℕ) :
    (k : ℕ) → (ts : Fin k → Quantitative.DerivationTree) →
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) →
    (h : overlapMoment d p ≠ 0) → (hk : 0 < k) →
    0 < (greedyActualPeakCore d k ts p h).arity
  | 0, ts, p, h, hk => by omega
  | 1, ts, p, h, hk => by change 0 < 1; omega
  | 2, ts, p, h, hk => by change 0 < 2; omega
  | n + 3, ts, p, h, hk => by
      rw [greedyActualPeakCore]
      split
      · change 0 < n + 3
        omega
      · dsimp only
        apply greedyActualPeakCore_arity_pos d (n + 1)
        omega
termination_by structural k _ _ _ _ => k

private theorem no_strict_middle_of_arity_le_two {k : ℕ} (hk : k ≤ 2)
    (a b c : Fin k) : ¬(a < b ∧ b < c) := by
  rintro ⟨hab, hbc⟩
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have hc := c.isLt
  omega

/-- A trace of at most two blocks has no strict middle vertex appearances,
independently of its graph shapes or whether its Gaussian moment vanishes. -/
theorem weightedMiddleTotal_eq_zero_of_arity_le_two {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) (hk : k ≤ 2) :
    weightedMiddleTotal p = 0 := by
  classical
  have hs (i : Fin k) : middleSquares p i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    have hm := (Finset.mem_filter.mp hb).2
    exact no_strict_middle_of_arity_le_two hk (squareFirst p ⟨i, b⟩) i
      (squareLast p ⟨i, b⟩) hm
  have hc (i : Fin k) : middleCircles p i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hmem
    have hm := (Finset.mem_filter.mp hmem).2
    exact no_strict_middle_of_arity_le_two hk (circleFirst p ⟨i, c⟩) i
      (circleLast p ⟨i, c⟩) hm
  simp only [weightedMiddleTotal]
  apply Finset.sum_eq_zero
  intro i _
  simp only [hs i, hc i, Finset.card_empty, mul_zero, add_zero]

/-- Actual vertex repetition, already present in the checked weighted
middle identity, rules out a nonzero one-block encoded overlap. -/
theorem encoded_singleton_overlapMoment_eq_zero
    (ts : Fin 1 → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    overlapMoment d p = 0 := by
  by_contra h
  have hw := weightedMiddleTotal_eq_zero_of_arity_le_two p (by omega : 1 ≤ 2)
  have he := weightedMiddleTotal_eq_deficit ts d p h
  rw [hw] at he
  norm_num at he
  omega

/-- The positive small case is precisely a two-block zero-deficit overlap.
The positive-arity hypothesis explicitly excludes the empty overlap. -/
theorem positive_small_nonzero_overlap_deficit_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hk : 0 < k) (hsmall : k ≤ 2) :
    k = 2 ∧ dimensionDeficit ts p = 0 := by
  have hw := weightedMiddleTotal_eq_zero_of_arity_le_two p hsmall
  have he := weightedMiddleTotal_eq_deficit ts d p h
  rw [hw] at he
  have hkInt : (0 : ℤ) < k := by exact_mod_cast hk
  have hsmallInt : (k : ℤ) ≤ 2 := by exact_mod_cast hsmall
  have hk2 : k = 2 := by omega
  have hk2Int : (k : ℤ) = 2 := by exact_mod_cast hk2
  exact ⟨hk2, by omega⟩

theorem greedyActualPeakCore_arity_gt_two_of_positive_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hk : 0 < k)
    (hδ : 0 < dimensionDeficit ts p) :
    2 < (greedyActualPeakCore d k ts p h).arity := by
  let r := greedyActualPeakCore d k ts p h
  have hr := greedyActualPeakCore_arity_pos d k ts p h hk
  change 0 < r.arity at hr
  change 2 < r.arity
  by_contra hn
  have hsmall : r.arity ≤ 2 := by omega
  have hz := (positive_small_nonzero_overlap_deficit_zero
    (fun i => ts (r.keep i)) d r.pattern r.moment_ne_zero hr hsmall).2
  rw [r.deficit_eq] at hz
  omega

/-- This applies the actual terminal certificate rather than assuming a
no-peak core. Both nonempty input and positive deficit are essential. -/
theorem greedyActualPeakCore_noAdjacentFR_of_positive_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hk : 0 < k)
    (hδ : 0 < dimensionDeficit ts p) :
    NoAdjacentFR (greedyActualPeakCore d k ts p h).pattern := by
  have hgt := greedyActualPeakCore_arity_gt_two_of_positive_deficit ts d p h hk hδ
  exact (greedyActualPeakCore d k ts p h).terminal.resolve_left (by omega)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `deficit_mass` -/

section

/-!
# The actual overlap contribution with positive dimension deficit

The leading (zero-deficit) contribution is excluded before grouping. A bound
on the actual Wick mass at each positive deficit therefore sums with one full
inverse-dimension factor. This is only summation bookkeeping and does not
assert the reconstruction bound on those masses.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable def positiveDeficitTraceContribution {k : ℕ}
    (ts : Fin k → DerivationTree) (d m : ℕ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset
    (TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))).filter
      (fun p => 0 < dimensionDeficit ts p), overlapWeight d m p

theorem positiveDeficitTraceContribution_nonneg {k : ℕ}
    (ts : Fin k → DerivationTree) (d m : ℕ) :
    0 ≤ positiveDeficitTraceContribution ts d m := by
  exact Finset.sum_nonneg (fun p _ => overlapWeight_nonneg d m p)

theorem positiveDeficitTraceContribution_le_mass {k : ℕ}
    (ts : Fin k → DerivationTree) {d m : ℕ} (hd : 0 < d) :
    positiveDeficitTraceContribution ts d m ≤
      d * ∑ r ∈ Finset.Ico 1 (2 * (∑ i, (ts i).cost) + 2),
        (d : ℝ)⁻¹ ^ r * deficitContractionMass ts ((m : ℝ) / (d : ℝ) ^ 2) r := by
  classical
  let P := TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)
  let U : Finset P := Finset.univ.filter (fun p => 0 < dimensionDeficit ts p)
  let z := (m : ℝ) / (d : ℝ) ^ 2
  let R := 2 * (∑ i, (ts i).cost) + 2
  let G (p : P) := (d : ℝ)⁻¹ ^ (dimensionDeficit ts p).toNat *
    (z ^ Nat.card (Quotient p.square) * (overlapContractionCount p : ℝ))
  have hp (p : P) : overlapWeight d m p ≤ d * G p := by
    have hh := overlapWeight_le_dimensionDeficit ts (m := m) hd p
    by_cases hc : overlapContractionCount p = 0
    · simpa only [G, hc, Nat.cast_zero, mul_zero] using hh
    · have hn := dimensionDeficit_nonneg_of_contractionCount_ne_zero ts p hc
      have he : (dimensionDeficit ts p : ℝ) = ((dimensionDeficit ts p).toNat : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hn).symm
      rw [he, Real.rpow_neg (Nat.cast_nonneg d), Real.rpow_natCast, ← inv_pow] at hh
      convert hh using 1
      dsimp [G, z]
      ring
  have hsum : positiveDeficitTraceContribution ts d m ≤ d * ∑ p ∈ U, G p := by
    unfold positiveDeficitTraceContribution
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => hp p)
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := U) (t := Finset.Ico 1 R)
    (g := fun p => (dimensionDeficit ts p).toNat)
    (fun p hp => Finset.mem_Ico.mpr ⟨by
      have hpos : 0 < dimensionDeficit ts p := (Finset.mem_filter.mp hp).2
      omega, by
      have hb := dimensionDeficit_toNat_le ts p
      dsimp [R]
      omega⟩) G
  apply hsum.trans_eq
  congr 1
  rw [← hpart]
  apply Finset.sum_congr rfl
  intro r hr
  have hrpos : 1 ≤ r := (Finset.mem_Ico.mp hr).1
  unfold deficitContractionMass
  rw [Finset.mul_sum]
  have hfilter : U.filter (fun p => (dimensionDeficit ts p).toNat = r) =
      Finset.univ.filter (fun p : P => (dimensionDeficit ts p).toNat = r) := by
    ext p
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun hp => hp.2
    · intro hp
      exact ⟨by omega, hp⟩
  rw [hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases he : (dimensionDeficit ts p).toNat = r
  · simp only [G, z, he, ite_true]
  · simp only [he, ite_false, mul_zero]

/-- An explicit mass bound on the actual deficit fibers gives the complete
positive-deficit overlap sum. No counting estimate is hidden in this lemma. -/
theorem positiveDeficitTraceContribution_le_geometric {k : ℕ}
    (ts : Fin k → DerivationTree) {d m : ℕ} (hd : 0 < d) {H B : ℝ}
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hsmall : B / d ≤ 1 / 2)
    (hcount : ∀ r ∈ Finset.Ico 1 (2 * (∑ i, (ts i).cost) + 2),
      deficitContractionMass ts ((m : ℝ) / (d : ℝ) ^ 2) r ≤ H * B ^ r) :
    positiveDeficitTraceContribution ts d m ≤ 2 * H * B := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs := deficitMass_geometric_tail_le hdR hH hB hsmall
    (deficitContractionMass ts ((m : ℝ) / (d : ℝ) ^ 2)) hcount
  apply (positiveDeficitTraceContribution_le_mass ts hd).trans
  have hh := mul_le_mul_of_nonneg_left hs hdR.le
  simpa only [mul_div_cancel₀ _ hdR.ne'] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
