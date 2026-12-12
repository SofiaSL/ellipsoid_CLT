import proof.geometric.word_count
import proof.geometric.word_weight
import proof.geometric.word_traversal
import graph.norm.weighted_tail

/-!
# Word combination

This module collects the following parts, each in its own section:

- `word_bound`: The generic geometric word bound (GW)
- `word_branch_bound`
- `word_combination`: Geometric word bound for combinations of shapes
-/

/-! ## `word_bound` -/

section

/-!
# The generic geometric word bound (GW)

For a word of `k ≥ 2` admissible shapes with (forest) traversals, active degrees `≤ Δ`, indices
`≤ I`, `m/d² = γ/2` with `1/4 ≤ γ ≤ 1` and `Q ≤ √d/2`, the Gaussian trace moment is at most
`4 Q^k ((4n+1)n)^R d ∏ᵢ d^(eᵢ) γ^(squaresᵢ/2) √(∏ index!) (Δ!)^(exceptionalᵢ)`, with `eᵢ` the
operator-norm exponent of the `i`-th shape, `Q = wordLoss` polynomial in the word size `n` and
`R` the total number of roots. The decay is
`√γ` per square for every shape whose traversal has boundedly many exceptional vertices.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GeometricWord
open OriginalEstimatesProof

variable {k : ℕ} {τ : Fin k → BipartiteShape}

/-- The polynomial loss per block of the geometric word bound. -/
noncomputable def wordLoss (k n Δ I : ℕ) : ℝ :=
  countLoss k n Δ * ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ))

/-- The geometric weight `γ^{sq/2} √(∏ index!) (Δ!)^{exceptional}` of a shape with a traversal. -/
noncomputable def geometricWeight (γ : ℝ) (Δ : ℕ) (σ : BipartiteShape) (T : Traversal σ) : ℝ :=
  γ ^ ((σ.squares : ℝ) / 2) * Real.sqrt (hermiteFactorialWeight σ) *
    (Δ.factorial : ℝ) ^ T.exceptionalCount

theorem geometricWeight_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (Δ : ℕ) (σ : BipartiteShape)
    (T : Traversal σ) : 0 ≤ geometricWeight γ Δ σ T := by
  unfold geometricWeight
  have h1 : 0 ≤ γ ^ ((σ.squares : ℝ) / 2) := Real.rpow_nonneg hγ _
  have h2 : 0 ≤ Real.sqrt (hermiteFactorialWeight σ) := Real.sqrt_nonneg _
  have h3 : 0 ≤ (Δ.factorial : ℝ) ^ T.exceptionalCount := pow_nonneg (Nat.cast_nonneg _) _
  exact mul_nonneg (mul_nonneg h1 h2) h3

theorem wordLoss_mono {k n n' Δ I : ℕ} (hn : n ≤ n') : wordLoss k n Δ I ≤ wordLoss k n' Δ I := by
  unfold wordLoss countLoss
  have hn' : (n : ℝ) ≤ n' := Nat.cast_le.mpr hn
  have hWB : 0 ≤ ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) := by positivity
  have hB : 0 ≤ ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) := by positivity
  have hA : (4 * (n : ℝ) + 1) ^ (4 * Δ + 1) ≤ (4 * (n' : ℝ) + 1) ^ (4 * Δ + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  refine mul_le_mul_of_nonneg_right ?_ hWB
  refine mul_le_mul ?_ hn' (Nat.cast_nonneg _) (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ hB
  exact mul_le_mul_of_nonneg_right hA (by norm_num)

theorem two_le_wordLoss {k n Δ I : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 2 ≤ wordLoss k n Δ I := by
  unfold wordLoss countLoss
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : 1 ≤ (4 * (n : ℝ) + 1) ^ (4 * Δ + 1) := one_le_pow₀ (by linarith)
  have hB : 1 ≤ ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) := by
    rcases Nat.eq_zero_or_pos Δ with h0 | hpos
    · subst h0
      simp
    · apply one_le_pow₀
      have h1 : 1 ≤ Δ * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      exact_mod_cast h1
  have hC : 1 ≤ ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) :=
    one_le_pow₀ (by exact_mod_cast Nat.pow_self_pos)
  have e1 : (8 : ℝ) ≤ (4 * (n : ℝ) + 1) ^ (4 * Δ + 1) * 8 :=
    le_mul_of_one_le_left (by norm_num) hA
  have e2 : (8 : ℝ) ≤ (4 * (n : ℝ) + 1) ^ (4 * Δ + 1) * 8 * ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) :=
    e1.trans (le_mul_of_one_le_right (by positivity) hB)
  have e3 : (8 : ℝ) ≤ (4 * (n : ℝ) + 1) ^ (4 * Δ + 1) * 8 * ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) * n :=
    e2.trans (le_mul_of_one_le_right (by positivity) hn')
  have e4 : (8 : ℝ) ≤ (4 * (n : ℝ) + 1) ^ (4 * Δ + 1) * 8 * ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) * n *
      ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) :=
    e3.trans (le_mul_of_one_le_right (by positivity) hC)
  linarith

/-- For `Q ≥ 2`, the geometric sum `∑_{M < L} Q^M` is at most `Q^L`. -/
private theorem geom_sum_le_pow_of_two_le {Q : ℝ} (hQ : 2 ≤ Q) (L : ℕ) :
    ∑ M ∈ Finset.range L, Q ^ M ≤ Q ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h0 : 0 ≤ Q ^ L := pow_nonneg (by linarith) L
    have h1 : Q ^ L * 2 ≤ Q ^ L * Q := mul_le_mul_of_nonneg_left hQ h0
    linarith

/-- The sum over the number `M` of middle occurrences: for `2 ≤ Q ≤ √x / 2`,
`Σ_{M ≤ N} Q^M x^{−max(M, k−2)/2} ≤ 4 Q^k x^{−(k−2)/2}`. -/
theorem sum_range_pow_mul_rpow_le {Q x : ℝ} (hQ : 2 ≤ Q) (hx : 1 ≤ x) (hQx : Q ≤ Real.sqrt x / 2)
    (k N : ℕ) :
    ∑ M ∈ Finset.range (N + 1), Q ^ M * x ^ (-(max M (k - 2) : ℕ) / 2 : ℝ) ≤
      4 * Q ^ k * x ^ (-((k - 2 : ℕ) : ℝ) / 2) := by
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hrpow : ∀ a : ℕ, x ^ (-(a : ℝ) / 2) = (Real.sqrt x)⁻¹ ^ a := fun a => by
    rw [Real.rpow_div_two_eq_sqrt _ hx0, Real.rpow_neg hs0.le, Real.rpow_natCast, inv_pow]
  have hr0 : 0 ≤ Q * (Real.sqrt x)⁻¹ := by positivity
  have hr2 : Q * (Real.sqrt x)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hs0]
    linarith
  have hr1 : Q * (Real.sqrt x)⁻¹ < 1 := by linarith
  have hy0 : 0 ≤ (Real.sqrt x)⁻¹ ^ (k - 2) := by positivity
  have hterm : ∀ M ∈ Finset.range (N + 1), Q ^ M * x ^ (-(max M (k - 2) : ℕ) / 2 : ℝ) =
      (if M < k - 2 then Q ^ M * (Real.sqrt x)⁻¹ ^ (k - 2)
        else (Q * (Real.sqrt x)⁻¹) ^ M) := by
    intro M _
    split_ifs with hMK
    · rw [max_eq_right hMK.le, hrpow]
    · rw [max_eq_left (not_lt.mp hMK), hrpow, mul_pow]
  have hsplit : ∑ M ∈ Finset.range (N + 1),
      (if M < k - 2 then Q ^ M * (Real.sqrt x)⁻¹ ^ (k - 2)
        else (Q * (Real.sqrt x)⁻¹) ^ M) ≤
      ∑ M ∈ Finset.range (k - 2), Q ^ M * (Real.sqrt x)⁻¹ ^ (k - 2) +
        ∑ M ∈ Finset.Ico (k - 2) (N + 1), (Q * (Real.sqrt x)⁻¹) ^ M := by
    rw [Finset.sum_ite]
    apply add_le_add
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro M hM
        simp only [Finset.mem_filter, Finset.mem_range] at hM ⊢
        exact hM.2
      · intro M _ _
        positivity
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro M hM
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, not_lt] at hM ⊢
        exact ⟨hM.2, hM.1⟩
      · intro M _ _
        positivity
  have hfirst : ∑ M ∈ Finset.range (k - 2), Q ^ M * (Real.sqrt x)⁻¹ ^ (k - 2) ≤
      Q ^ (k - 2) * (Real.sqrt x)⁻¹ ^ (k - 2) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (geom_sum_le_pow_of_two_le hQ _) hy0
  have hsecond : ∑ M ∈ Finset.Ico (k - 2) (N + 1), (Q * (Real.sqrt x)⁻¹) ^ M ≤
      2 * (Q ^ (k - 2) * (Real.sqrt x)⁻¹ ^ (k - 2)) := by
    have h1 := geom_sum_Ico_le_of_lt_one (m := k - 2) (n := N + 1) hr0 hr1
    have h2 : (Q * (Real.sqrt x)⁻¹) ^ (k - 2) / (1 - Q * (Real.sqrt x)⁻¹) ≤
        2 * (Q * (Real.sqrt x)⁻¹) ^ (k - 2) := by
      rw [div_le_iff₀ (by linarith)]
      have h3 := pow_nonneg hr0 (k - 2)
      have h4 : 0 ≤ 1 / 2 - Q * (Real.sqrt x)⁻¹ := by linarith
      nlinarith [mul_nonneg h3 h4]
    rw [← mul_pow]
    linarith
  have hQk : Q ^ (k - 2) ≤ Q ^ k := pow_le_pow_right₀ (by linarith) (Nat.sub_le k 2)
  have hfin : Q ^ (k - 2) * (Real.sqrt x)⁻¹ ^ (k - 2) ≤ Q ^ k * (Real.sqrt x)⁻¹ ^ (k - 2) :=
    mul_le_mul_of_nonneg_right hQk hy0
  have hpos : 0 ≤ Q ^ k * (Real.sqrt x)⁻¹ ^ (k - 2) := by positivity
  calc ∑ M ∈ Finset.range (N + 1), Q ^ M * x ^ (-(max M (k - 2) : ℕ) / 2 : ℝ)
      = ∑ M ∈ Finset.range (N + 1),
          (if M < k - 2 then Q ^ M * (Real.sqrt x)⁻¹ ^ (k - 2)
            else (Q * (Real.sqrt x)⁻¹) ^ M) :=
        Finset.sum_congr rfl hterm
    _ ≤ _ := hsplit
    _ ≤ 4 * Q ^ k * (Real.sqrt x)⁻¹ ^ (k - 2) := by linarith
    _ = 4 * Q ^ k * x ^ (-((k - 2 : ℕ) : ℝ) / 2) := by rw [hrpow]

/-- For an admissible word with active degrees `≤ Δ` and indices `≤ I`, and `m ≤ γd²/2`, the weight
of a pattern vanishes unless its edge classes repeat, and is then at most
`(γ/2)^S ∏ᵢ √(∏ index!) ((kI)^(kI))^(3ΔM) d^(−max(M, k−2)/2) d^((V − W)/2)`, with `S` the number of
square classes, `M` the number of middle occurrences, `V = Σᵢ (2 squaresᵢ + circlesᵢ)` and `W` the
total index. -/
theorem overlapWeight_le_ite_edgeRepeats {d m : ℕ} (τ : Fin k → BipartiteShape)
    (hadm : ∀ i, Admissible (τ i)) {Δ I : ℕ}
    (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) (hidx : ∀ i s c, (τ i).index s c ≤ I)
    {γ : ℝ} (hγ : 0 ≤ γ) (hm : (m : ℝ) ≤ γ / 2 * (d : ℝ) ^ 2) (hd : 0 < d)
    (p : TraceOverlapPattern τ) :
    overlapWeight d m p ≤
      if EdgeRepeats p then
        (γ / 2) ^ Nat.card (Quotient p.square) *
          ((∏ i, Real.sqrt (hermiteFactorialWeight (τ i))) *
            ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) ^ midCount p *
            (d : ℝ) ^ (-(max (midCount p) (k - 2) : ℕ) / 2 : ℝ) *
            (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
              (wordIndex τ : ℝ)) / 2))
      else 0 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA0 : 0 ≤ ∏ i, Real.sqrt (hermiteFactorialWeight (τ i)) :=
    Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)
  have hX0 : 0 ≤ (γ / 2) ^ Nat.card (Quotient p.square) := pow_nonneg (by linarith) _
  have hWB0 : 0 ≤ ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) ^ midCount p := by positivity
  by_cases h : overlapMoment d p = 0
  · have h0 : overlapWeight d m p = 0 := by
      show (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * overlapMoment d p = 0
      rw [h, mul_zero]
    rw [h0]
    split_ifs
    · exact mul_nonneg hX0 (mul_nonneg (mul_nonneg (mul_nonneg hA0 hWB0)
        (Real.rpow_nonneg hd0.le _)) (Real.rpow_nonneg hd0.le _))
    · exact le_rfl
  · split_ifs with hER
    swap
    · exact absurd (edgeRepeats_of_overlapMoment_ne_zero d p h) hER
    have h1 := overlapWeight_le hd p h hadm hγ hm
    have h2 := wickCount_le p hdeg hidx
    have h3 : max (midCount p) (k - 2) ≤ weightedMiddleTotal p :=
      max_le (midCount_le_weightedMiddleTotal p) (weightedMiddleTotal_ge_generic d p hadm h)
    have h3' : ((max (midCount p) (k - 2) : ℕ) : ℝ) ≤ (weightedMiddleTotal p : ℝ) := by
      exact_mod_cast h3
    have h4 : (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
          (weightedMiddleTotal p : ℝ) - (wordIndex τ : ℝ)) / 2) ≤
        (d : ℝ) ^ (-(max (midCount p) (k - 2) : ℕ) / 2 : ℝ) *
          (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
            (wordIndex τ : ℝ)) / 2) := by
      rw [← Real.rpow_add hd0]
      apply Real.rpow_le_rpow_of_exponent_le hd1
      linarith
    have hD0 : 0 ≤ (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
          (weightedMiddleTotal p : ℝ) - (wordIndex τ : ℝ)) / 2) := Real.rpow_nonneg hd0.le _
    calc overlapWeight d m p ≤ _ := h1
      _ ≤ (γ / 2) ^ Nat.card (Quotient p.square) *
            ((∏ i, Real.sqrt (hermiteFactorialWeight (τ i))) *
              ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) ^ midCount p) *
            ((d : ℝ) ^ (-(max (midCount p) (k - 2) : ℕ) / 2 : ℝ) *
              (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
                (wordIndex τ : ℝ)) / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hX0) h4 hD0
            (mul_nonneg hX0 (mul_nonneg hA0 hWB0))
      _ = _ := by ring

/-- For a word with active degrees `≤ Δ`, `1/4 ≤ γ ≤ 1` and `C ≥ 0`, the patterns with repeated edge
classes, weighted by `(γ/2)^S C(M)` with `S` the number of square classes and `M` the number of
middle occurrences, sum to at most
`Σ_{M ≤ N} countLoss^M γ^(Σ squares / 2) (Δ!)^E ((4N+1)N)^R C(M)`, with `N` the number of
occurrences, `E` the number of exceptional vertices and `R` the number of roots. -/
private theorem sum_ite_edgeRepeats_le (T : ∀ i, Traversal (τ i)) {Δ : ℕ}
    (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) {γ : ℝ} (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 1)
    (C : ℕ → ℝ) (hC : ∀ M, 0 ≤ C M) :
    ∑ p : TraceOverlapPattern τ,
        (if EdgeRepeats p then (γ / 2) ^ Nat.card (Quotient p.square) * C (midCount p)
          else 0) ≤
      ∑ M ∈ Finset.range (Fintype.card (Occ τ) + 1),
        countLoss k (Fintype.card (Occ τ)) Δ ^ M *
          γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
          (Δ.factorial : ℝ) ^ (∑ i, (T i).exceptionalCount) *
          ((4 * (Fintype.card (Occ τ) : ℝ) + 1) * Fintype.card (Occ τ)) ^ rootCount T * C M := by
  rw [← Finset.sum_filter]
  have hmaps : ∀ p ∈ Finset.univ.filter (fun p : TraceOverlapPattern τ => EdgeRepeats p),
      midCount p ∈ Finset.range (Fintype.card (Occ τ) + 1) := by
    intro p _
    have hle : midCount p ≤ Fintype.card (Occ τ) := Finset.card_le_univ _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro M _
  have hfib : (Finset.univ.filter (fun p : TraceOverlapPattern τ => EdgeRepeats p)).filter
      (fun p => midCount p = M) =
      Finset.univ.filter (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ midCount p = M) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfib]
  calc ∑ p ∈ Finset.univ.filter
          (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ midCount p = M),
        (γ / 2) ^ Nat.card (Quotient p.square) * C (midCount p)
      = ∑ p ∈ Finset.univ.filter
          (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ midCount p = M),
        (γ / 2) ^ Nat.card (Quotient p.square) * C M := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2.2]
    _ = (∑ p ∈ Finset.univ.filter
          (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ midCount p = M),
        (γ / 2) ^ Nat.card (Quotient p.square)) * C M := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_edgeRepeats_midCount_le T hdeg hγ hγ1 M) (hC M)

private theorem prod_geometricWeight_eq (τ : Fin k → BipartiteShape) (T : ∀ i, Traversal (τ i))
    {γ : ℝ} (hγ0 : 0 < γ) (Δ : ℕ) :
    ∏ i, geometricWeight γ Δ (τ i) (T i) =
      γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
        (∏ i, Real.sqrt (hermiteFactorialWeight (τ i))) *
        (Δ.factorial : ℝ) ^ (∑ i, (T i).exceptionalCount) := by
  have hs : (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) = ∑ i, (((τ i).squares : ℝ) / 2) := by
    rw [Nat.cast_sum, Finset.sum_div]
  unfold geometricWeight
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs,
    Real.rpow_sum_of_pos hγ0]

/-- The word exponent is `1` plus the operator-norm exponents of the shapes. -/
theorem rpow_mul_rpow_eq_sum_twiceExponent (τ : Fin k → BipartiteShape) (hk : 2 ≤ k) {d : ℕ}
    (hd0 : (0 : ℝ) < d) :
    (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
        (wordIndex τ : ℝ)) / 2) * (d : ℝ) ^ (-((k - 2 : ℕ) : ℝ) / 2) =
      (d : ℝ) * (d : ℝ) ^ (∑ i, ((twiceExponent (τ i) : ℝ) / 2)) := by
  have hte : ∀ i, ((twiceExponent (τ i) : ℤ) : ℝ) =
      2 * ((τ i).squares : ℝ) + ((τ i).circles : ℝ) - 1 - (totalIndex (τ i) : ℝ) := by
    intro i
    unfold twiceExponent
    push_cast
    ring
  have hkey : ∑ i, ((twiceExponent (τ i) : ℤ) : ℝ) =
      ((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) - (wordIndex τ : ℝ) - (k : ℝ) := by
    simp only [hte, wordIndex, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  rw [← Real.rpow_add hd0, ← Finset.sum_div, hkey]
  generalize (((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ)) = E
  generalize ((wordIndex τ : ℕ) : ℝ) = W
  have h1 : (E - W) / 2 + -((k - 2 : ℕ) : ℝ) / 2 = 1 + (E - W - k) / 2 := by
    rw [Nat.cast_sub hk]
    push_cast
    ring
  rw [h1, Real.rpow_add hd0, Real.rpow_one]

/-- For `γ', F', RF, A, D'' ≥ 0`: if `Q = cL WB` and `∑_{M ≤ N} Q^M D'_M ≤ 4 Q^k y`, then
`∑_{M ≤ N} cL^M γ' F' RF A WB^M D'_M D'' ≤ 4 Q^k RF x P` whenever `x P = γ' A F' D'' y`. -/
theorem sum_pow_mul_le_of_sum_le {N k : ℕ} {cL WB A γ' F' RF D'' x y P Q : ℝ}
    (D' : ℕ → ℝ) (hQ : Q = cL * WB) (hγ' : 0 ≤ γ') (hF' : 0 ≤ F') (hRF : 0 ≤ RF) (hA : 0 ≤ A)
    (hD'' : 0 ≤ D'')
    (hsum : ∑ M ∈ Finset.range (N + 1), Q ^ M * D' M ≤ 4 * Q ^ k * y)
    (hP : x * P = (γ' * A * F') * (D'' * y)) :
    ∑ M ∈ Finset.range (N + 1), cL ^ M * γ' * F' * RF * (A * WB ^ M * D' M * D'') ≤
      4 * Q ^ k * RF * x * P := by
  have hc : 0 ≤ γ' * F' * A * D'' * RF :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hγ' hF') hA) hD'') hRF
  calc ∑ M ∈ Finset.range (N + 1), cL ^ M * γ' * F' * RF * (A * WB ^ M * D' M * D'')
      = (γ' * F' * A * D'' * RF) * ∑ M ∈ Finset.range (N + 1), Q ^ M * D' M := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro M _
        rw [hQ, mul_pow]
        ring
    _ ≤ (γ' * F' * A * D'' * RF) * (4 * Q ^ k * y) := mul_le_mul_of_nonneg_left hsum hc
    _ = 4 * Q ^ k * RF * (x * P) := by rw [hP]; ring
    _ = 4 * Q ^ k * RF * x * P := by ring

/-- **GW: the generic geometric word bound.** For `k ≥ 2` admissible shapes with traversals, active
degrees `≤ Δ`, indices `≤ I`, `m/d² = γ/2` with `1/4 ≤ γ ≤ 1` and `Q = wordLoss ≤ √d/2`, the
Gaussian trace moment of the word is at most `4 Q^k ((4n+1)n)^R d ∏ᵢ d^(eᵢ) wᵢ`, with `n` the number
of occurrences, `R` the number of roots, `eᵢ` the operator-norm exponent and `wᵢ` the geometric
weight of the `i`-th shape. -/
theorem integral_word_trace_le_geometric {d m : ℕ} (τ : Fin k → BipartiteShape)
    (T : ∀ i, Traversal (τ i)) (hk : 2 ≤ k) (hadm : ∀ i, Admissible (τ i)) {Δ I : ℕ}
    (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) (hidx : ∀ i s c, (τ i).index s c ≤ I)
    {γ : ℝ} (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 1)
    (hd : 0 < d) (hQ : wordLoss k (Fintype.card (Occ τ)) Δ I ≤ Real.sqrt d / 2) :
    (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i => (τ i).matrix v)).prod.trace
        ∂gaussianSample d m) ≤
      4 * wordLoss k (Fintype.card (Occ τ)) Δ I ^ k *
        ((4 * (Fintype.card (Occ τ) : ℝ) + 1) * Fintype.card (Occ τ)) ^ rootCount T * (d : ℝ) *
        ∏ i, ((d : ℝ) ^ ((twiceExponent (τ i) : ℝ) / 2) * geometricWeight γ Δ (τ i) (T i)) := by
  have hγ0 : 0 < γ := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : (m : ℝ) ≤ γ / 2 * (d : ℝ) ^ 2 := by
    have hd2 : (d : ℝ) ^ 2 ≠ 0 := by positivity
    rw [div_eq_iff hd2] at hcal
    exact le_of_eq hcal
  have hN : 1 ≤ Fintype.card (Occ τ) := by
    have : Nonempty (Occ τ) := ⟨⟨⟨0, by omega⟩, .inr (τ _).left⟩⟩
    exact Fintype.card_pos
  have hQ2 : 2 ≤ wordLoss k (Fintype.card (Occ τ)) Δ I := two_le_wordLoss (by omega) hN
  have hsum := sum_range_pow_mul_rpow_le hQ2 hd1 hQ k (Fintype.card (Occ τ))
  have hA0 : 0 ≤ ∏ i, Real.sqrt (hermiteFactorialWeight (τ i)) :=
    Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)
  have hexp' : (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
        (wordIndex τ : ℝ)) / 2) * (d : ℝ) ^ (-((k - 2 : ℕ) : ℝ) / 2) =
      (d : ℝ) * (d : ℝ) ^ (∑ i, ((twiceExponent (τ i) : ℝ) / 2)) :=
    rpow_mul_rpow_eq_sum_twiceExponent τ hk hd0
  have hP : (d : ℝ) * ∏ i, ((d : ℝ) ^ ((twiceExponent (τ i) : ℝ) / 2) *
        geometricWeight γ Δ (τ i) (T i)) =
      (γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
          (∏ i, Real.sqrt (hermiteFactorialWeight (τ i))) *
          (Δ.factorial : ℝ) ^ (∑ i, (T i).exceptionalCount)) *
        ((d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
          (wordIndex τ : ℝ)) / 2) * (d : ℝ) ^ (-((k - 2 : ℕ) : ℝ) / 2)) := by
    rw [Finset.prod_mul_distrib, prod_geometricWeight_eq τ T hγ0 Δ, ← Real.rpow_sum_of_pos hd0,
      hexp']
    ring
  have hC : ∀ M : ℕ, 0 ≤ (∏ i, Real.sqrt (hermiteFactorialWeight (τ i))) *
      ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) ^ M *
      (d : ℝ) ^ (-(max M (k - 2) : ℕ) / 2 : ℝ) *
      (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
        (wordIndex τ : ℝ)) / 2) := by
    intro M
    have hWB0 : 0 ≤ ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) ^ M := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg hA0 hWB0) (Real.rpow_nonneg hd0.le _))
      (Real.rpow_nonneg hd0.le _)
  rw [integral_matrixProduct_trace_overlap τ (by omega)]
  have step1 := Finset.sum_le_sum (fun (p : TraceOverlapPattern τ)
    (_ : p ∈ (Finset.univ : Finset (TraceOverlapPattern τ))) =>
      overlapWeight_le_ite_edgeRepeats τ hadm hdeg hidx hγ0.le hm hd p)
  have step2 := sum_ite_edgeRepeats_le T hdeg hγ hγ1
    (fun M => (∏ i, Real.sqrt (hermiteFactorialWeight (τ i))) *
      ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) ^ M *
      (d : ℝ) ^ (-(max M (k - 2) : ℕ) / 2 : ℝ) *
      (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
        (wordIndex τ : ℝ)) / 2)) hC
  have step3 := sum_pow_mul_le_of_sum_le (N := Fintype.card (Occ τ)) (k := k)
    (cL := countLoss k (Fintype.card (Occ τ)) Δ)
    (WB := (((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ))
    (A := ∏ i, Real.sqrt (hermiteFactorialWeight (τ i)))
    (γ' := γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2))
    (F' := (Δ.factorial : ℝ) ^ (∑ i, (T i).exceptionalCount))
    (RF := ((4 * (Fintype.card (Occ τ) : ℝ) + 1) * Fintype.card (Occ τ)) ^ rootCount T)
    (D'' := (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
        (wordIndex τ : ℝ)) / 2))
    (x := (d : ℝ)) (y := (d : ℝ) ^ (-((k - 2 : ℕ) : ℝ) / 2))
    (P := ∏ i, ((d : ℝ) ^ ((twiceExponent (τ i) : ℝ) / 2) * geometricWeight γ Δ (τ i) (T i)))
    (Q := wordLoss k (Fintype.card (Occ τ)) Δ I)
    (fun M => (d : ℝ) ^ (-(max M (k - 2) : ℕ) / 2 : ℝ)) rfl
    (Real.rpow_nonneg hγ0.le _) (pow_nonneg (Nat.cast_nonneg _) _) (by positivity) hA0
    (Real.rpow_nonneg hd0.le _) hsum hP
  exact (step1.trans step2).trans step3

theorem wordLoss_nonneg (k n Δ I : ℕ) : 0 ≤ wordLoss k n Δ I := by
  unfold wordLoss countLoss
  positivity

/-- The per-block loss with at most `r` roots per traversal. -/
noncomputable def rootedWordLoss (k n Δ I r : ℕ) : ℝ :=
  wordLoss k n Δ I * ((4 * (n : ℝ) + 1) * n) ^ r

theorem rootedWordLoss_nonneg (k n Δ I r : ℕ) : 0 ≤ rootedWordLoss k n Δ I r :=
  mul_nonneg (wordLoss_nonneg k n Δ I) (by positivity)

theorem rootedWordLoss_mono {k n n' Δ I r : ℕ} (hn : n ≤ n') :
    rootedWordLoss k n Δ I r ≤ rootedWordLoss k n' Δ I r := by
  unfold rootedWordLoss
  have h1 := wordLoss_mono (k := k) (Δ := Δ) (I := I) hn
  have hn' : (n : ℝ) ≤ n' := Nat.cast_le.mpr hn
  have h2 : ((4 * (n : ℝ) + 1) * n) ^ r ≤ ((4 * (n' : ℝ) + 1) * n') ^ r :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul (by linarith) hn' (Nat.cast_nonneg _) (by positivity)) r
  exact mul_le_mul h1 h2 (by positivity) ((wordLoss_nonneg k n Δ I).trans h1)

end EllipsoidFitting.Graph.GeometricWord

end

/-! ## `word_branch_bound` -/

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted
open OriginalEstimatesProof
variable {k : ℕ} {τ : Fin k → BipartiteShape}

/-- The graph word weight with literal vertex branching costs. -/
noncomputable def geometricWeight (γ : ℝ) (σ : BipartiteShape) (T : Traversal σ)
    (W : BranchWeights T) : ℝ :=
  γ ^ ((σ.squares : ℝ)/2) * Real.sqrt (hermiteFactorialWeight σ) * W.factor

theorem geometricWeight_nonneg {γ : ℝ} (hγ : 0≤γ) (σ : BipartiteShape) (T : Traversal σ)
    (W : BranchWeights T) : 0≤ geometricWeight γ σ T W := by
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hγ _) (Real.sqrt_nonneg _))
    (Nat.cast_nonneg _)

/-- For a word with active degrees `≤ Δ`, `1/4 ≤ γ ≤ 1` and `C ≥ 0`, the patterns with repeated edge
classes, weighted by `(γ/2)^S C(M)` with `S` the number of square classes and `M` the number of
middle occurrences, sum to at most
`Σ_{M ≤ N} countLoss^M γ^(Σ squares / 2) (∏ᵢ (W i).factor) ((4N+1)N)^R C(M)`, with `N` the
number of occurrences and `R` the number of roots. -/
private theorem sum_ite_edgeRepeats_le (T : ∀ i, Traversal (τ i))
    (W : ∀i,BranchWeights (T i)) {Δ : ℕ}
    (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) {γ : ℝ} (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 1)
    (C : ℕ → ℝ) (hC : ∀ M, 0 ≤ C M) :
    ∑ p : TraceOverlapPattern τ,
        (if EdgeRepeats p then (γ / 2) ^ Nat.card (Quotient p.square) * C (midCount p)
          else 0) ≤
      ∑ M ∈ Finset.range (Fintype.card (Occ τ) + 1),
        countLoss k (Fintype.card (Occ τ)) Δ ^ M *
          γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
          ((∏ i, (W i).factor : ℕ) : ℝ) *
          ((4 * (Fintype.card (Occ τ) : ℝ) + 1) * Fintype.card (Occ τ)) ^ rootCount T * C M := by
  rw [← Finset.sum_filter]
  have hmaps : ∀ p ∈ Finset.univ.filter (fun p : TraceOverlapPattern τ => EdgeRepeats p),
      midCount p ∈ Finset.range (Fintype.card (Occ τ) + 1) := by
    intro p _
    have hle : midCount p ≤ Fintype.card (Occ τ) := Finset.card_le_univ _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro M _
  have hfib : (Finset.univ.filter (fun p : TraceOverlapPattern τ => EdgeRepeats p)).filter
      (fun p => midCount p = M) =
      Finset.univ.filter (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ midCount p = M) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfib]
  calc ∑ p ∈ Finset.univ.filter
          (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ midCount p = M),
        (γ / 2) ^ Nat.card (Quotient p.square) * C (midCount p)
      = ∑ p ∈ Finset.univ.filter
          (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ midCount p = M),
        (γ / 2) ^ Nat.card (Quotient p.square) * C M := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2.2]
    _ = (∑ p ∈ Finset.univ.filter
          (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ midCount p = M),
        (γ / 2) ^ Nat.card (Quotient p.square)) * C M := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_edgeRepeats_midCount_le T W hdeg hγ hγ1 M) (hC M)

private theorem prod_geometricWeight_eq (τ : Fin k → BipartiteShape) (T : ∀ i, Traversal (τ i))
    (W : ∀i,BranchWeights (T i)) {γ : ℝ} (hγ0 : 0 < γ) :
    ∏ i, geometricWeight γ (τ i) (T i) (W i) =
      γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
        (∏ i, Real.sqrt (hermiteFactorialWeight (τ i))) *
        ((∏ i, (W i).factor : ℕ) : ℝ) := by
  have hs : (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) = ∑ i, (((τ i).squares : ℝ) / 2) := by
    rw [Nat.cast_sum, Finset.sum_div]
  unfold geometricWeight
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Nat.cast_prod, hs,
    Real.rpow_sum_of_pos hγ0]

/-- **GW: the generic geometric word bound.** For `k ≥ 2` admissible shapes with traversals, active
degrees `≤ Δ`, indices `≤ I`, `m/d² = γ/2` with `1/4 ≤ γ ≤ 1` and `Q = wordLoss ≤ √d/2`, the
Gaussian trace moment of the word is at most `4 Q^k ((4n+1)n)^R d ∏ᵢ d^(eᵢ) wᵢ`, with `n` the number
of occurrences, `R` the number of roots, `eᵢ` the operator-norm exponent and `wᵢ` the geometric
weight of the `i`-th shape. -/
theorem integral_word_trace_le_geometric {d m : ℕ} (τ : Fin k → BipartiteShape)
    (T : ∀ i, Traversal (τ i)) (W : ∀i,BranchWeights (T i)) (hk : 2 ≤ k) (hadm : ∀ i, Admissible (τ i)) {Δ I : ℕ}
    (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) (hidx : ∀ i s c, (τ i).index s c ≤ I)
    {γ : ℝ} (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 1)
    (hd : 0 < d) (hQ : wordLoss k (Fintype.card (Occ τ)) Δ I ≤ Real.sqrt d / 2) :
    (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i => (τ i).matrix v)).prod.trace
        ∂gaussianSample d m) ≤
      4 * wordLoss k (Fintype.card (Occ τ)) Δ I ^ k *
        ((4 * (Fintype.card (Occ τ) : ℝ) + 1) * Fintype.card (Occ τ)) ^ rootCount T * (d : ℝ) *
        ∏ i, ((d : ℝ) ^ ((twiceExponent (τ i) : ℝ) / 2) * geometricWeight γ (τ i) (T i) (W i)) := by
  have hγ0 : 0 < γ := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : (m : ℝ) ≤ γ / 2 * (d : ℝ) ^ 2 := by
    have hd2 : (d : ℝ) ^ 2 ≠ 0 := by positivity
    rw [div_eq_iff hd2] at hcal
    exact le_of_eq hcal
  have hN : 1 ≤ Fintype.card (Occ τ) := by
    have : Nonempty (Occ τ) := ⟨⟨⟨0, by omega⟩, .inr (τ _).left⟩⟩
    exact Fintype.card_pos
  have hQ2 : 2 ≤ wordLoss k (Fintype.card (Occ τ)) Δ I := two_le_wordLoss (by omega) hN
  have hsum := sum_range_pow_mul_rpow_le hQ2 hd1 hQ k (Fintype.card (Occ τ))
  have hA0 : 0 ≤ ∏ i, Real.sqrt (hermiteFactorialWeight (τ i)) :=
    Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)
  have hexp' : (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
        (wordIndex τ : ℝ)) / 2) * (d : ℝ) ^ (-((k - 2 : ℕ) : ℝ) / 2) =
      (d : ℝ) * (d : ℝ) ^ (∑ i, ((twiceExponent (τ i) : ℝ) / 2)) :=
    GeometricWord.rpow_mul_rpow_eq_sum_twiceExponent τ hk hd0
  have hP : (d : ℝ) * ∏ i, ((d : ℝ) ^ ((twiceExponent (τ i) : ℝ) / 2) *
        geometricWeight γ (τ i) (T i) (W i)) =
      (γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
          (∏ i, Real.sqrt (hermiteFactorialWeight (τ i))) *
          ((∏ i, (W i).factor : ℕ) : ℝ)) *
        ((d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
          (wordIndex τ : ℝ)) / 2) * (d : ℝ) ^ (-((k - 2 : ℕ) : ℝ) / 2)) := by
    rw [Finset.prod_mul_distrib, prod_geometricWeight_eq τ T W hγ0, ← Real.rpow_sum_of_pos hd0,
      hexp']
    ring
  have hC : ∀ M : ℕ, 0 ≤ (∏ i, Real.sqrt (hermiteFactorialWeight (τ i))) *
      ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) ^ M *
      (d : ℝ) ^ (-(max M (k - 2) : ℕ) / 2 : ℝ) *
      (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
        (wordIndex τ : ℝ)) / 2) := by
    intro M
    have hWB0 : 0 ≤ ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) ^ M := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg hA0 hWB0) (Real.rpow_nonneg hd0.le _))
      (Real.rpow_nonneg hd0.le _)
  rw [integral_matrixProduct_trace_overlap τ (by omega)]
  have step1 := Finset.sum_le_sum (fun (p : TraceOverlapPattern τ)
    (_ : p ∈ (Finset.univ : Finset (TraceOverlapPattern τ))) =>
      GeometricWord.overlapWeight_le_ite_edgeRepeats τ hadm hdeg hidx hγ0.le hm hd p)
  have step2 := sum_ite_edgeRepeats_le T W hdeg hγ hγ1
    (fun M => (∏ i, Real.sqrt (hermiteFactorialWeight (τ i))) *
      ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) ^ M *
      (d : ℝ) ^ (-(max M (k - 2) : ℕ) / 2 : ℝ) *
      (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
        (wordIndex τ : ℝ)) / 2)) hC
  have step3 := GeometricWord.sum_pow_mul_le_of_sum_le (N := Fintype.card (Occ τ)) (k := k)
    (cL := countLoss k (Fintype.card (Occ τ)) Δ)
    (WB := (((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ))
    (A := ∏ i, Real.sqrt (hermiteFactorialWeight (τ i)))
    (γ' := γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2))
    (F' := ((∏ i, (W i).factor : ℕ) : ℝ))
    (RF := ((4 * (Fintype.card (Occ τ) : ℝ) + 1) * Fintype.card (Occ τ)) ^ rootCount T)
    (D'' := (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
        (wordIndex τ : ℝ)) / 2))
    (x := (d : ℝ)) (y := (d : ℝ) ^ (-((k - 2 : ℕ) : ℝ) / 2))
    (P := ∏ i, ((d : ℝ) ^ ((twiceExponent (τ i) : ℝ) / 2) * geometricWeight γ (τ i) (T i) (W i)))
    (Q := wordLoss k (Fintype.card (Occ τ)) Δ I)
    (fun M => (d : ℝ) ^ (-(max M (k - 2) : ℕ) / 2 : ℝ)) rfl
    (Real.rpow_nonneg hγ0.le _) (Nat.cast_nonneg _) (by positivity) hA0
    (Real.rpow_nonneg hd0.le _) hsum hP
  exact (step1.trans step2).trans step3


end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

end

/-! ## `word_combination` -/

section

/-!
# Geometric word bound for combinations of shapes

Expanding the trace of a power of `X = Σⱼ cⱼ M_{σⱼ}` into words, every word moment is
nonnegative and bounded by GW, so the trace moment of `X` is at most `4 Q_r^(2q) d · 𝔪(X)^(2q)`,
with `Q_r` the rooted word loss and the geometric mass `𝔪(X) = Σⱼ |cⱼ| d^(eⱼ) wⱼ` (`eⱼ` the
operator-norm exponent and `wⱼ` the geometric weight of `σⱼ`). A word with a zero coefficient
contributes `0`, so only the shapes with a nonzero coefficient need to be admissible.
Markov's inequality on the trace then bounds the failure of a quadratic-form radius. The rooted
word loss is polynomial in the word size, and every constant is eventually below a fixed positive
power of `d`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GeometricWord
open OriginalEstimatesProof

/-- **GW for combinations.** Only the shapes with a nonzero coefficient need to be admissible. -/
theorem integral_trace_combination_pow_le {J : Type*} [Fintype J] {d m : ℕ}
    (σ : J → BipartiteShape) (T : ∀ j, Traversal (σ j)) (c : J → ℝ) (q : ℕ) (hq : 1 ≤ q)
    (hadm : ∀ j, c j ≠ 0 → Admissible (σ j)) {Δ I nmax r : ℕ}
    (hdeg : ∀ j x, activeDegree (σ j) x ≤ Δ) (hidx : ∀ j s t, (σ j).index s t ≤ I)
    (hsize : ∀ j, (σ j).squares + (σ j).circles ≤ nmax) (hroots : ∀ j, (T j).roots.card ≤ r)
    {γ : ℝ} (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 1)
    (hd : 0 < d) (hQ : wordLoss (2 * q) (2 * q * nmax) Δ I ≤ Real.sqrt d / 2) :
    (∫ v : Fin m → Fin d → ℝ, ((∑ j, c j • (σ j).matrix v) ^ (2 * q)).trace
        ∂gaussianSample d m) ≤
      4 * rootedWordLoss (2 * q) (2 * q * nmax) Δ I r ^ (2 * q) * (d : ℝ) *
        (∑ j, |c j| * ((d : ℝ) ^ ((twiceExponent (σ j) : ℝ) / 2) *
          geometricWeight γ Δ (σ j) (T j))) ^ (2 * q) := by
  have hk2 : 2 ≤ 2 * q := by omega
  have hγ0 : 0 ≤ γ := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hx0 : ∀ j, 0 ≤ (d : ℝ) ^ ((twiceExponent (σ j) : ℝ) / 2) *
      geometricWeight γ Δ (σ j) (T j) := fun j =>
    mul_nonneg (Real.rpow_nonneg hd0 _) (geometricWeight_nonneg hγ0 Δ (σ j) (T j))
  -- the bound on one word
  have hword : ∀ w : Fin (2 * q) → J,
      (∏ t, c (w t)) * (∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun t => (σ (w t)).matrix v)).prod.trace ∂gaussianSample d m) ≤
      (∏ t, |c (w t)|) * (4 * rootedWordLoss (2 * q) (2 * q * nmax) Δ I r ^ (2 * q) * (d : ℝ) *
        ∏ t, ((d : ℝ) ^ ((twiceExponent (σ (w t)) : ℝ) / 2) *
          geometricWeight γ Δ (σ (w t)) (T (w t)))) := by
    intro w
    have hprod0 : 0 ≤ ∏ t, ((d : ℝ) ^ ((twiceExponent (σ (w t)) : ℝ) / 2) *
        geometricWeight γ Δ (σ (w t)) (T (w t))) :=
      Finset.prod_nonneg (fun t _ => hx0 (w t))
    -- a word with a zero coefficient contributes `0`
    by_cases hzero : ∃ t, c (w t) = 0
    · obtain ⟨t₀, ht₀⟩ := hzero
      rw [Finset.prod_eq_zero (f := fun t => c (w t)) (Finset.mem_univ t₀) ht₀, zero_mul]
      exact mul_nonneg (Finset.prod_nonneg (fun t _ => abs_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (pow_nonneg (rootedWordLoss_nonneg _ _ _ _ _) _)) hd0) hprod0)
    push Not at hzero
    have hE0 := HorizontalChainMoments.integral_graphProduct_trace_nonneg (d := d) (m := m)
      (fun t => σ (w t))
    have hcard : Fintype.card (Occ (fun t => σ (w t))) ≤ 2 * q * nmax := by
      rw [card_occ]
      calc ∑ t, ((σ (w t)).squares + (σ (w t)).circles) ≤ ∑ _t : Fin (2 * q), nmax :=
            Finset.sum_le_sum (fun t _ => hsize (w t))
        _ = 2 * q * nmax := by simp
    have hmono := wordLoss_mono (k := 2 * q) (Δ := Δ) (I := I) hcard
    have hmonoR := rootedWordLoss_mono (k := 2 * q) (Δ := Δ) (I := I) (r := r) hcard
    -- GW for the word, with at most `r` roots per block
    have hGW : (∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun t => (σ (w t)).matrix v)).prod.trace ∂gaussianSample d m) ≤
        4 * rootedWordLoss (2 * q) (Fintype.card (Occ (fun t => σ (w t)))) Δ I r ^ (2 * q) *
          (d : ℝ) * ∏ t, ((d : ℝ) ^ ((twiceExponent (σ (w t)) : ℝ) / 2) *
            geometricWeight γ Δ (σ (w t)) (T (w t))) := by
      have h := integral_word_trace_le_geometric (d := d) (m := m) (fun t => σ (w t))
        (fun t => T (w t)) hk2 (fun t => hadm (w t) (hzero t)) (fun t y => hdeg (w t) y)
        (fun t s e => hidx (w t) s e) hcal hγ hγ1 hd (hmono.trans hQ)
      have hN : 1 ≤ Fintype.card (Occ (fun t => σ (w t))) := by
        have : Nonempty (Occ (fun t => σ (w t))) := ⟨⟨⟨0, by omega⟩, .inr (σ (w _)).left⟩⟩
        exact Fintype.card_pos
      set n := Fintype.card (Occ (fun t => σ (w t)))
      have hb : (1 : ℝ) ≤ (4 * (n : ℝ) + 1) * n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hN
        nlinarith
      have hR : rootCount (fun t => T (w t)) ≤ r * (2 * q) := by
        unfold rootCount
        calc ∑ t, (T (w t)).roots.card ≤ ∑ _t : Fin (2 * q), r :=
              Finset.sum_le_sum (fun t _ => hroots (w t))
          _ = r * (2 * q) := by simp [mul_comm]
      have hRF : ((4 * (n : ℝ) + 1) * n) ^ rootCount (fun t => T (w t)) ≤
          (((4 * (n : ℝ) + 1) * n) ^ r) ^ (2 * q) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hb hR
      refine h.trans ?_
      unfold rootedWordLoss
      have hA : 0 ≤ 4 * wordLoss (2 * q) n Δ I ^ (2 * q) :=
        mul_nonneg (by norm_num) (pow_nonneg (wordLoss_nonneg _ _ _ _) _)
      set P := ∏ t, ((d : ℝ) ^ ((twiceExponent (σ (w t)) : ℝ) / 2) *
        geometricWeight γ Δ (σ (w t)) (T (w t)))
      calc 4 * wordLoss (2 * q) n Δ I ^ (2 * q) *
            ((4 * (n : ℝ) + 1) * n) ^ rootCount (fun t => T (w t)) * (d : ℝ) * P
          ≤ 4 * wordLoss (2 * q) n Δ I ^ (2 * q) * (((4 * (n : ℝ) + 1) * n) ^ r) ^ (2 * q) *
              (d : ℝ) * P := by
            apply mul_le_mul_of_nonneg_right _ hprod0
            apply mul_le_mul_of_nonneg_right _ hd0
            exact mul_le_mul_of_nonneg_left hRF hA
        _ = 4 * (wordLoss (2 * q) n Δ I * ((4 * (n : ℝ) + 1) * n) ^ r) ^ (2 * q) * (d : ℝ) * P := by
            ring
    have hpow := pow_le_pow_left₀ (rootedWordLoss_nonneg _ _ _ _ _) hmonoR (2 * q)
    have hE : (∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun t => (σ (w t)).matrix v)).prod.trace ∂gaussianSample d m) ≤
        4 * rootedWordLoss (2 * q) (2 * q * nmax) Δ I r ^ (2 * q) * (d : ℝ) *
          ∏ t, ((d : ℝ) ^ ((twiceExponent (σ (w t)) : ℝ) / 2) *
            geometricWeight γ Δ (σ (w t)) (T (w t))) := by
      refine hGW.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) hd0) hprod0
    calc (∏ t, c (w t)) * (∫ v : Fin m → Fin d → ℝ,
          (List.ofFn (fun t => (σ (w t)).matrix v)).prod.trace ∂gaussianSample d m)
        ≤ |∏ t, c (w t)| * (∫ v : Fin m → Fin d → ℝ,
          (List.ofFn (fun t => (σ (w t)).matrix v)).prod.trace ∂gaussianSample d m) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hE0
      _ = (∏ t, |c (w t)|) * (∫ v : Fin m → Fin d → ℝ,
          (List.ofFn (fun t => (σ (w t)).matrix v)).prod.trace ∂gaussianSample d m) := by
          rw [Finset.abs_prod]
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (Finset.prod_nonneg (fun t _ => abs_nonneg _))
  -- expand the trace moment into word moments
  rw [HorizontalChainMoments.integral_finite_sum_trace_pow_eq_words c (fun j v => (σ j).matrix v)
    (fun j => (σ j).matrix_isPolyFn) (2 * q)]
  refine (Finset.sum_le_sum fun w _ => hword w).trans (le_of_eq ?_)
  rw [Fintype.sum_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp only [Finset.prod_mul_distrib]
  ring

/-- Markov's inequality: an event inside `{t ≤ f}` for an integrable `f ≥ 0` has probability at
most `E f / t`. -/
theorem measure_le_ofReal_integral_div {d m : ℕ} {f : (Fin m → Fin d → ℝ) → ℝ}
    (hf0 : ∀ v, 0 ≤ f v) (hf : Integrable f (gaussianSample d m)) {t : ℝ} (ht : 0 < t)
    {S : Set (Fin m → Fin d → ℝ)} (hS : S ⊆ {v | t ≤ f v}) :
    gaussianSample d m S ≤ ENNReal.ofReal ((∫ v, f v ∂gaussianSample d m) / t) := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf0) hf t
  calc gaussianSample d m S ≤ gaussianSample d m {v | t ≤ f v} := measure_mono hS
    _ = ENNReal.ofReal ((gaussianSample d m).real {v | t ≤ f v}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((le_div_iff₀ ht).mpr (by linarith))

/-- Markov's inequality on an even trace moment. -/
theorem measure_not_qfBound_le_trace_moment {d m : ℕ} (X : (Fin m → Fin d → ℝ) → Mat d)
    (hX : ∀ v, (X v).IsSymm) (hpoly : ∀ a b, IsPolyFn (fun v => X v a b)) (q : ℕ) (hq : 0 < q)
    {r : ℝ} (hr : 0 < r) :
    gaussianSample d m {v | ¬QFBound (X v) r} ≤
      ENNReal.ofReal ((∫ v, ((X v) ^ (2 * q)).trace ∂gaussianSample d m) / r ^ (2 * q)) :=
  measure_le_ofReal_integral_div (fun v => trace_pow_two_mul_nonneg (hX v) q)
    (IsPolyFn.trace_pow hpoly (2 * q)).integrable (pow_pos hr _)
    fun v hv => (pow_lt_trace_of_not_QFBound (hX v) hr.le hq hv).le

/-- The rooted word loss is at most `C n^(4Δ + 2 + 2r)` in the word size `n ≥ 1`. -/
theorem rootedWordLoss_le_poly (k Δ I r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      rootedWordLoss k n Δ I r ≤ C * (n : ℝ) ^ (4 * Δ + 2 + 2 * r) := by
  refine ⟨5 ^ (4 * Δ + 1) * (8 * ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) *
    ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ))) * 5 ^ r, by positivity, fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have heq : rootedWordLoss k n Δ I r =
      (8 * ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) * ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) * (n : ℝ)) *
        ((4 * (n : ℝ) + 1) ^ (4 * Δ + 1) * ((4 * (n : ℝ) + 1) * n) ^ r) := by
    unfold rootedWordLoss wordLoss countLoss
    ring
  rw [heq]
  have h5 : (4 * (n : ℝ) + 1) ^ (4 * Δ + 1) ≤ (5 * (n : ℝ)) ^ (4 * Δ + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h5r : ((4 * (n : ℝ) + 1) * n) ^ r ≤ (5 * (n : ℝ) ^ 2) ^ r :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  calc (8 * ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) * ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) * (n : ℝ)) *
        ((4 * (n : ℝ) + 1) ^ (4 * Δ + 1) * ((4 * (n : ℝ) + 1) * n) ^ r)
      ≤ (8 * ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) * ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) * (n : ℝ)) *
        ((5 * (n : ℝ)) ^ (4 * Δ + 1) * (5 * (n : ℝ) ^ 2) ^ r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h5 h5r (by positivity) (by positivity))
          (by positivity)
    _ = _ := by ring

/-- Every constant is eventually below a fixed positive power of `d`. -/
theorem eventually_const_le_rpow (A : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ d : ℕ in Filter.atTop, A ≤ (d : ℝ) ^ b :=
  ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop A

end EllipsoidFitting.Graph.GeometricWord

end
