import graph.exact_covariance

/-!
# Uniform finite-label injectivity deficits

This proves the scalar finite-label part of the backtracking calculation.
It does not identify the expectation of the whole semicircle residual with
an isolated backtracking term.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

/-- The fraction of injective maps among all maps from `k` labels to `n` labels. -/
noncomputable def finiteLabelRatio (n k : ℕ) : ℝ :=
  (n.descFactorial k : ℝ) / (n : ℝ) ^ k

theorem finiteLabelRatio_nonneg (n k : ℕ) : 0 ≤ finiteLabelRatio n k := by
  unfold finiteLabelRatio
  positivity

theorem finiteLabelRatio_le_one {n : ℕ} (hn : 0 < n) (k : ℕ) :
    finiteLabelRatio n k ≤ 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold finiteLabelRatio
  apply (div_le_one (pow_pos hnR k)).mpr
  exact_mod_cast Nat.descFactorial_le_pow n k

private theorem finiteLabelRatio_succ {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    finiteLabelRatio n (k + 1) = finiteLabelRatio n k * (1 - (k : ℝ) / n) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [finiteLabelRatio, Nat.descFactorial_succ, Nat.cast_mul,
    Nat.cast_sub hk, pow_succ]
  field_simp [hnR]

/-- A birthday-collision bound, uniform even when there are more requested labels
than available labels. The quadratic constant is deliberately not optimized. -/
theorem finiteLabelRatio_deficit_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 ≤ 1 - finiteLabelRatio n k ∧
      1 - finiteLabelRatio n k ≤ (k : ℝ) ^ 2 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨sub_nonneg.mpr (finiteLabelRatio_le_one hn k), ?_⟩
  have hbounded : ∀ l : ℕ, l ≤ n →
      1 - finiteLabelRatio n l ≤ (l : ℝ) ^ 2 / n := by
    intro l
    induction l with
    | zero => intro _; simp [finiteLabelRatio]
    | succ l ih =>
      intro hl
      have hprev := ih (by omega : l ≤ n)
      rw [finiteLabelRatio_succ hn (by omega : l ≤ n)]
      have hmul := mul_le_mul_of_nonneg_right (finiteLabelRatio_le_one hn l)
        (show 0 ≤ (l : ℝ) / n by positivity)
      have hid : 1 - finiteLabelRatio n l * (1 - (l : ℝ) / n) =
          (1 - finiteLabelRatio n l) + finiteLabelRatio n l * ((l : ℝ) / n) := by ring
      rw [hid]
      calc
        _ ≤ (l : ℝ) ^ 2 / n + (l : ℝ) / n := by simpa using add_le_add hprev hmul
        _ ≤ ((l + 1 : ℕ) : ℝ) ^ 2 / n := by
          rw [← add_div]
          apply (div_le_div_iff_of_pos_right hnR).mpr
          push_cast
          nlinarith [show (0 : ℝ) ≤ l from Nat.cast_nonneg l]
  by_cases hk : k ≤ n
  · exact hbounded k hk
  · have hz : n.descFactorial k = 0 := Nat.descFactorial_of_lt (by omega)
    simp only [finiteLabelRatio, hz, Nat.cast_zero, zero_div, sub_zero]
    apply (le_div_iff₀ hnR).mpr
    have hkn : (n : ℝ) ≤ k := by exact_mod_cast (by omega : n ≤ k)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith

noncomputable def finiteLabelFactor (d m a b : ℕ) : ℝ :=
  finiteLabelRatio d a * finiteLabelRatio m b

theorem finiteLabelFactor_deficit_le {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (a b : ℕ) :
    0 ≤ 1 - finiteLabelFactor d m a b ∧
      1 - finiteLabelFactor d m a b ≤ (a : ℝ) ^ 2 / d + (b : ℝ) ^ 2 / m := by
  have had := finiteLabelRatio_deficit_le hd a
  have hbm := finiteLabelRatio_deficit_le hm b
  have ha0 := finiteLabelRatio_nonneg d a
  have hb0 := finiteLabelRatio_nonneg m b
  have ha1 := finiteLabelRatio_le_one hd a
  have hb1 := finiteLabelRatio_le_one hm b
  unfold finiteLabelFactor
  constructor
  · nlinarith
  · nlinarith [mul_nonneg had.1 hbm.1]

/-- Variance normalization sums the complete isolated finite-label bias without
an extra factor for the number of shapes or their signed representation. -/
theorem normalized_finiteLabel_deficit_le {ι : Type*} [Fintype ι]
    {d m Dv : ℕ} (hd : 0 < d) (hm : 0 < m) (w : ι → ℝ) (a b : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    (ha : ∀ i, a i ≤ Dv) (hb : ∀ i, b i ≤ Dv) :
    0 ≤ 1 - ∑ i, w i * finiteLabelFactor d m (a i) (b i) ∧
      1 - ∑ i, w i * finiteLabelFactor d m (a i) (b i) ≤
        (Dv : ℝ) ^ 2 / d + (Dv : ℝ) ^ 2 / m := by
  have heq : 1 - ∑ i, w i * finiteLabelFactor d m (a i) (b i) =
      ∑ i, w i * (1 - finiteLabelFactor d m (a i) (b i)) := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hnorm]
  rw [heq]
  constructor
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i) (finiteLabelFactor_deficit_le hd hm (a i) (b i)).1
  · calc
      _ ≤ ∑ i, w i * ((Dv : ℝ) ^ 2 / d + (Dv : ℝ) ^ 2 / m) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hw i)
        apply (finiteLabelFactor_deficit_le hd hm (a i) (b i)).2.trans
        apply add_le_add
        · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ha i) 2
        · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb i) 2
      _ = _ := by rw [← Finset.sum_mul, hnorm, one_mul]

end EllipsoidFitting.Graph
