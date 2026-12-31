import Mathlib

/-! # A common horizon for the predictable drift

Reserving a subquadratic block and shifting the sample size by order d
change only o(d²) summands. The estimate is uniform over bounded drift
coefficients, including arbitrary bounded extensions past the last cut.
-/

open Filter Finset
open scoped Topology

namespace EllipsoidFitting.CriticalCLT.CenteredLoss

private lemma sum_gap {c : ℕ → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) (m n : ℕ) :
    |(∑ i ∈ range m, c i) - ∑ i ∈ range n, c i| ≤ |(m:ℝ) - n| * C := by
  have aux {j k : ℕ} (h : j ≤ k) :
      |(∑ i ∈ range k, c i) - ∑ i ∈ range j, c i| ≤ |(k:ℝ) - j| * C := by
    rw [← sum_range_add_sum_Ico c h, add_sub_cancel_left,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h : (j:ℝ) ≤ k))]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hc i)).trans_eq ?_)
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h]
  rcases le_total n m with h|h
  · exact aux h
  rw [abs_sub_comm, abs_sub_comm (m:ℝ)]
  exact aux h

private lemma floor_scale {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun d : ℕ => (⌊ρ * (d:ℝ)^2⌋₊ : ℝ) / (d:ℝ)^2) atTop (𝓝 ρ) := by
  have hi : Tendsto (fun d : ℕ => 1 / (d:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hh := (hi.pow 2).const_sub ρ
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    rw [div_pow, one_pow, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))

/-- Replacing the first-block length by the common deterministic horizon
changes the normalized drift by a uniformly vanishing amount.
Paper: Companion Lemma 8.4. -/
theorem common_schedule {ρ z : ℝ} (hρ : 0 ≤ ρ) {n r : ℕ → ℕ}
    (hr : Tendsto (fun d => (r d : ℝ) / (d : ℝ)^2) atTop (𝓝 0))
    (hn : Tendsto (fun d => ((n d : ℝ) + r d - ρ * (d : ℝ)^2) / d) atTop (𝓝 z))
    {C : ℝ} (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ c : ℕ → ℝ, (∀ i, |c i| ≤ C) →
      |(2 / (d : ℝ)^2) * ((∑ i ∈ range (n d), c i) -
        ∑ i ∈ range ⌊ρ * (d : ℝ)^2⌋₊, c i)| < ε := by
  have hi : Tendsto (fun d : ℕ => 1 / (d:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsize : Tendsto (fun d => (n d : ℝ) / (d:ℝ)^2) atTop (𝓝 ρ) := by
    have hh := ((hn.mul hi).sub hr).const_add ρ
    rw [mul_zero, sub_zero, add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    field_simp
    ring
  have hgap := ((hsize.sub (floor_scale hρ)).const_mul (2 * C)).abs
  rw [sub_self, mul_zero, abs_zero] at hgap
  filter_upwards [hgap.eventually_lt_const hε] with d hd
  intro c hc
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (d:ℝ)^2)]
  rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC), ← sub_div,
    abs_div, abs_of_nonneg (sq_nonneg (d:ℝ))] at hd
  refine lt_of_le_of_lt ?_ hd
  rw [show ∀ D X : ℝ, 2 * C * (X / D) = 2 / D * (X * C) by intros; ring]
  exact mul_le_mul_of_nonneg_left (sum_gap hc _ _) (by positivity)

end EllipsoidFitting.CriticalCLT.CenteredLoss
