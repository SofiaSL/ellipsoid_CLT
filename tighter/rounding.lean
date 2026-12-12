import tighter.rate_asymptotics

/-!
# Center conversion and integer rounding (worker A05)

The center is `μ_d = D/2 = d(d+1)/4` with `D = d(d+1)/2`. The endpoint sample counts are
`m₋ = ⌊(1 - f) μ_d⌋` and `m₊ = ⌈(1 + f) μ_d⌉`. This file proves

* `μ_d - d^2/4 = d/4`, and the conversion of relative slacks between the centers `μ_d` and
  `d^2/4`, losing a factor `2` in the slack once `d f(d) ≥ 1 + f(d)`;
* the floor/ceiling bounds and the universal properties (`m ≤ (1-f)μ ↔ m ≤ m₋`, and
  `(1+f)μ ≤ m ↔ m₊ ≤ m`) used to pass from the endpoints to all sequences by monotonicity;
* eventual membership of `m₋, m₊` in `[d^2/5, 3 d^2/10]` whenever `f → 0`.

Pure real/integer statements; no probabilistic hypothesis.
-/

open Filter Topology

namespace EllipsoidFitting.TighterWindow

/-- The center `μ_d = d(d+1)/4`. -/
noncomputable def center (d : ℕ) : ℝ := (d : ℝ) * (d + 1) / 4

theorem center_nonneg (d : ℕ) : 0 ≤ center d := by unfold center; positivity

theorem center_sub_sq (d : ℕ) : center d - (d : ℝ) ^ 2 / 4 = d / 4 := by unfold center; ring

/-- `m₋ = ⌊(1 - f) μ_d⌋`. -/
noncomputable def mMinus (f : ℕ → ℝ) (d : ℕ) : ℕ := ⌊(1 - f d) * center d⌋₊

/-- `m₊ = ⌈(1 + f) μ_d⌉`. -/
noncomputable def mPlus (f : ℕ → ℝ) (d : ℕ) : ℕ := ⌈(1 + f d) * center d⌉₊

variable {f : ℕ → ℝ} {d : ℕ}

theorem mMinus_le (hf : f d ≤ 1) : (mMinus f d : ℝ) ≤ (1 - f d) * center d :=
  Nat.floor_le (mul_nonneg (by linarith) (center_nonneg d))

theorem sub_one_lt_mMinus : (1 - f d) * center d - 1 < mMinus f d := by
  have := Nat.lt_floor_add_one ((1 - f d) * center d)
  unfold mMinus; linarith

theorem le_mPlus : (1 + f d) * center d ≤ mPlus f d := Nat.le_ceil _

theorem mPlus_lt (hf : -1 ≤ f d) : (mPlus f d : ℝ) < (1 + f d) * center d + 1 :=
  Nat.ceil_lt_add_one (mul_nonneg (by linarith) (center_nonneg d))

/-- Every integer below `(1 - f) μ_d` is at most `m₋`. -/
theorem le_mMinus_of_le {m : ℕ} (h : (m : ℝ) ≤ (1 - f d) * center d) : m ≤ mMinus f d :=
  Nat.le_floor h

/-- Every integer above `(1 + f) μ_d` is at least `m₊`. -/
theorem mPlus_le_of_le {m : ℕ} (h : (1 + f d) * center d ≤ m) : mPlus f d ≤ m :=
  Nat.ceil_le.mpr h

/-- Eventual membership of `m₋` in `[d^2/5, 3 d^2/10]` when `f → 0`. -/
theorem eventually_mMinus_mem (hf : Tendsto f atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 5 ≤ mMinus f d ∧ (mMinus f d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10 := by
  filter_upwards [hf.eventually_le_const (show (0 : ℝ) < 1 / 10 by norm_num),
    hf.eventually_const_le (show (-(1 / 10) : ℝ) < 0 by norm_num), eventually_ge_atTop 15]
    with d h1 h2 hd
  have hd' : (15 : ℝ) ≤ d := by exact_mod_cast hd
  have hlo := sub_one_lt_mMinus (f := f) (d := d)
  have hhi := mMinus_le (f := f) (d := d) (by linarith)
  unfold center at hlo hhi
  have hc : 0 ≤ (d : ℝ) * (d + 1) := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h1 hc]
  · nlinarith [mul_le_mul_of_nonneg_right h2 hc]

/-- Eventual membership of `m₊` in `[d^2/5, 3 d^2/10]` when `f → 0`. -/
theorem eventually_mPlus_mem (hf : Tendsto f atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 5 ≤ mPlus f d ∧ (mPlus f d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10 := by
  filter_upwards [hf.eventually_le_const (show (0 : ℝ) < 1 / 10 by norm_num),
    hf.eventually_const_le (show (-(1 / 10) : ℝ) < 0 by norm_num), eventually_ge_atTop 15]
    with d h1 h2 hd
  have hd' : (15 : ℝ) ≤ d := by exact_mod_cast hd
  have hlo := le_mPlus (f := f) (d := d)
  have hhi := mPlus_lt (f := f) (d := d) (by linarith)
  unfold center at hlo hhi
  have hc : 0 ≤ (d : ℝ) * (d + 1) := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h1 hc, mul_le_mul_of_nonneg_right h2 hc]
  · nlinarith [mul_le_mul_of_nonneg_right h1 hc, mul_le_mul_of_nonneg_right h2 hc]

/-- Both endpoints for `f_K`. -/
theorem eventually_endpoints_mem_fK (K : ℝ) :
    ∀ᶠ d : ℕ in atTop,
      ((d : ℝ) ^ 2 / 5 ≤ mMinus (fK K) d ∧ (mMinus (fK K) d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) ∧
      ((d : ℝ) ^ 2 / 5 ≤ mPlus (fK K) d ∧ (mPlus (fK K) d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) :=
  (eventually_mMinus_mem (tendsto_fK K)).and (eventually_mPlus_mem (tendsto_fK K))

/-! ## Center conversion between `d(d+1)/4` and `d^2/4` -/

section Conversion

variable {x : ℝ}

/-- `(1 - 2x) d^2/4 ≤ (1 - x) μ_d` for `x ≥ 0`. -/
theorem sq_lower_le_center_lower (hx : 0 ≤ x) :
    (1 - 2 * x) * ((d : ℝ) ^ 2 / 4) ≤ (1 - x) * center d := by
  unfold center
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have hdd : (0 : ℝ) ≤ d * (d - 1) := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ d := by exact_mod_cast h
      nlinarith
  nlinarith [mul_nonneg hx hdd]

/-- `(1 + x) μ_d ≤ (1 + 2x) d^2/4` once `1 + x ≤ x d`. -/
theorem center_upper_le_sq_upper (hxd : 1 + x ≤ x * d) :
    (1 + x) * center d ≤ (1 + 2 * x) * ((d : ℝ) ^ 2 / 4) := by
  unfold center
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  nlinarith [mul_le_mul_of_nonneg_left hxd hd]

/-- `(1 - 2x) μ_d ≤ (1 - x) d^2/4` once `1 + x ≤ x d` and `x ≥ 0`. -/
theorem center_lower_le_sq_lower (hx : 0 ≤ x) (hxd : 1 + x ≤ x * d) :
    (1 - 2 * x) * center d ≤ (1 - x) * ((d : ℝ) ^ 2 / 4) := by
  unfold center
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  nlinarith [mul_le_mul_of_nonneg_left hxd hd, mul_nonneg hx hd]

/-- `(1 + x) d^2/4 ≤ (1 + 2x) μ_d` for `x ≥ 0`. -/
theorem sq_upper_le_center_upper (hx : 0 ≤ x) :
    (1 + x) * ((d : ℝ) ^ 2 / 4) ≤ (1 + 2 * x) * center d := by
  unfold center
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  nlinarith [mul_nonneg hx (mul_nonneg hd hd), mul_nonneg hx hd]

end Conversion

/-- For `f_K` with `K > 0`, eventually `0 ≤ f_K` and `1 + f_K ≤ f_K d`, so both center
conversions apply. -/
theorem eventually_fK_conversion {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℕ in atTop, 0 ≤ fK K d ∧ 1 + fK K d ≤ fK K d * d := by
  filter_upwards [(tendsto_natCast_mul_fK hK).eventually_ge_atTop 2,
    eventually_fK_le K one_pos] with d h1 h2
  exact ⟨fK_nonneg hK.le d, by linarith [mul_comm (d : ℝ) (fK K d)]⟩

end EllipsoidFitting.TighterWindow
