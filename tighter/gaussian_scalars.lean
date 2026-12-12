import Mathlib

/-!
# Scalar bookkeeping for the Gaussian gap (GAP_G) and the Gaussian fit (FIT_G)

All statements here are elementary real inequalities. They carry the numerical constants of the
two Gaussian geometric inputs of the tighter-window argument:

* GAP_G (`n = ⌈(1+f) μ_d⌉`): the escape margin `√(n-3) - √μ_d ≥ f d / 7`, the deviation
  `t = f d / 14`, the tail `exp(-t²/2) = exp(-f² d²/392)`, and the objective bookkeeping
  `(1/(2n)) (2/d) d (f d / 14)² ≥ f²/98` for `n ≤ d²/2`.
* FIT_G (`n = ⌊(1-f) μ_d⌋`): the *corrected* width `w ≥ (1/2 - s) d - 4 s √d - 2` with `s = f/16`
  still leaves the margin `w - √n ≥ f d / 8`, the deviation `t = f d / 16` and the tail
  `2 exp(-t²/4) = 2 exp(-f² d²/1024)`; the condition-number constants
  `κ = (3+s)/s ≤ 49/f`, `1/κ ≥ f/49`, `25 κ ≤ 1225/f`.

Here `μ_d = d(d+1)/4`. We write `r = √d` and use the hypothesis `r ^ 2 = d` where convenient.
-/

namespace EllipsoidFitting.TighterWindow

open Real

/-- `μ_d = d(d+1)/4 = D_d/2`. -/
noncomputable def muD (d : ℝ) : ℝ := d * (d + 1) / 4

theorem muD_ge (d : ℝ) (hd : 0 ≤ d) : d ^ 2 / 4 ≤ muD d := by
  unfold muD; nlinarith

/-- `√μ_d ≥ d/2`. -/
theorem sqrt_muD_ge (d : ℝ) (hd : 0 ≤ d) : d / 2 ≤ Real.sqrt (muD d) := by
  apply Real.le_sqrt_of_sq_le
  have := muD_ge d hd; nlinarith

/-- `√μ_d ≤ d/2 + 1/4`. -/
theorem sqrt_muD_le (d : ℝ) (hd : 0 ≤ d) : Real.sqrt (muD d) ≤ d / 2 + 1 / 4 := by
  rw [Real.sqrt_le_left (by positivity)]
  unfold muD; nlinarith

/-- `√(1+f) - 1 ≥ f/3` for `0 ≤ f ≤ 3`. -/
theorem sqrt_one_add_sub_one_ge {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 3) :
    f / 3 ≤ Real.sqrt (1 + f) - 1 := by
  have : 1 + f / 3 ≤ Real.sqrt (1 + f) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

/-- `√(1-f) ≤ 1 - f/2` for `0 ≤ f ≤ 1`. -/
theorem sqrt_one_sub_le {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    Real.sqrt (1 - f) ≤ 1 - f / 2 := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- `√(x - c) ≥ √x - c/√x` for `c ≤ x`, `0 ≤ c`. -/
theorem sqrt_sub_ge {x c : ℝ} (hc : 0 ≤ c) (hcx : c ≤ x) (hx : 0 < x) :
    Real.sqrt x - c / Real.sqrt x ≤ Real.sqrt (x - c) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  rcases le_or_gt (Real.sqrt x - c / Real.sqrt x) 0 with h | h
  · exact le_trans h (Real.sqrt_nonneg _)
  · apply Real.le_sqrt_of_sq_le
    have hc2 : (c / Real.sqrt x) ^ 2 = c ^ 2 / x := by rw [div_pow, hsq]
    have hc1 : Real.sqrt x * (c / Real.sqrt x) = c := by field_simp
    have e : (Real.sqrt x - c / Real.sqrt x) ^ 2 = x - 2 * c + c ^ 2 / x := by
      rw [sub_sq, hsq, hc2, mul_assoc, hc1]
    rw [e]
    have : c ^ 2 / x ≤ c := by
      rw [div_le_iff₀ hx]; nlinarith
    linarith

/-! ## GAP_G -/

/-- **GAP_G escape margin.** If `n ≥ (1+f) μ_d` with `0 < f ≤ 1/2`, `d ≥ 4`, `f d² ≥ 252`, then
`√(n - 3) - √μ_d ≥ f d / 7`. (The Gaussian mean `E‖g_{n-1}‖ ≥ √(n-3)` is used; this is weaker
than the source's `√(n-2)` and hence more conservative.) -/
theorem gap_escape_margin {d f n : ℝ} (hd : 4 ≤ d) (hf0 : 0 < f) (hf1 : f ≤ 1 / 2)
    (hfd : 252 ≤ f * d ^ 2) (hn : (1 + f) * muD d ≤ n) :
    f * d / 7 ≤ Real.sqrt (n - 3) - Real.sqrt (muD d) := by
  have hmu : d ^ 2 / 4 ≤ muD d := muD_ge d (by linarith)
  have hmu0 : 0 < muD d := by nlinarith
  set x := (1 + f) * muD d with hx
  have hx0 : 0 < x := by positivity
  have hx3 : 3 ≤ x := by nlinarith
  -- `√(n-3) ≥ √(x-3) ≥ √x - 3/√x`
  have h1 : Real.sqrt (x - 3) ≤ Real.sqrt (n - 3) := Real.sqrt_le_sqrt (by linarith)
  have h2 := sqrt_sub_ge (x := x) (c := 3) (by norm_num) hx3 hx0
  -- `√x = √(1+f) √μ ≥ (1 + f/3) √μ`
  have h3 : Real.sqrt x = Real.sqrt (1 + f) * Real.sqrt (muD d) := by
    rw [hx, Real.sqrt_mul (by linarith)]
  have h4 := sqrt_one_add_sub_one_ge hf0.le (by linarith)
  have h5 := sqrt_muD_ge d (by linarith)
  -- `√x ≥ d/2`, so `3/√x ≤ 6/d`
  have hsx : d / 2 ≤ Real.sqrt x := by
    rw [h3]
    have : 1 ≤ Real.sqrt (1 + f) := by linarith
    nlinarith [Real.sqrt_nonneg (muD d)]
  have h6 : 3 / Real.sqrt x ≤ 6 / d := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h7 : 6 / d ≤ f * d / 42 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h8 : Real.sqrt x - Real.sqrt (muD d) ≥ f / 3 * Real.sqrt (muD d) := by
    rw [h3]; nlinarith [Real.sqrt_nonneg (muD d)]
  have h9 : f / 3 * Real.sqrt (muD d) ≥ f * d / 6 := by nlinarith
  linarith

/-- The deviation `t = f d / 14` leaves margin `f d / 14`. -/
theorem gap_margin_after_deviation {d f a w : ℝ} (h : f * d / 7 ≤ a - w) :
    f * d / 14 ≤ a - w - f * d / 14 := by linarith

/-- The tail exponent of GAP_G: `(f d / 14)² / 2 = f² d² / 392`. -/
theorem gap_tail_exponent (f d : ℝ) : (f * d / 14) ^ 2 / 2 = f ^ 2 * d ^ 2 / 392 := by ring

/-- `n ≤ (1+f) μ_d + 1 ≤ d²/2` for `f ≤ 1/2`, `d ≥ 5`. -/
theorem gap_n_le_half_sq {d f n : ℝ} (hd : 5 ≤ d) (hf1 : f ≤ 1 / 2)
    (hn : n ≤ (1 + f) * muD d + 1) : n ≤ d ^ 2 / 2 := by
  unfold muD at hn
  have : (1 + f) * (d * (d + 1) / 4) ≤ (3 / 2) * (d * (d + 1) / 4) := by
    apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

/-- **GAP_G objective bookkeeping.** If the centered residual has squared norm at least
`‖R‖_F² (f d / 14)²` in Frobenius-standard units, the features are scaled by `√(2/d)` (squared
factor `2/d`), `‖R‖_F² ≥ d`, and `0 < n ≤ d²/2`, then the loss `(1/(2n)) · (2/d) · that` is at least
`f²/98`. -/
theorem gap_objective_bookkeeping {d f n F S : ℝ} (hd : 0 < d) (hn0 : 0 < n)
    (hn : n ≤ d ^ 2 / 2) (hF : d ≤ F) (hS : F * (f * d / 14) ^ 2 ≤ S) :
    f ^ 2 / 98 ≤ 1 / (2 * n) * (2 / d * S) := by
  have h1 : d * (f * d / 14) ^ 2 ≤ S := le_trans (by nlinarith [sq_nonneg (f * d / 14)]) hS
  rw [show 1 / (2 * n) * (2 / d * S) = S / (n * d) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  have : f ^ 2 / 98 * (n * d) ≤ f ^ 2 / 98 * (d ^ 2 / 2 * d) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  nlinarith

/-! ## FIT_G -/

/-- **FIT_G corrected width margin.** With `s = f/16`, `n ≤ (1-f) μ_d`, `a ≤ √n` (Gaussian mean
`E‖g_n‖ ≤ √n`), and the *corrected* width bound `w ≥ (1/2 - s) d - 4 s √d - 2`, we have
`w - a ≥ f d / 8` as soon as `√d ≥ 8` and `f d ≥ 72`. The lower-order term `4 s √d = f √d / 4` is
absorbed into `f d / 32`. -/
theorem fit_width_margin {d r f n a w : ℝ} (hr : r ^ 2 = d) (hr8 : 8 ≤ r) (hf0 : 0 < f)
    (hf1 : f ≤ 1) (hfd : 72 ≤ f * d) (hn : n ≤ (1 - f) * muD d)
    (ha : a ≤ Real.sqrt n)
    (hw : (1 / 2 - f / 16) * d - 4 * (f / 16) * r - 2 ≤ w) :
    f * d / 8 ≤ w - a := by
  have hd : 0 ≤ d := by rw [← hr]; positivity
  have h1 : Real.sqrt n ≤ Real.sqrt (1 - f) * Real.sqrt (muD d) := by
    rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt hn
  have h2 := sqrt_one_sub_le hf0.le hf1
  have h3 := sqrt_muD_le d hd
  have h4 : Real.sqrt (1 - f) * Real.sqrt (muD d) ≤ (1 - f / 2) * (d / 2 + 1 / 4) := by
    apply mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by linarith)
  -- lower-order term: `f r / 4 ≤ f d / 32` since `r ≥ 8`
  have h5 : f * r / 4 ≤ f * d / 32 := by
    rw [← hr]; nlinarith [mul_nonneg (mul_nonneg hf0.le (by linarith : (0:ℝ) ≤ r)) (by linarith : (0:ℝ) ≤ r - 8)]
  nlinarith

/-- The lower-order correction `4 s √d` with `s = f/16` is at most `f d / 32` once `√d ≥ 8`. -/
theorem fit_correction_lower_order {d r f : ℝ} (hr : r ^ 2 = d) (hr8 : 8 ≤ r) (hf0 : 0 ≤ f) :
    4 * (f / 16) * r ≤ f * d / 32 := by
  rw [← hr]; nlinarith [mul_nonneg (mul_nonneg hf0 (by linarith : (0:ℝ) ≤ r)) (by linarith : (0:ℝ) ≤ r - 8)]

/-- The deviation `t = f d / 16` leaves margin `f d / 16`. -/
theorem fit_margin_after_deviation {d f w a : ℝ} (h : f * d / 8 ≤ w - a) :
    f * d / 16 ≤ w - a - f * d / 16 := by linarith

/-- The tail exponent of FIT_G: `(f d / 16)² / 4 = f² d² / 1024`. -/
theorem fit_tail_exponent (f d : ℝ) : (f * d / 16) ^ 2 / 4 = f ^ 2 * d ^ 2 / 1024 := by ring

/-- Condition number `κ = (3+s)/s` with `s = f/16`. -/
noncomputable def kappaOf (f : ℝ) : ℝ := (3 + f / 16) / (f / 16)

theorem kappaOf_eq {f : ℝ} (hf : 0 < f) : kappaOf f = 48 / f + 1 := by
  unfold kappaOf; field_simp; ring

theorem kappaOf_le {f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1) : kappaOf f ≤ 49 / f := by
  rw [kappaOf_eq hf0, show (49 : ℝ) / f = 48 / f + 1 / f by ring]
  have : 1 ≤ 1 / f := by rw [le_div_iff₀ hf0]; linarith
  linarith

theorem kappaOf_pos {f : ℝ} (hf0 : 0 < f) : 0 < kappaOf f := by
  rw [kappaOf_eq hf0]; positivity

theorem inv_kappaOf_ge {f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1) : f / 49 ≤ 1 / kappaOf f := by
  rw [div_le_div_iff₀ (by norm_num) (kappaOf_pos hf0)]
  have := kappaOf_le hf0 hf1
  have h : f * kappaOf f ≤ f * (49 / f) := mul_le_mul_of_nonneg_left this hf0.le
  rw [mul_div_cancel₀ _ hf0.ne'] at h
  linarith

theorem twentyFive_kappaOf_le {f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1) :
    25 * kappaOf f ≤ 1225 / f := by
  have := kappaOf_le hf0 hf1
  rw [show (1225 : ℝ) / f = 25 * (49 / f) by ring]
  linarith

/-- The elementary inequality `(a² - c)/(a + b) ≥ a - b - c/a` (`a > 0`, `b, c ≥ 0`). -/
theorem div_ge_sub_sub {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a - b - c / a ≤ (a ^ 2 - c) / (a + b) := by
  rw [le_div_iff₀ (by linarith)]
  have : c / a * b ≥ 0 := by positivity
  have e : (a - b - c / a) * (a + b) = a ^ 2 - b ^ 2 - c - c / a * b := by
    field_simp; ring
  nlinarith [sq_nonneg b]

end EllipsoidFitting.TighterWindow
