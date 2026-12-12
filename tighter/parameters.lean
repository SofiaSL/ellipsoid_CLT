import Mathlib

/-!
# Scalar parameters of the tighter window (worker A05)

The joint parameter derivation of the tighter relative window chooses, for the dimension `d` and
the logarithmic scale `L = log (e d)`,

* upper side: `β = d^(-1/7) L^(-2/7)`, `γ = β/d`, `h = β L`;
* lower side: `β = d^(-1/7) L^(1/7)`, `γ = β/(d L)`, `h = β`.

Algebra is separated from asymptotics: every balance is first proved for an arbitrary `β > 0`
satisfying the positive identity `β^7 d L^2 = 1` (upper) or `β^7 d = L` (lower), by field
algebra and square-root lemmas only. Afterwards the `rpow` definitions are shown to satisfy the
identities, and exact `rpow` forms of the terms and of the failure-probability exponents follow.

Everything in this file is a pure real-number statement; no probabilistic hypothesis occurs.
-/

open Real

namespace EllipsoidFitting.TighterWindow

/-! ## The logarithmic scale -/

/-- `L(d) = log (e · max 1 d)`. For `d ≥ 1` this is `log (e d) = 1 + log d`; the `max` only fixes
the convention at `d = 0`. -/
noncomputable def logScale (d : ℕ) : ℝ := Real.log (Real.exp 1 * max 1 (d : ℝ))

theorem logScale_eq_one_add {d : ℕ} (hd : 1 ≤ d) : logScale d = 1 + Real.log d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold logScale
  rw [max_eq_right hd', Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]

theorem logScale_eq_log {d : ℕ} (hd : 1 ≤ d) : logScale d = Real.log (Real.exp 1 * d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold logScale
  rw [max_eq_right hd']

theorem one_le_logScale (d : ℕ) : 1 ≤ logScale d := by
  unfold logScale
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have : 0 ≤ Real.log (max 1 (d : ℝ)) := Real.log_nonneg (le_max_left _ _)
  linarith

theorem logScale_pos (d : ℕ) : 0 < logScale d := lt_of_lt_of_le one_pos (one_le_logScale d)

/-! ## Upper side: algebra under `β^7 d L^2 = 1` -/

section UpperAlgebra

variable {β d L : ℝ}

/-- Under the upper identity, `γ = β/d = β^8 L^2`. -/
theorem upper_gamma_eq (hd : 0 < d) (hid : β ^ 7 * d * L ^ 2 = 1) :
    β / d = β ^ 8 * L ^ 2 := by
  field_simp
  linear_combination -β * hid

theorem upper_sqrt_gamma (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L)
    (hid : β ^ 7 * d * L ^ 2 = 1) : Real.sqrt (β / d) = β ^ 4 * L := by
  rw [upper_gamma_eq hd hid]
  rw [show β ^ 8 * L ^ 2 = (β ^ 4 * L) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

/-- First balance: `β^(-2)/(d √γ) = h` with `γ = β/d`, `h = β L`. -/
theorem upper_balance_first (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L)
    (hid : β ^ 7 * d * L ^ 2 = 1) :
    (β ^ 2)⁻¹ / (d * Real.sqrt (β / d)) = β * L := by
  rw [upper_sqrt_gamma hβ hd hL hid]
  field_simp
  linear_combination -hid

/-- Second balance: the additive barrier cost `γ d L = h`. -/
theorem upper_balance_second (hd : 0 < d) : β / d * d * L = β * L := by
  field_simp

/-- The second feature term divided by `h`: `(β^(-2) d^(-1/2) / h)^14 = 1/(d L^2)`. -/
theorem upper_feature_ratio_pow (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L)
    (hid : β ^ 7 * d * L ^ 2 = 1) :
    ((β ^ 2)⁻¹ / Real.sqrt d / (β * L)) ^ 14 = 1 / (d * L ^ 2) := by
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have h14 : Real.sqrt d ^ 14 = d ^ 7 := by
    rw [show (14 : ℕ) = 2 * 7 by rfl, pow_mul, hs]
  rw [div_pow, div_pow, inv_pow, h14]
  have hβ7 : β ^ 7 = 1 / (d * L ^ 2) := by
    field_simp
    linear_combination hid
  field_simp
  have : (β ^ 7) ^ 6 = (1 / (d * L ^ 2)) ^ 6 := by rw [hβ7]
  field_simp at this
  linear_combination (-1 : ℝ) * this

/-- Failure exponent, comparison with `t = h` and `n ≍ d^2`:
`(β^(-2)/(d^2 h^2))^7 = d^(-10) L^(-6)`. -/
theorem upper_comparison_failure_pow (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L)
    (hid : β ^ 7 * d * L ^ 2 = 1) :
    ((β ^ 2)⁻¹ / (d ^ 2 * (β * L) ^ 2)) ^ 7 = 1 / (d ^ 10 * L ^ 6) := by
  have hβ7 : β ^ 7 = 1 / (d * L ^ 2) := by
    field_simp
    linear_combination hid
  have e : ((β ^ 2)⁻¹ / (d ^ 2 * (β * L) ^ 2)) ^ 7 = 1 / ((β ^ 7) ^ 4 * d ^ 14 * L ^ 14) := by
    field_simp
  rw [e, hβ7]
  field_simp

/-- Failure exponent, anchor Markov bound with `n ≍ d^2`: `(1/(d^2 h))^7 = d^(-13) L^(-5)`. -/
theorem upper_anchor_failure_pow (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L)
    (hid : β ^ 7 * d * L ^ 2 = 1) :
    (1 / (d ^ 2 * (β * L))) ^ 7 = 1 / (d ^ 13 * L ^ 5) := by
  have hβ7 : β ^ 7 = 1 / (d * L ^ 2) := by
    field_simp
    linear_combination hid
  have e : (1 / (d ^ 2 * (β * L))) ^ 7 = 1 / (β ^ 7 * d ^ 14 * L ^ 7) := by
    field_simp
  rw [e, hβ7]
  field_simp

/-- `(d β)^7 = d^6 / L^2`; this drives `n γ → ∞`. -/
theorem upper_d_beta_pow (hd : 0 < d) (hL : 0 < L) (hid : β ^ 7 * d * L ^ 2 = 1) :
    (d * β) ^ 7 = d ^ 6 / L ^ 2 := by
  field_simp
  linear_combination hid

end UpperAlgebra

/-! ## Lower side: algebra under `β^7 d = L` -/

section LowerAlgebra

variable {β d L : ℝ}

theorem lower_gamma_eq (hd : 0 < d) (hL : 0 < L) (hid : β ^ 7 * d = L) :
    β / (d * L) = β ^ 8 / L ^ 2 := by
  field_simp
  linear_combination -β * hid

theorem lower_sqrt_gamma (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L) (hid : β ^ 7 * d = L) :
    Real.sqrt (β / (d * L)) = β ^ 4 / L := by
  rw [lower_gamma_eq hd hL hid, show β ^ 8 / L ^ 2 = (β ^ 4 / L) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

/-- First balance: `β^(-2)/(d √γ) = β` with `γ = β/(d L)`. -/
theorem lower_balance_first (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L) (hid : β ^ 7 * d = L) :
    (β ^ 2)⁻¹ / (d * Real.sqrt (β / (d * L))) = β := by
  rw [lower_sqrt_gamma hβ hd hL hid]
  field_simp
  linear_combination -hid

/-- Second balance: `γ d L = β`. -/
theorem lower_balance_second (hd : 0 < d) (hL : 0 < L) : β / (d * L) * d * L = β := by
  field_simp

/-- `(β^(-2) d^(-1/2) / β)^14 = 1/(d L^6)`. -/
theorem lower_feature_ratio_pow (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L) (hid : β ^ 7 * d = L) :
    ((β ^ 2)⁻¹ / Real.sqrt d / β) ^ 14 = 1 / (d * L ^ 6) := by
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have h14 : Real.sqrt d ^ 14 = d ^ 7 := by
    rw [show (14 : ℕ) = 2 * 7 by rfl, pow_mul, hs]
  have e : ((β ^ 2)⁻¹ / Real.sqrt d / β) ^ 14 = 1 / ((β ^ 7) ^ 6 * d ^ 7) := by
    rw [div_pow, div_pow, inv_pow, h14]
    field_simp
  rw [e, show β ^ 7 = L / d by field_simp; linear_combination hid]
  field_simp

/-- Comparison failure with `t = β`: `(β^(-2)/(d^2 β^2))^7 = d^(-10) L^(-4)`. -/
theorem lower_comparison_failure_pow (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L)
    (hid : β ^ 7 * d = L) :
    ((β ^ 2)⁻¹ / (d ^ 2 * β ^ 2)) ^ 7 = 1 / (d ^ 10 * L ^ 4) := by
  have e : ((β ^ 2)⁻¹ / (d ^ 2 * β ^ 2)) ^ 7 = 1 / ((β ^ 7) ^ 4 * d ^ 14) := by
    field_simp
  rw [e, show β ^ 7 = L / d by field_simp; linear_combination hid]
  field_simp

/-- Anchor Markov failure: `(1/(d^2 β))^7 = d^(-13) L^(-1)`. -/
theorem lower_anchor_failure_pow (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L)
    (hid : β ^ 7 * d = L) :
    (1 / (d ^ 2 * β)) ^ 7 = 1 / (d ^ 13 * L) := by
  have e : (1 / (d ^ 2 * β)) ^ 7 = 1 / (β ^ 7 * d ^ 14) := by
    field_simp
  rw [e, show β ^ 7 = L / d by field_simp; linear_combination hid]
  field_simp

/-- `(d β / L)^7 = d^6 / L^6`; this drives `n γ → ∞` on the lower side. -/
theorem lower_d_beta_pow (hd : 0 < d) (hL : 0 < L) (hid : β ^ 7 * d = L) :
    (d * β / L) ^ 7 = d ^ 6 / L ^ 6 := by
  field_simp
  linear_combination hid

end LowerAlgebra

/-! ## `rpow` parameters -/

/-- Upper `β = d^(-1/7) L^(-2/7)`. -/
noncomputable def upperBeta (d L : ℝ) : ℝ := d ^ (-(1 / 7 : ℝ)) * L ^ (-(2 / 7 : ℝ))
/-- Upper `γ = β/d = d^(-8/7) L^(-2/7)`. -/
noncomputable def upperGamma (d L : ℝ) : ℝ := upperBeta d L / d
/-- Upper `h = β L = d^(-1/7) L^(5/7)`. -/
noncomputable def upperH (d L : ℝ) : ℝ := upperBeta d L * L

/-- Lower `β = d^(-1/7) L^(1/7)`. -/
noncomputable def lowerBeta (d L : ℝ) : ℝ := d ^ (-(1 / 7 : ℝ)) * L ^ (1 / 7 : ℝ)
/-- Lower `γ = β/(d L) = d^(-8/7) L^(-6/7)`. -/
noncomputable def lowerGamma (d L : ℝ) : ℝ := lowerBeta d L / (d * L)

/-- The slack `f_K = K d^(-1/14) L^(5/14)`. -/
noncomputable def slack (K d L : ℝ) : ℝ := K * d ^ (-(1 / 14 : ℝ)) * L ^ (5 / 14 : ℝ)

/-- Positive reals with equal logarithms are equal; used for `rpow` identities. -/
theorem eq_of_log_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : Real.log x = Real.log y) :
    x = y := Real.log_injOn_pos hx hy h

section Rpow

variable {d L : ℝ}

theorem upperBeta_pos (hd : 0 < d) (hL : 0 < L) : 0 < upperBeta d L := by
  unfold upperBeta; positivity

theorem lowerBeta_pos (hd : 0 < d) (hL : 0 < L) : 0 < lowerBeta d L := by
  unfold lowerBeta; positivity

theorem log_upperBeta (hd : 0 < d) (hL : 0 < L) :
    Real.log (upperBeta d L) = -(1 / 7) * Real.log d - 2 / 7 * Real.log L := by
  unfold upperBeta
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_rpow hL]
  ring

theorem log_lowerBeta (hd : 0 < d) (hL : 0 < L) :
    Real.log (lowerBeta d L) = -(1 / 7) * Real.log d + 1 / 7 * Real.log L := by
  unfold lowerBeta
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_rpow hL]

/-- The upper `rpow` parameter satisfies the positive identity `β^7 d L^2 = 1`. -/
theorem upperBeta_identity (hd : 0 < d) (hL : 0 < L) : upperBeta d L ^ 7 * d * L ^ 2 = 1 := by
  have hb := upperBeta_pos hd hL
  apply eq_of_log_eq (by positivity) one_pos
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, log_upperBeta hd hL, Real.log_one]
  push_cast; ring

/-- The lower `rpow` parameter satisfies the positive identity `β^7 d = L`. -/
theorem lowerBeta_identity (hd : 0 < d) (hL : 0 < L) : lowerBeta d L ^ 7 * d = L := by
  have hb := lowerBeta_pos hd hL
  apply eq_of_log_eq (by positivity) hL
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, log_lowerBeta hd hL]
  push_cast; ring

/-! ### Upper balances for the `rpow` parameters -/

theorem upper_balances (hd : 0 < d) (hL : 0 < L) :
    (upperBeta d L ^ 2)⁻¹ / (d * Real.sqrt (upperGamma d L)) = upperH d L ∧
      upperGamma d L * d * L = upperH d L ∧
      upperBeta d L * L = upperH d L := by
  have hb := upperBeta_pos hd hL
  have hid := upperBeta_identity hd hL
  exact ⟨upper_balance_first hb hd hL hid, upper_balance_second hd, rfl⟩

/-- `h = d^(-1/7) L^(5/7)`. -/
theorem upperH_eq (hd : 0 < d) (hL : 0 < L) :
    upperH d L = d ^ (-(1 / 7 : ℝ)) * L ^ (5 / 7 : ℝ) := by
  apply eq_of_log_eq (by unfold upperH; have := upperBeta_pos hd hL; positivity) (by positivity)
  unfold upperH
  rw [Real.log_mul (upperBeta_pos hd hL).ne' hL.ne', log_upperBeta hd hL,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_rpow hL]
  ring

/-- `γ = d^(-8/7) L^(-2/7)`. -/
theorem upperGamma_eq (hd : 0 < d) (hL : 0 < L) :
    upperGamma d L = d ^ (-(8 / 7 : ℝ)) * L ^ (-(2 / 7 : ℝ)) := by
  have hb := upperBeta_pos hd hL
  apply eq_of_log_eq (by unfold upperGamma; positivity) (by positivity)
  unfold upperGamma
  rw [Real.log_div hb.ne' hd.ne', log_upperBeta hd hL,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_rpow hL]
  ring

/-- `β^(-2) d^(-1/2) = d^(-3/14) L^(4/7)`. -/
theorem upper_feature_term_eq (hd : 0 < d) (hL : 0 < L) :
    (upperBeta d L ^ 2)⁻¹ / Real.sqrt d = d ^ (-(3 / 14 : ℝ)) * L ^ (4 / 7 : ℝ) := by
  have hb := upperBeta_pos hd hL
  have hs := Real.sqrt_pos.mpr hd
  apply eq_of_log_eq (by positivity) (by positivity)
  rw [Real.log_div (by positivity) hs.ne', Real.log_inv, Real.log_pow, log_upperBeta hd hL,
    Real.log_sqrt hd.le, Real.log_mul (by positivity) (by positivity), Real.log_rpow hd,
    Real.log_rpow hL]
  push_cast; ring

/-- `β^(-2) d^(-1/2) / h = d^(-1/14) L^(-1/7)`. -/
theorem upper_feature_ratio_eq (hd : 0 < d) (hL : 0 < L) :
    (upperBeta d L ^ 2)⁻¹ / Real.sqrt d / upperH d L =
      d ^ (-(1 / 14 : ℝ)) * L ^ (-(1 / 7 : ℝ)) := by
  rw [upper_feature_term_eq hd hL, upperH_eq hd hL]
  apply eq_of_log_eq (by positivity) (by positivity)
  rw [Real.log_div (by positivity) (by positivity)]
  simp only [Real.log_mul (Real.rpow_pos_of_pos hd _).ne' (Real.rpow_pos_of_pos hL _).ne',
    Real.log_rpow hd, Real.log_rpow hL]
  ring

/-- Comparison failure with `t = h`, `n = d^2`: `β^(-2)/(d^2 h^2) = d^(-10/7) L^(-6/7)`. -/
theorem upper_comparison_failure_eq (hd : 0 < d) (hL : 0 < L) :
    (upperBeta d L ^ 2)⁻¹ / (d ^ 2 * upperH d L ^ 2) =
      d ^ (-(10 / 7 : ℝ)) * L ^ (-(6 / 7 : ℝ)) := by
  have hb := upperBeta_pos hd hL
  unfold upperH
  apply eq_of_log_eq (by positivity) (by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_inv, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul hb.ne' hL.ne', log_upperBeta hd hL,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_rpow hL]
  push_cast; ring

/-- Anchor Markov failure, `n = d^2`: `1/(d^2 h) = d^(-13/7) L^(-5/7)`. -/
theorem upper_anchor_failure_eq (hd : 0 < d) (hL : 0 < L) :
    1 / (d ^ 2 * upperH d L) = d ^ (-(13 / 7 : ℝ)) * L ^ (-(5 / 7 : ℝ)) := by
  have hb := upperBeta_pos hd hL
  unfold upperH
  apply eq_of_log_eq (by positivity) (by positivity)
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one,
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul hb.ne' hL.ne', log_upperBeta hd hL,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_rpow hL]
  push_cast; ring

/-- `d β = d^(6/7) L^(-2/7)` (upper). -/
theorem upper_d_beta_eq (hd : 0 < d) (hL : 0 < L) :
    d * upperBeta d L = d ^ (6 / 7 : ℝ) * L ^ (-(2 / 7 : ℝ)) := by
  have hb := upperBeta_pos hd hL
  apply eq_of_log_eq (by positivity) (by positivity)
  rw [Real.log_mul hd.ne' hb.ne', log_upperBeta hd hL,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_rpow hL]
  ring

/-- The slack squared is `K^2 h`: `f_K^2 = K^2 d^(-1/7) L^(5/7)`. -/
theorem slack_sq (K : ℝ) (hd : 0 < d) (hL : 0 < L) : slack K d L ^ 2 = K ^ 2 * upperH d L := by
  rw [upperH_eq hd hL]
  unfold slack
  have h1 : (d ^ (-(1 / 14 : ℝ))) ^ 2 = d ^ (-(1 / 7 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num
  have h2 : (L ^ (5 / 14 : ℝ)) ^ 2 = L ^ (5 / 7 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num
  rw [mul_pow, mul_pow, h1, h2]
  ring

/-- Upper slack: if `98 C ≤ K^2` and `f ≥ f_K`, then the Gaussian gap `f^2/98` dominates the
total error `C h`. -/
theorem upper_slack_dominates {K C f : ℝ} (hd : 0 < d) (hL : 0 < L) (hK : 0 ≤ K)
    (hKC : 98 * C ≤ K ^ 2) (hf : slack K d L ≤ f) : C * upperH d L ≤ f ^ 2 / 98 := by
  have hh : 0 < upperH d L := by rw [upperH_eq hd hL]; positivity
  have hs0 : 0 ≤ slack K d L := by unfold slack; positivity
  have hsq : slack K d L ^ 2 ≤ f ^ 2 := pow_le_pow_left₀ hs0 hf 2
  rw [slack_sq K hd hL] at hsq
  have := mul_le_mul_of_nonneg_right hKC hh.le
  nlinarith

/-- Strict version: `98 C < K^2` gives `C h < f^2/98`. -/
theorem upper_slack_dominates_strict {K C f : ℝ} (hd : 0 < d) (hL : 0 < L) (hK : 0 ≤ K)
    (hKC : 98 * C < K ^ 2) (hf : slack K d L ≤ f) : C * upperH d L < f ^ 2 / 98 := by
  have hh : 0 < upperH d L := by rw [upperH_eq hd hL]; positivity
  have hs0 : 0 ≤ slack K d L := by unfold slack; positivity
  have hsq : slack K d L ^ 2 ≤ f ^ 2 := pow_le_pow_left₀ hs0 hf 2
  rw [slack_sq K hd hL] at hsq
  have := mul_lt_mul_of_pos_right hKC hh
  nlinarith

/-! ### Lower balances for the `rpow` parameters -/

theorem lower_balances (hd : 0 < d) (hL : 0 < L) :
    (lowerBeta d L ^ 2)⁻¹ / (d * Real.sqrt (lowerGamma d L)) = lowerBeta d L ∧
      lowerGamma d L * d * L = lowerBeta d L := by
  have hb := lowerBeta_pos hd hL
  have hid := lowerBeta_identity hd hL
  exact ⟨lower_balance_first hb hd hL hid, lower_balance_second hd hL⟩

/-- Lower `γ = d^(-8/7) L^(-6/7)`. -/
theorem lowerGamma_eq (hd : 0 < d) (hL : 0 < L) :
    lowerGamma d L = d ^ (-(8 / 7 : ℝ)) * L ^ (-(6 / 7 : ℝ)) := by
  have hb := lowerBeta_pos hd hL
  apply eq_of_log_eq (by unfold lowerGamma; positivity) (by positivity)
  unfold lowerGamma
  rw [Real.log_div hb.ne' (by positivity), log_lowerBeta hd hL, Real.log_mul hd.ne' hL.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_rpow hL]
  ring

/-- Lower `β^(-2) d^(-1/2) = d^(-3/14) L^(-2/7)`. -/
theorem lower_feature_term_eq (hd : 0 < d) (hL : 0 < L) :
    (lowerBeta d L ^ 2)⁻¹ / Real.sqrt d = d ^ (-(3 / 14 : ℝ)) * L ^ (-(2 / 7 : ℝ)) := by
  have hb := lowerBeta_pos hd hL
  have hs := Real.sqrt_pos.mpr hd
  apply eq_of_log_eq (by positivity) (by positivity)
  rw [Real.log_div (by positivity) hs.ne', Real.log_inv, Real.log_pow, log_lowerBeta hd hL,
    Real.log_sqrt hd.le, Real.log_mul (by positivity) (by positivity), Real.log_rpow hd,
    Real.log_rpow hL]
  push_cast; ring

/-- Lower `β^(-2) d^(-1/2) / β = d^(-1/14) L^(-3/7)`. -/
theorem lower_feature_ratio_eq (hd : 0 < d) (hL : 0 < L) :
    (lowerBeta d L ^ 2)⁻¹ / Real.sqrt d / lowerBeta d L =
      d ^ (-(1 / 14 : ℝ)) * L ^ (-(3 / 7 : ℝ)) := by
  have hb := lowerBeta_pos hd hL
  rw [lower_feature_term_eq hd hL]
  apply eq_of_log_eq (by positivity) (by positivity)
  rw [Real.log_div (by positivity) hb.ne', log_lowerBeta hd hL]
  simp only [Real.log_mul (Real.rpow_pos_of_pos hd _).ne' (Real.rpow_pos_of_pos hL _).ne',
    Real.log_rpow hd, Real.log_rpow hL]
  ring

/-- Lower comparison failure with `t = β`, `n = d^2`: `d^(-10/7) L^(-4/7)`. -/
theorem lower_comparison_failure_eq (hd : 0 < d) (hL : 0 < L) :
    (lowerBeta d L ^ 2)⁻¹ / (d ^ 2 * lowerBeta d L ^ 2) =
      d ^ (-(10 / 7 : ℝ)) * L ^ (-(4 / 7 : ℝ)) := by
  have hb := lowerBeta_pos hd hL
  apply eq_of_log_eq (by positivity) (by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_inv, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    log_lowerBeta hd hL, Real.log_mul (by positivity) (by positivity), Real.log_rpow hd,
    Real.log_rpow hL]
  push_cast; ring

/-- Lower anchor Markov failure, `n = d^2`: `1/(d^2 β) = d^(-13/7) L^(-1/7)`. -/
theorem lower_anchor_failure_eq (hd : 0 < d) (hL : 0 < L) :
    1 / (d ^ 2 * lowerBeta d L) = d ^ (-(13 / 7 : ℝ)) * L ^ (-(1 / 7 : ℝ)) := by
  have hb := lowerBeta_pos hd hL
  apply eq_of_log_eq (by positivity) (by positivity)
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one,
    Real.log_mul (by positivity) hb.ne', Real.log_pow, log_lowerBeta hd hL,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_rpow hL]
  push_cast; ring

/-- `d β / L = d^(6/7) L^(-6/7)` (lower). -/
theorem lower_d_beta_eq (hd : 0 < d) (hL : 0 < L) :
    d * lowerBeta d L / L = d ^ (6 / 7 : ℝ) * L ^ (-(6 / 7 : ℝ)) := by
  have hb := lowerBeta_pos hd hL
  apply eq_of_log_eq (by positivity) (by positivity)
  rw [Real.log_div (by positivity) hL.ne', Real.log_mul hd.ne' hb.ne', log_lowerBeta hd hL,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_rpow hL]
  ring

/-- `√β_lower = d^(-1/14) L^(1/14)`. -/
theorem sqrt_lowerBeta_eq (hd : 0 < d) (hL : 0 < L) :
    Real.sqrt (lowerBeta d L) = d ^ (-(1 / 14 : ℝ)) * L ^ (1 / 14 : ℝ) := by
  have hb := lowerBeta_pos hd hL
  apply eq_of_log_eq (Real.sqrt_pos.mpr hb) (by positivity)
  rw [Real.log_sqrt hb.le, log_lowerBeta hd hL,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_rpow hL]
  ring

/-- Lower slack: `f_K = K d^(-1/14) L^(5/14) ≥ K d^(-1/14) L^(1/14) = K √β_lower` for `L ≥ 1`;
the lower-side positivity requirement is implied by the upper-side choice. -/
theorem slack_ge_lower_requirement {K : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (hL : 1 ≤ L) :
    K * d ^ (-(1 / 14 : ℝ)) * L ^ (1 / 14 : ℝ) ≤ slack K d L := by
  unfold slack
  have : L ^ (1 / 14 : ℝ) ≤ L ^ (5 / 14 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h0 : 0 ≤ K * d ^ (-(1 / 14 : ℝ)) := by positivity
  exact mul_le_mul_of_nonneg_left this h0

theorem slack_eq_mul_sqrt_lowerBeta_mul (K : ℝ) (hd : 0 < d) (hL : 0 < L) :
    slack K d L = K * Real.sqrt (lowerBeta d L) * L ^ (2 / 7 : ℝ) := by
  rw [sqrt_lowerBeta_eq hd hL]
  unfold slack
  have : L ^ (5 / 14 : ℝ) = L ^ (1 / 14 : ℝ) * L ^ (2 / 7 : ℝ) := by
    rw [← Real.rpow_add hL]; norm_num
  rw [this]; ring

end Rpow

end EllipsoidFitting.TighterWindow
