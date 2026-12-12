import tighter.parameters

/-!
# Rate asymptotics of the tighter window (worker A05)

Log-versus-power domination for `L(d) = log (e d)`, the limits of the parameters of
`tighter.parameters` along `d → ∞`, and the slack `f_K(d) = K d^(-1/14) L(d)^(5/14)`:

* `f_K → 0`, `f_K < 1/2` eventually, `d f_K → ∞`;
* for every fixed `0 < c < 1/14`, `f_K / d^(-c) → 0`, hence `f_K ≤ d^(-c)` eventually
  (by domination; the case `c = 1/15` is a special case);
* the smaller feature terms are `o(h)`, `β → 0`, `n γ → ∞` whenever `n ≥ d^2/5`, and every
  failure-probability term of the joint parameter derivation tends to `0`.

All statements are about real sequences; no probabilistic hypothesis occurs.
-/

open Filter Topology Real

namespace EllipsoidFitting.TighterWindow

/-! ## Log-versus-power domination -/

/-- `(log (e x))^b / x^a → 0` for every `a > 0` and every real `b`. -/
theorem tendsto_log_exp_mul_rpow_div_rpow {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ => Real.log (Real.exp 1 * x) ^ b / x ^ a) atTop (𝓝 0) := by
  have hg : Tendsto (fun y : ℝ => Real.log y ^ b / y ^ a) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop b ha).tendsto_div_nhds_zero
  have he : Tendsto (fun x : ℝ => Real.exp 1 * x) atTop atTop :=
    tendsto_id.const_mul_atTop (Real.exp_pos 1)
  have hc := (hg.comp he).const_mul (Real.exp 1 ^ a)
  rw [mul_zero] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp]
  rw [Real.mul_rpow (Real.exp_pos 1).le hx.le]
  have : 0 < Real.exp 1 ^ a := by positivity
  field_simp

/-- Log-versus-power domination along the integers: `L(d)^b / d^a → 0` for `a > 0`. -/
theorem tendsto_logScale_rpow_div_rpow {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun d : ℕ => logScale d ^ b / (d : ℝ) ^ a) atTop (𝓝 0) := by
  refine ((tendsto_log_exp_mul_rpow_div_rpow ha b).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  simp only [Function.comp, logScale_eq_log hd]

/-- The monomial `d^a L(d)^b`. -/
noncomputable def mono (a b : ℝ) (d : ℕ) : ℝ := (d : ℝ) ^ a * logScale d ^ b

theorem mono_pos (a b : ℝ) {d : ℕ} (hd : 1 ≤ d) : 0 < mono a b d := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold mono
  have := logScale_pos d
  positivity

theorem mono_nonneg (a b : ℝ) (d : ℕ) : 0 ≤ mono a b d := by
  unfold mono
  have := logScale_pos d
  positivity

/-- `d^a L^b → 0` for `a < 0` and any real `b`. -/
theorem tendsto_mono_zero {a : ℝ} (ha : a < 0) (b : ℝ) :
    Tendsto (mono a b) atTop (𝓝 0) := by
  refine (tendsto_logScale_rpow_div_rpow (neg_pos.mpr ha) b).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold mono
  rw [Real.rpow_neg this.le, div_inv_eq_mul]
  ring

/-- `d^a L^b → ∞` for `a > 0` and any real `b`. -/
theorem tendsto_mono_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (mono a b) atTop atTop := by
  have h0 : Tendsto (mono (-a) (-b)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_mono_zero (neg_neg_of_pos ha) (-b),
      (eventually_ge_atTop 1).mono fun d hd => mono_pos _ _ hd⟩
  refine h0.inv_tendsto_nhdsGT_zero.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have hL := logScale_pos d
  unfold mono
  simp only [Pi.inv_apply]
  rw [Real.rpow_neg this.le, Real.rpow_neg hL.le, mul_inv, inv_inv, inv_inv]

/-- Eventually `L(d)^b ≤ d^a` for every `a > 0` and real `b`. -/
theorem eventually_logScale_rpow_le {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ d : ℕ in atTop, logScale d ^ b ≤ (d : ℝ) ^ a := by
  filter_upwards [(tendsto_logScale_rpow_div_rpow ha b).eventually_le_const one_pos,
    eventually_ge_atTop 1] with d h hd
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) ^ a := by positivity
  rwa [div_le_one hp] at h

/-! ## The slack `f_K` -/

/-- `f_K(d) = K d^(-1/14) L(d)^(5/14)`. -/
noncomputable def fK (K : ℝ) (d : ℕ) : ℝ := slack K d (logScale d)

theorem fK_eq_mono (K : ℝ) (d : ℕ) : fK K d = K * mono (-(1 / 14)) (5 / 14) d := by
  unfold fK slack mono; ring

theorem fK_pos {K : ℝ} (hK : 0 < K) {d : ℕ} (hd : 1 ≤ d) : 0 < fK K d := by
  rw [fK_eq_mono]; exact mul_pos hK (mono_pos _ _ hd)

theorem fK_nonneg {K : ℝ} (hK : 0 ≤ K) (d : ℕ) : 0 ≤ fK K d := by
  rw [fK_eq_mono]; exact mul_nonneg hK (mono_nonneg _ _ d)

/-- `f_K → 0`. -/
theorem tendsto_fK (K : ℝ) : Tendsto (fK K) atTop (𝓝 0) := by
  have := (tendsto_mono_zero (a := -(1 / 14)) (by norm_num) (5 / 14)).const_mul K
  rw [mul_zero] at this
  exact this.congr fun d => (fK_eq_mono K d).symm

/-- `f_K < 1/2` eventually. -/
theorem eventually_fK_lt_half (K : ℝ) : ∀ᶠ d : ℕ in atTop, fK K d < 1 / 2 :=
  (tendsto_fK K).eventually_lt_const (by norm_num)

/-- `f_K ≤ ε` eventually, for every `ε > 0`. -/
theorem eventually_fK_le (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ d : ℕ in atTop, fK K d ≤ ε :=
  (tendsto_fK K).eventually_le_const hε

/-- `d f_K(d) → ∞` for `K > 0`. -/
theorem tendsto_natCast_mul_fK {K : ℝ} (hK : 0 < K) :
    Tendsto (fun d : ℕ => (d : ℝ) * fK K d) atTop atTop := by
  refine ((tendsto_mono_atTop (a := 13 / 14) (by norm_num) (5 / 14)).const_mul_atTop hK).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have : (0 : ℝ) < d := by exact_mod_cast hd
  rw [fK_eq_mono]
  unfold mono
  have e : (d : ℝ) ^ (13 / 14 : ℝ) = d * (d : ℝ) ^ (-(1 / 14) : ℝ) := by
    rw [show (13 / 14 : ℝ) = 1 + -(1 / 14) by norm_num, Real.rpow_add this, Real.rpow_one]
  rw [e]; ring

/-- For every fixed `0 < c < 1/14`, `f_K(d)/d^(-c) = K d^(c - 1/14) L^(5/14) → 0`. -/
theorem tendsto_fK_div_rpow (K : ℝ) {c : ℝ} (hc : c < 1 / 14) :
    Tendsto (fun d : ℕ => fK K d / (d : ℝ) ^ (-c)) atTop (𝓝 0) := by
  have := (tendsto_mono_zero (a := c - 1 / 14) (by linarith) (5 / 14)).const_mul K
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [fK_eq_mono]
  unfold mono
  have e : (d : ℝ) ^ (c - 1 / 14) = (d : ℝ) ^ (-(1 / 14) : ℝ) / (d : ℝ) ^ (-c) := by
    rw [← Real.rpow_sub hd0]; ring_nf
  rw [e]; ring

/-- For every fixed `c < 1/14` (in particular every `0 < c < 1/14`), eventually
`f_K(d) ≤ d^(-c)`. Obtained by log-versus-power domination. -/
theorem eventually_fK_le_rpow (K : ℝ) {c : ℝ} (hc : c < 1 / 14) :
    ∀ᶠ d : ℕ in atTop, fK K d ≤ (d : ℝ) ^ (-c) := by
  filter_upwards [(tendsto_fK_div_rpow K hc).eventually_le_const one_pos,
    eventually_ge_atTop 1] with d h hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) ^ (-c) := by positivity
  rwa [div_le_one hp] at h

/-- The endpoint `c = 1/15` (exponent difference `1/14 - 1/15 = 1/210`). -/
theorem eventually_fK_le_rpow_one_fifteenth (K : ℝ) :
    ∀ᶠ d : ℕ in atTop, fK K d ≤ (d : ℝ) ^ (-(1 / 15 : ℝ)) :=
  eventually_fK_le_rpow K (by norm_num)

/-- Gaussian escape: `exp (-c f_K^2 d^2) → 0` for `c > 0`, `K ≠ 0`. -/
theorem tendsto_exp_neg_fK_sq {K c : ℝ} (hK : K ≠ 0) (hc : 0 < c) :
    Tendsto (fun d : ℕ => Real.exp (-(c * fK K d ^ 2 * (d : ℝ) ^ 2))) atTop (𝓝 0) := by
  have hK2 : 0 < c * K ^ 2 := mul_pos hc (by positivity)
  have hm : Tendsto (fun d : ℕ => c * K ^ 2 * mono (13 / 7) (5 / 7) d) atTop atTop :=
    (tendsto_mono_atTop (by norm_num) _).const_mul_atTop hK2
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hm).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [Function.comp]
  congr 1
  unfold fK
  rw [slack_sq K hd0 (logScale_pos d), upperH_eq hd0 (logScale_pos d)]
  unfold mono
  have e : (d : ℝ) ^ (13 / 7 : ℝ) = (d : ℝ) ^ (-(1 / 7) : ℝ) * (d : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hd0]; norm_num
  rw [e]; ring

/-! ## Upper-side parameter asymptotics -/

/-- Upper `β(d) = d^(-1/7) L(d)^(-2/7)` along the integers. -/
noncomputable def betaU (d : ℕ) : ℝ := upperBeta d (logScale d)
/-- Upper `γ(d) = β/d`. -/
noncomputable def gammaU (d : ℕ) : ℝ := upperGamma d (logScale d)
/-- Upper `h(d) = β L`. -/
noncomputable def hU (d : ℕ) : ℝ := upperH d (logScale d)

theorem betaU_identity {d : ℕ} (hd : 1 ≤ d) : betaU d ^ 7 * d * logScale d ^ 2 = 1 :=
  upperBeta_identity (by exact_mod_cast hd) (logScale_pos d)

theorem tendsto_betaU : Tendsto betaU atTop (𝓝 0) :=
  (tendsto_mono_zero (a := -(1 / 7)) (by norm_num) (-(2 / 7))).congr fun d => by
    unfold mono betaU upperBeta; rfl

theorem tendsto_hU : Tendsto hU atTop (𝓝 0) := by
  refine (tendsto_mono_zero (a := -(1 / 7)) (by norm_num) (5 / 7)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  unfold hU mono
  rw [upperH_eq (by exact_mod_cast hd) (logScale_pos d)]

theorem hU_pos {d : ℕ} (hd : 1 ≤ d) : 0 < hU d := by
  unfold hU upperH
  exact mul_pos (upperBeta_pos (by exact_mod_cast hd) (logScale_pos d)) (logScale_pos d)

/-- The smaller feature term is `o(h)`: `β^(-2) d^(-1/2) / h → 0`. -/
theorem tendsto_upper_feature_ratio :
    Tendsto (fun d : ℕ => (betaU d ^ 2)⁻¹ / Real.sqrt d / hU d) atTop (𝓝 0) := by
  refine (tendsto_mono_zero (a := -(1 / 14)) (by norm_num) (-(1 / 7))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  unfold hU betaU mono
  rw [upper_feature_ratio_eq (by exact_mod_cast hd) (logScale_pos d)]

/-- `n γ → ∞` whenever `n(d) ≥ d^2/5` eventually (upper side). -/
theorem tendsto_mul_gammaU (n : ℕ → ℕ) (hn : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 5 ≤ n d) :
    Tendsto (fun d => (n d : ℝ) * gammaU d) atTop atTop := by
  have hm := (tendsto_mono_atTop (a := 6 / 7) (by norm_num) (-(2 / 7))).atTop_div_const
    (show (0 : ℝ) < 5 by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hm
  filter_upwards [hn, eventually_ge_atTop 1] with d hnd hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL := logScale_pos d
  have hb := upperBeta_pos hd0 hL
  have hg : 0 ≤ gammaU d := by unfold gammaU upperGamma; positivity
  unfold mono
  rw [← upper_d_beta_eq hd0 hL]
  have : (d : ℝ) ^ 2 / 5 * gammaU d = d * upperBeta d (logScale d) / 5 := by
    unfold gammaU upperGamma; field_simp
  rw [← this]
  exact mul_le_mul_of_nonneg_right hnd hg

/-- Upper comparison failure with `t = h`: `β^(-2)/(n h^2) → 0` whenever `n ≥ d^2/5`. -/
theorem tendsto_upper_comparison_failure (n : ℕ → ℕ)
    (hn : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 5 ≤ n d) :
    Tendsto (fun d => (betaU d ^ 2)⁻¹ / (n d * hU d ^ 2)) atTop (𝓝 0) := by
  have hm := (tendsto_mono_zero (a := -(10 / 7)) (by norm_num) (-(6 / 7))).const_mul 5
  rw [mul_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have := upperBeta_pos hd0 (logScale_pos d)
    unfold betaU; positivity
  · filter_upwards [hn, eventually_ge_atTop 1] with d hnd hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hL := logScale_pos d
    have hb := upperBeta_pos hd0 hL
    have hh := hU_pos hd
    unfold mono
    rw [← upper_comparison_failure_eq hd0 hL]
    change (upperBeta d (logScale d) ^ 2)⁻¹ / (n d * hU d ^ 2) ≤
      5 * ((upperBeta d (logScale d) ^ 2)⁻¹ / (d ^ 2 * hU d ^ 2))
    have hn0 : (0 : ℝ) < n d := lt_of_lt_of_le (by positivity) hnd
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n d * hU d ^ 2)]
    have hx : 0 ≤ (upperBeta d (logScale d) ^ 2)⁻¹ := by positivity
    rw [show 5 * ((upperBeta d (logScale d) ^ 2)⁻¹ / (d ^ 2 * hU d ^ 2)) * (n d * hU d ^ 2) =
      (upperBeta d (logScale d) ^ 2)⁻¹ * (n d / (d ^ 2 / 5)) by field_simp]
    have : 1 ≤ (n d : ℝ) / (d ^ 2 / 5) := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith

/-- Upper anchor Markov failure: `1/(n h) → 0` whenever `n ≥ d^2/5`. -/
theorem tendsto_upper_anchor_failure (n : ℕ → ℕ)
    (hn : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 5 ≤ n d) :
    Tendsto (fun d => 1 / (n d * hU d)) atTop (𝓝 0) := by
  have hm := (tendsto_mono_zero (a := -(13 / 7)) (by norm_num) (-(5 / 7))).const_mul 5
  rw [mul_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have := hU_pos hd
    positivity
  · filter_upwards [hn, eventually_ge_atTop 1] with d hnd hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hL := logScale_pos d
    have hh := hU_pos hd
    unfold mono
    rw [← upper_anchor_failure_eq hd0 hL]
    change 1 / (n d * hU d) ≤ 5 * (1 / (d ^ 2 * hU d))
    have hn0 : (0 : ℝ) < n d := lt_of_lt_of_le (by positivity) hnd
    rw [div_le_iff₀ (by positivity), show 5 * (1 / ((d : ℝ) ^ 2 * hU d)) * (n d * hU d) =
      n d / (d ^ 2 / 5) by field_simp]
    rw [le_div_iff₀ (by positivity)]; linarith

/-! ## Lower-side parameter asymptotics -/

/-- Lower `β(d) = d^(-1/7) L(d)^(1/7)`. -/
noncomputable def betaL (d : ℕ) : ℝ := lowerBeta d (logScale d)
/-- Lower `γ(d) = β/(d L)`. -/
noncomputable def gammaL (d : ℕ) : ℝ := lowerGamma d (logScale d)

theorem betaL_identity {d : ℕ} (hd : 1 ≤ d) : betaL d ^ 7 * d = logScale d :=
  lowerBeta_identity (by exact_mod_cast hd) (logScale_pos d)

theorem betaL_pos {d : ℕ} (hd : 1 ≤ d) : 0 < betaL d :=
  lowerBeta_pos (by exact_mod_cast hd) (logScale_pos d)

theorem tendsto_betaL : Tendsto betaL atTop (𝓝 0) :=
  (tendsto_mono_zero (a := -(1 / 7)) (by norm_num) (1 / 7)).congr fun d => by
    unfold mono betaL lowerBeta; rfl

/-- Lower smaller feature term is `o(β)`. -/
theorem tendsto_lower_feature_ratio :
    Tendsto (fun d : ℕ => (betaL d ^ 2)⁻¹ / Real.sqrt d / betaL d) atTop (𝓝 0) := by
  refine (tendsto_mono_zero (a := -(1 / 14)) (by norm_num) (-(3 / 7))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  unfold betaL mono
  rw [lower_feature_ratio_eq (by exact_mod_cast hd) (logScale_pos d)]

/-- Exactification correction: `d^(-1/2) L^(9/2) = o(√β)`. -/
theorem tendsto_lower_correction_ratio :
    Tendsto (fun d : ℕ => (d : ℝ) ^ (-(1 / 2) : ℝ) * logScale d ^ (9 / 2 : ℝ) /
      Real.sqrt (betaL d)) atTop (𝓝 0) := by
  refine (tendsto_mono_zero (a := -(3 / 7)) (by norm_num) (31 / 7)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL := logScale_pos d
  unfold betaL mono
  rw [sqrt_lowerBeta_eq hd0 hL]
  apply eq_of_log_eq (by positivity) (by positivity)
  rw [Real.log_div (by positivity) (by positivity)]
  simp only [Real.log_mul (Real.rpow_pos_of_pos hd0 _).ne' (Real.rpow_pos_of_pos hL _).ne',
    Real.log_rpow hd0, Real.log_rpow hL]
  ring

/-- `n γ → ∞` whenever `n(d) ≥ d^2/5` eventually (lower side). -/
theorem tendsto_mul_gammaL (n : ℕ → ℕ) (hn : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 5 ≤ n d) :
    Tendsto (fun d => (n d : ℝ) * gammaL d) atTop atTop := by
  have hm := (tendsto_mono_atTop (a := 6 / 7) (by norm_num) (-(6 / 7))).atTop_div_const
    (show (0 : ℝ) < 5 by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hm
  filter_upwards [hn, eventually_ge_atTop 1] with d hnd hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL := logScale_pos d
  have hb := lowerBeta_pos hd0 hL
  have hg : 0 ≤ gammaL d := by unfold gammaL lowerGamma; positivity
  unfold mono
  rw [← lower_d_beta_eq hd0 hL]
  have : (d : ℝ) ^ 2 / 5 * gammaL d = d * lowerBeta d (logScale d) / logScale d / 5 := by
    unfold gammaL lowerGamma; field_simp
  rw [← this]
  exact mul_le_mul_of_nonneg_right hnd hg

/-- Lower comparison failure with `t = β`: `β^(-2)/(n β^2) → 0` whenever `n ≥ d^2/5`. -/
theorem tendsto_lower_comparison_failure (n : ℕ → ℕ)
    (hn : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 5 ≤ n d) :
    Tendsto (fun d => (betaL d ^ 2)⁻¹ / (n d * betaL d ^ 2)) atTop (𝓝 0) := by
  have hm := (tendsto_mono_zero (a := -(10 / 7)) (by norm_num) (-(4 / 7))).const_mul 5
  rw [mul_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have := betaL_pos hd
    positivity
  · filter_upwards [hn, eventually_ge_atTop 1] with d hnd hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hL := logScale_pos d
    have hb := betaL_pos hd
    unfold mono
    rw [← lower_comparison_failure_eq hd0 hL]
    change (betaL d ^ 2)⁻¹ / (n d * betaL d ^ 2) ≤ 5 * ((betaL d ^ 2)⁻¹ / (d ^ 2 * betaL d ^ 2))
    have hn0 : (0 : ℝ) < n d := lt_of_lt_of_le (by positivity) hnd
    rw [div_le_iff₀ (by positivity), show 5 * ((betaL d ^ 2)⁻¹ / ((d : ℝ) ^ 2 * betaL d ^ 2)) *
      (n d * betaL d ^ 2) = (betaL d ^ 2)⁻¹ * (n d / (d ^ 2 / 5)) by field_simp]
    have hx : 0 ≤ (betaL d ^ 2)⁻¹ := by positivity
    have : 1 ≤ (n d : ℝ) / (d ^ 2 / 5) := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith

/-- Lower anchor Markov failure: `1/(n β) → 0` whenever `n ≥ d^2/5`. -/
theorem tendsto_lower_anchor_failure (n : ℕ → ℕ)
    (hn : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 5 ≤ n d) :
    Tendsto (fun d => 1 / (n d * betaL d)) atTop (𝓝 0) := by
  have hm := (tendsto_mono_zero (a := -(13 / 7)) (by norm_num) (-(1 / 7))).const_mul 5
  rw [mul_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have := betaL_pos hd
    positivity
  · filter_upwards [hn, eventually_ge_atTop 1] with d hnd hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hL := logScale_pos d
    have hb := betaL_pos hd
    unfold mono
    rw [← lower_anchor_failure_eq hd0 hL]
    change 1 / (n d * betaL d) ≤ 5 * (1 / (d ^ 2 * betaL d))
    have hn0 : (0 : ℝ) < n d := lt_of_lt_of_le (by positivity) hnd
    rw [div_le_iff₀ (by positivity), show 5 * (1 / ((d : ℝ) ^ 2 * betaL d)) * (n d * betaL d) =
      n d / (d ^ 2 / 5) by field_simp]
    rw [le_div_iff₀ (by positivity)]; linarith

/-! ## The remaining fixed-rate failure terms -/

theorem tendsto_natCast_rpow_neg {a : ℝ} (ha : 0 < a) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ (-a)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop

theorem tendsto_exp_neg_mul_natCast_pow {c : ℝ} (hc : 0 < c) (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun d : ℕ => Real.exp (-(c * (d : ℝ) ^ k))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (((tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)

end EllipsoidFitting.TighterWindow
