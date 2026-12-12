import tighter.upper_conditional
import tighter.lower_conditional
import tighter.window_bridge

/-!
# Two-sided window `K d^(-1/8)` from named hypotheses (worker A08, conditional module)

Prose: `round_parallel_lean/stretch/stretch_two_sided.md` and
`round_parallel_lean/stretch/ks_theorem_2_9_moment_form.md`.

Parameters: `β = d^(-1/4)`, `γ = d^(-4/3) L^(-2/3)`, `f = K d^(-1/8)`, `L = logScale d`.
All scalar and parameter steps are proved here (Section "Parameters", `sat_rate`, ...).

The laws are fixed, with no free measure arguments:
* the actual sample `gaussianSample` (repository law) and its features `featArr`;
* the Gaussian reference law `frobGaussSample` (A02);
* the hybrid laws `hybridLaw d n p`, a product of `featLaw` and `frobGaussPoint` rows;
* the standard sample `stdGaussianSample`, bridged by `gaussianSample_eq_map_smul`.

Named analytic hypotheses (explicit `Prop` arguments, NOT proved here):
* `KSMomentForm C n0`: Theorem 2.9' (moment form of KS Theorem 2.9) on `(R_d°, B₊)` and on all
  spectral boxes, with the moment input `LOOScaleMoments` (H_M).
* `MainLemmaHyp Mbar d1`: the Main Lemma (H_M with `M₁ = M₂ = M̄` for `β ≥ 1/d`, `n ≥ d²/8`).
* `HybridSmallBallHyp A c Cf q0 dR`: Lemma B (absolute threshold, every hybrid pattern).
* `HGapNear`: GAP_G at the endpoint `m₊` (implied by A02's `Upper.HGap`, `hGapNear_of_hGap`).
* `GaussMeanBoxHyp CG`: Step S1 (FIT_G witness plus KS Lemma 2.11, in expectation).
* `LOOHansonWrightUniform`: LOO_RESIDUAL (L3) on the box, with `M` independent of `K`.
* `ExactifierUniform CT`: KS Theorem 1.9 with one constant for all `m ≤ 3d²/10`.

Main results: `upper_tendsto_zero_stretch`, `lower_tendsto_one_stretch`,
`stretch_window_of_large_K`, `stretch_window_conditional`, `stretch_windowSpec_conditional`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.Stretch

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Upper

/-! ## Parameters -/

/-- `β = d^(-1/4)`. -/
noncomputable def betaS (d : ℕ) : ℝ := (d : ℝ) ^ (-(1 / 4 : ℝ))

/-- `γ = d^(-4/3) L^(-2/3)`. -/
noncomputable def gammaS (d : ℕ) : ℝ := (d : ℝ) ^ (-(4 / 3 : ℝ)) * logScale d ^ (-(2 / 3 : ℝ))

/-- The relative slack `f = K d^(-1/8)`. -/
noncomputable def fS (K : ℝ) (d : ℕ) : ℝ := K * (d : ℝ) ^ (-(1 / 8 : ℝ))

section Scalars

variable {d : ℕ}

theorem natCast_pos_of_one_le (hd : 1 ≤ d) : (0 : ℝ) < d := by exact_mod_cast hd

theorem betaS_pos (hd : 1 ≤ d) : 0 < betaS d := by
  have := natCast_pos_of_one_le hd; unfold betaS; positivity

theorem betaS_le_one (hd : 1 ≤ d) : betaS d ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num)

theorem gammaS_pos (hd : 1 ≤ d) : 0 < gammaS d := by
  have := natCast_pos_of_one_le hd; have := logScale_pos d; unfold gammaS; positivity

theorem fS_pos {K : ℝ} (hK : 0 < K) (hd : 1 ≤ d) : 0 < fS K d := by
  have := natCast_pos_of_one_le hd; unfold fS; positivity

theorem rpow_sq_eq (x : ℝ) (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num; ring_nf

theorem betaS_sq (hd : 1 ≤ d) : betaS d ^ 2 = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold betaS; rw [rpow_sq_eq _ (natCast_pos_of_one_le hd).le]; norm_num

/-- `β² √d = 1`. -/
theorem betaS_sq_mul_sqrt (hd : 1 ≤ d) : betaS d ^ 2 * Real.sqrt d = 1 := by
  have h0 := natCast_pos_of_one_le hd
  rw [betaS_sq hd, Real.sqrt_eq_rpow, ← Real.rpow_add h0]; norm_num

/-- `f² = K² β`. -/
theorem fS_sq (K : ℝ) (hd : 1 ≤ d) : fS K d ^ 2 = K ^ 2 * betaS d := by
  unfold fS betaS
  rw [mul_pow, rpow_sq_eq _ (natCast_pos_of_one_le hd).le]; norm_num

/-- `√β = d^(-1/8)`. -/
theorem sqrt_betaS (hd : 1 ≤ d) : Real.sqrt (betaS d) = (d : ℝ) ^ (-(1 / 8 : ℝ)) := by
  unfold betaS
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (natCast_pos_of_one_le hd).le]; norm_num

/-- `1/d ≤ β`. -/
theorem inv_le_betaS (hd : 1 ≤ d) : 1 / (d : ℝ) ≤ betaS d := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have := Real.rpow_le_rpow_of_exponent_le h1 (show (-1 : ℝ) ≤ -(1 / 4) by norm_num)
  rw [Real.rpow_neg_one] at this
  unfold betaS; simpa [one_div] using this

/-- `d² γ β² = d^(1/6) L^(-2/3)`. -/
theorem sq_gammaS_betaS_sq (hd : 1 ≤ d) :
    (d : ℝ) ^ 2 * gammaS d * betaS d ^ 2 = mono (1 / 6) (-(2 / 3)) d := by
  have h0 := natCast_pos_of_one_le hd
  have e : (d : ℝ) ^ (2 : ℝ) * (d : ℝ) ^ (-(4 / 3) : ℝ) * (d : ℝ) ^ (-(1 / 2) : ℝ) =
      (d : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add h0, ← Real.rpow_add h0]; norm_num
  rw [Real.rpow_two] at e
  unfold mono gammaS
  rw [betaS_sq hd, ← e]; ring

/-- `d² γ = d^(2/3) L^(-2/3)`. -/
theorem sq_gammaS (hd : 1 ≤ d) : (d : ℝ) ^ 2 * gammaS d = mono (2 / 3) (-(2 / 3)) d := by
  have h0 := natCast_pos_of_one_le hd
  have e : (d : ℝ) ^ (2 : ℝ) * (d : ℝ) ^ (-(4 / 3) : ℝ) = (d : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  rw [Real.rpow_two] at e
  unfold mono gammaS
  rw [← e]; ring

/-- `γ d L = d^(-1/12) L^(1/3) β`. -/
theorem gammaS_mul (hd : 1 ≤ d) :
    gammaS d * d * logScale d = mono (-(1 / 12)) (1 / 3) d * betaS d := by
  have h0 := natCast_pos_of_one_le hd
  have hL := logScale_pos d
  have ed : (d : ℝ) ^ (-(4 / 3) : ℝ) * (d : ℝ) ^ (1 : ℝ) =
      (d : ℝ) ^ (-(1 / 12) : ℝ) * (d : ℝ) ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_add h0, ← Real.rpow_add h0]; norm_num
  have eL : logScale d ^ (-(2 / 3) : ℝ) * logScale d ^ (1 : ℝ) = logScale d ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hL]; norm_num
  rw [Real.rpow_one] at ed eL
  unfold gammaS mono betaS
  have : (d : ℝ) ^ (-(4 / 3 : ℝ)) * logScale d ^ (-(2 / 3 : ℝ)) * d * logScale d =
      ((d : ℝ) ^ (-(4 / 3) : ℝ) * d) * (logScale d ^ (-(2 / 3) : ℝ) * logScale d) := by ring
  rw [this, ed, eL]; ring

/-- `d^(-1/2) L^(9/2) = d^(-3/8) L^(9/2) d^(-1/8)`. -/
theorem rpow_half_split (hd : 1 ≤ d) :
    (d : ℝ) ^ (-(1 / 2) : ℝ) * logScale d ^ (9 / 2 : ℝ) =
      mono (-(3 / 8)) (9 / 2) d * (d : ℝ) ^ (-(1 / 8 : ℝ)) := by
  have h0 := natCast_pos_of_one_le hd
  have e : (d : ℝ) ^ (-(3 / 8) : ℝ) * (d : ℝ) ^ (-(1 / 8) : ℝ) = (d : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  unfold mono; rw [← e]; ring

/-- `d² β² = d^(3/2)`. -/
theorem sq_betaS_sq (hd : 1 ≤ d) : (d : ℝ) ^ 2 * betaS d ^ 2 = (d : ℝ) ^ (3 / 2 : ℝ) := by
  have h0 := natCast_pos_of_one_le hd
  rw [betaS_sq hd, ← Real.rpow_two, ← Real.rpow_add h0]; norm_num

/-- `f d² = K d^(15/8)`. -/
theorem fS_mul_sq (K : ℝ) (hd : 1 ≤ d) : fS K d * (d : ℝ) ^ 2 = K * (d : ℝ) ^ (15 / 8 : ℝ) := by
  have h0 := natCast_pos_of_one_le hd
  unfold fS
  rw [← Real.rpow_two, mul_assoc, ← Real.rpow_add h0]; norm_num

/-- `d² β = d^(7/4)`. -/
theorem sq_mul_betaS (hd : 1 ≤ d) : (d : ℝ) ^ 2 * betaS d = (d : ℝ) ^ (7 / 4 : ℝ) := by
  have h0 := natCast_pos_of_one_le hd
  unfold betaS; rw [← Real.rpow_two, ← Real.rpow_add h0]; norm_num

/-- `f² d² = K² d^(7/4)`. -/
theorem fS_sq_mul_sq (K : ℝ) (hd : 1 ≤ d) :
    fS K d ^ 2 * (d : ℝ) ^ 2 = K ^ 2 * (d : ℝ) ^ (7 / 4 : ℝ) := by
  rw [fS_sq K hd, mul_assoc, mul_comm (betaS d), sq_mul_betaS hd]

/-! ### Pointwise estimates (`n` in the window) -/

/-- If `d²/8 ≤ n` and `8 ≤ d^(1/6) L^(-2/3)`, then `(√(nγ))⁻¹ ≤ β`. -/
theorem inv_sqrt_le_betaS (hd : 1 ≤ d) {n : ℝ} (hn : (d : ℝ) ^ 2 / 8 ≤ n)
    (hm : 8 ≤ mono (1 / 6) (-(2 / 3)) d) : (Real.sqrt (n * gammaS d))⁻¹ ≤ betaS d := by
  have hβ := betaS_pos hd
  have hγ := gammaS_pos hd
  have hn0 : 0 < n := lt_of_lt_of_le (by have := natCast_pos_of_one_le hd; positivity) hn
  have hid := sq_gammaS_betaS_sq hd
  have h1 : 1 ≤ n * gammaS d * betaS d ^ 2 := by
    have : (d : ℝ) ^ 2 / 8 * gammaS d * betaS d ^ 2 ≤ n * gammaS d * betaS d ^ 2 := by
      have := mul_le_mul_of_nonneg_right hn (le_of_lt hγ)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    nlinarith
  have hs : 1 ≤ betaS d * Real.sqrt (n * gammaS d) := by
    rw [← Real.sqrt_sq hβ.le, ← Real.sqrt_mul (by positivity)]
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  have hsq : 0 < Real.sqrt (n * gammaS d) := Real.sqrt_pos.2 (by positivity)
  rw [inv_eq_one_div, div_le_iff₀ hsq]
  linarith

/-- If `d²/8 ≤ n`, then `β⁻¹ (d √d / n) ≤ 8 β`. -/
theorem feature_term_le (hd : 1 ≤ d) {n : ℝ} (hn : (d : ℝ) ^ 2 / 8 ≤ n) :
    (betaS d)⁻¹ * ((d : ℝ) * Real.sqrt d / n) ≤ 8 * betaS d := by
  have h0 := natCast_pos_of_one_le hd
  have hβ := betaS_pos hd
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 h0
  have hsd2 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt h0.le
  have hb := betaS_sq_mul_sqrt hd
  rw [show (betaS d)⁻¹ * ((d : ℝ) * Real.sqrt d / n) = (d : ℝ) * Real.sqrt d / (n * betaS d) by
    field_simp]
  rw [div_le_iff₀ (by positivity)]
  have key : ((d : ℝ) * Real.sqrt d) * Real.sqrt d ≤ (8 * n * betaS d ^ 2) * Real.sqrt d := by
    have e1 : ((d : ℝ) * Real.sqrt d) * Real.sqrt d = (d : ℝ) ^ 2 := by rw [mul_assoc, hsd2]; ring
    have e2 : (8 * n * betaS d ^ 2) * Real.sqrt d = 8 * n := by
      rw [mul_assoc, hb]; ring
    rw [e1, e2]; linarith
  have := le_of_mul_le_mul_right key hsd
  nlinarith

/-- If `n ≤ d²` and `d^(-1/12) L^(1/3) ≤ 1/4`, then `γ (2d log n) ≤ β`. -/
theorem barrier_term_le (hd : 1 ≤ d) {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ (d : ℝ) ^ 2)
    (hm : mono (-(1 / 12)) (1 / 3) d ≤ 1 / 4) :
    gammaS d * (2 * d * Real.log n) ≤ betaS d := by
  have h0 := natCast_pos_of_one_le hd
  have hγ := gammaS_pos hd
  have hβ := betaS_pos hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog : Real.log n ≤ 2 * logScale d := by
    have := Real.log_le_log hn0 hn
    rw [Real.log_pow] at this
    rw [logScale_eq_one_add hd]; push_cast at this; linarith
  have hid := gammaS_mul hd
  calc gammaS d * (2 * d * Real.log n) ≤ gammaS d * (2 * d * (2 * logScale d)) := by
        apply mul_le_mul_of_nonneg_left _ hγ.le
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 4 * (gammaS d * d * logScale d) := by ring
    _ = 4 * (mono (-(1 / 12)) (1 / 3) d * betaS d) := by rw [hid]
    _ ≤ betaS d := by nlinarith

/-- If `d²/5 ≤ n`, then `1/(n β²) ≤ 5 d^(-3/2)`. -/
theorem inv_n_betaS_sq_le (hd : 1 ≤ d) {n : ℝ} (hn : (d : ℝ) ^ 2 / 5 ≤ n) :
    1 / (n * betaS d ^ 2) ≤ 5 * (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h0 := natCast_pos_of_one_le hd
  have hβ := betaS_pos hd
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hid := sq_betaS_sq hd
  have hp : (0 : ℝ) < (d : ℝ) ^ (3 / 2 : ℝ) := by positivity
  rw [Real.rpow_neg h0.le, div_le_iff₀ (by positivity)]
  have : (d : ℝ) ^ (3 / 2 : ℝ) / 5 ≤ n * betaS d ^ 2 := by
    rw [← hid]
    have := mul_le_mul_of_nonneg_right hn (show 0 ≤ betaS d ^ 2 by positivity)
    linarith
  have hinv : 5 * ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((d : ℝ) ^ (3 / 2 : ℝ) / 5) = 1 := by field_simp
  nlinarith [inv_pos.2 hp]

end Scalars

/-! ### Asymptotic scalar facts -/

theorem tendsto_fS (K : ℝ) : Tendsto (fS K) atTop (𝓝 0) := by
  have := (tendsto_natCast_rpow_neg (show (0 : ℝ) < 1 / 8 by norm_num)).const_mul K
  rw [mul_zero] at this
  exact this

theorem tendsto_one_div_n_betaS_sq (n : ℕ → ℕ) (hn : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 5 ≤ n d) :
    Tendsto (fun d => 1 / ((n d : ℝ) * betaS d ^ 2)) atTop (𝓝 0) := by
  have h := (tendsto_natCast_rpow_neg (show (0 : ℝ) < 3 / 2 by norm_num)).const_mul 5
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hn, eventually_ge_atTop 1] with d hd h1
    have := betaS_pos h1
    have : (0 : ℝ) < n d := lt_of_lt_of_le (by have := natCast_pos_of_one_le h1; positivity) hd
    positivity
  · filter_upwards [hn, eventually_ge_atTop 1] with d hd h1
    exact inv_n_betaS_sq_le h1 hd

theorem betaS_pow4 {d : ℕ} (hd : 1 ≤ d) : betaS d ^ 4 * d = 1 := by
  have h := betaS_sq_mul_sqrt hd
  have h0 := natCast_pos_of_one_le hd
  have e : betaS d ^ 4 * d = (betaS d ^ 2 * Real.sqrt d) ^ 2 := by
    rw [mul_pow, ← pow_mul, Real.sq_sqrt h0.le]
  rw [e, h, one_pow]

theorem tendsto_one_div_n_betaS_pow4 (n : ℕ → ℕ) (hn : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 5 ≤ n d) :
    Tendsto (fun d => 1 / ((n d : ℝ) * betaS d ^ 4)) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => 5 * (d : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (5 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hn, eventually_ge_atTop 1] with d hd h1
    have := betaS_pos h1
    have : (0 : ℝ) < n d := lt_of_lt_of_le (by have := natCast_pos_of_one_le h1; positivity) hd
    positivity
  · filter_upwards [hn, eventually_ge_atTop 1] with d hd h1
    have h0 := natCast_pos_of_one_le h1
    have hb := betaS_pow4 h1
    have hb4 : betaS d ^ 4 = 1 / (d : ℝ) := by rw [eq_div_iff h0.ne']; exact hb
    have hn0 : (0 : ℝ) < n d := lt_of_lt_of_le (by positivity) hd
    rw [hb4, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith

/-! ## The fixed laws (no free measure argument) -/

theorem continuous_featW (d : ℕ) : Continuous (featW d) := by
  have h1 : Continuous fun v : Fin d → ℝ => vecMulVec (Real.sqrt d • v) (Real.sqrt d • v) :=
    Continuous.matrix_vecMulVec (continuous_const_smul _) (continuous_const_smul _)
  exact (h1.sub continuous_const).const_smul (Real.sqrt d)⁻¹

theorem measurable_featW (d : ℕ) : Measurable (featW d) := (continuous_featW d).measurable

/-- Law of one actual feature `W = featW d v` with `v ∼ 𝒩(0, I_d/d)` (the repository law). -/
noncomputable def featLaw (d : ℕ) : Measure (SqMat d) := (gaussianPoint d).map (featW d)

instance (d : ℕ) : IsProbabilityMeasure (featLaw d) := by
  unfold featLaw; infer_instance

/-- Row law of a hybrid array: actual feature (`true`) or Gaussian reference feature (`false`). -/
noncomputable def rowLaw (d : ℕ) (b : Bool) : Measure (SqMat d) :=
  if b then featLaw d else frobGaussPoint d

instance (d : ℕ) (b : Bool) : IsProbabilityMeasure (rowLaw d b) := by
  unfold rowLaw; split <;> infer_instance

/-- The law of a hybrid array with pattern `p` (independent rows). -/
noncomputable def hybridLaw (d n : ℕ) (p : Fin n → Bool) : Measure (Fin n → SqMat d) :=
  Measure.pi fun j => rowLaw d (p j)

/-- The all-`W` hybrid law is the law of `featArr v`, `v ∼ gaussianSample`. -/
theorem hybridLaw_allW (d n : ℕ) :
    hybridLaw d n (fun _ => true) = (gaussianSample d n).map featArr := by
  have hf : (featArr : (Fin n → Fin d → ℝ) → Fin n → SqMat d) =
      fun v i => featW d (v i) := rfl
  rw [hf, gaussianSample, Measure.pi_map_pi (fun _ => (measurable_featW d).aemeasurable)]
  rfl

theorem gaussianSample_featArr_le (d n : ℕ) (S : Set (Fin n → SqMat d)) :
    gaussianSample d n {v | featArr v ∈ S} ≤ hybridLaw d n (fun _ => true) S := by
  rw [hybridLaw_allW]
  exact Measure.le_map_apply (measurable_pi_iff.mpr fun i =>
    (measurable_featW d).comp (measurable_pi_apply i)).aemeasurable S

/-! ## Named analytic hypotheses (each a prose result, NOT proved here) -/

/-- The two domain/barrier pairs used: `(R_d°, B₊)` and the spectral boxes `(R_d^(a,b), B_{a,b})`. -/
def AdmissiblePair (d : ℕ) (D : Set (SqMat d)) (B : SqMat d → ℝ) : Prop :=
  (D = traceDomain d ∧ B = logDetBarrier) ∨
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ D = boxDomain d a b ∧ B = boxBarrier a b

/-- The KS leave-one-out barrier objective (KS (33)): row `i` removed, normalization `1/(2n)`. -/
noncomputable def looObjB {d n : ℕ} (B : SqMat d → ℝ) (Z : Fin n → SqMat d) (i : Fin n)
    (β γ : ℝ) (θ : SqMat d) (b : ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ j ∈ Finset.univ.erase i, (b - frobPair d (Z j) θ) ^ 2 +
    β * (ridgeFrob d θ + b ^ 2) + γ * B θ

/-- `p` is a leave-one-out minimizer over `D × ℝ`. -/
def IsLOOMin {d n : ℕ} (D : Set (SqMat d)) (B : SqMat d → ℝ) (Z : Fin n → SqMat d) (i : Fin n)
    (β γ : ℝ) (p : SqMat d × ℝ) : Prop :=
  p.1 ∈ D ∧ ∀ θ ∈ D, ∀ b : ℝ, looObjB B Z i β γ p.1 p.2 ≤ looObjB B Z i β γ θ b

/-- The KS scale `S = λ‖θ‖² + b²` with `λ = 2/d`. -/
noncomputable def scaleS (d : ℕ) (p : SqMat d × ℝ) : ℝ := ridgeFrob d p.1 + p.2 ^ 2

/-- **(H_M)** of Theorem 2.9': for every hybrid pattern (this contains the Lindeberg arrays and the
pure `W`/`G` arrays of Efron–Stein), every deleted row and every (pointwise) leave-one-out
minimizer selection, `E S ≤ M₁` and `E S² ≤ M₂` under the fixed hybrid law. The expectations are
lower Lebesgue integrals `∫⁻`, so no measurability of the selection is presupposed (for the unique,
continuous minimizer they are the usual expectations). -/
def LOOScaleMoments (d n : ℕ) (D : Set (SqMat d)) (B : SqMat d → ℝ) (β γ M1 M2 : ℝ) : Prop :=
  ∀ (p : Fin n → Bool) (i : Fin n) (sel : (Fin n → SqMat d) → SqMat d × ℝ),
    (∀ Z, IsLOOMin D B Z i β γ (sel Z)) →
      (∫⁻ Z, ENNReal.ofReal (scaleS d (sel Z)) ∂hybridLaw d n p) ≤ ENNReal.ofReal M1 ∧
      (∫⁻ Z, ENNReal.ofReal (scaleS d (sel Z) ^ 2) ∂hybridLaw d n p) ≤ ENNReal.ofReal M2

/-- The barrier-regularized value `Φ_Z(D, B; β, γ)` (KS (19)). -/
noncomputable def phiDB {d n : ℕ} (D : Set (SqMat d)) (B : SqMat d → ℝ) (Z : Fin n → SqMat d)
    (β γ : ℝ) : ℝ :=
  barrierPhi D (frobPair d) (ridgeFrob d) B Z β γ

/-- **Theorem 2.9' (moment form of KS Theorem 2.9)**, `ks_theorem_2_9_moment_form.md`, for the
Gaussian-point features and the fixed Gaussian reference law `frobGaussSample`. The feature factor
`√dim V (τ/λ + 1)/n` is bounded by `(C_reg/2 + 1) d √d / n` and the constant is absorbed in `C`. -/
def KSMomentForm (C n0 : ℝ) : Prop :=
  ∀ (d n : ℕ) (D : Set (SqMat d)) (B : SqMat d → ℝ) (β γ M1 M2 : ℝ),
    AdmissiblePair d D B → 1 ≤ d → 2 ≤ n → 0 < β → 0 < γ → n0 ≤ (n : ℝ) * γ →
    LOOScaleMoments d n D B β γ M1 M2 →
      |(∫ v, phiDB D B (featArr v) β γ ∂gaussianSample d n) -
          ∫ G, phiDB D B G β γ ∂frobGaussSample d n| ≤
        C * ((Real.sqrt ((n : ℝ) * γ))⁻¹ * (1 + M2) + β⁻¹ * ((d : ℝ) * Real.sqrt d / n) * M1) ∧
      MemLp (fun v : Fin n → Fin d → ℝ => phiDB D B (featArr v) β γ) 2 (gaussianSample d n) ∧
      variance (fun v : Fin n → Fin d → ℝ => phiDB D B (featArr v) β γ) (gaussianSample d n) ≤
        C * M2 / n ∧
      Integrable (fun G : Fin n → SqMat d => phiDB D B G β γ) (frobGaussSample d n)

/-- **Main Lemma** (hybrid scale moments, `stretch_two_sided.md` Sec. 1): `(H_M)` with `M₁ = M₂ = M̄`
for `β ≥ 1/d` and `n ≥ d²/8`. -/
def MainLemmaHyp (Mbar : ℝ) (d1 : ℕ) : Prop :=
  ∀ (d n : ℕ) (D : Set (SqMat d)) (B : SqMat d → ℝ) (β γ : ℝ),
    AdmissiblePair d D B → d1 ≤ d → (d : ℝ) ^ 2 / 8 ≤ n → 1 / (d : ℝ) ≤ β → 0 < γ →
      LOOScaleMoments d n D B β γ Mbar Mbar

/-- **Theorem 2.9' as used** (mean in moment form with the Main Lemma moments folded into `Cm`,
plus KS (26) in the generic form `Var ≤ C_v/(β² n)`, plus the `L²`/integrability facts), at the
parameters of the Main Lemma. -/
def KSMeanVarAt (Cm Cv n0 : ℝ) (d1 : ℕ) : Prop :=
  ∀ (d n : ℕ) (D : Set (SqMat d)) (B : SqMat d → ℝ) (β γ : ℝ),
    AdmissiblePair d D B → d1 ≤ d → 2 ≤ n → (d : ℝ) ^ 2 / 8 ≤ n → 1 / (d : ℝ) ≤ β → β ≤ 1 →
    0 < γ → n0 ≤ (n : ℝ) * γ →
      |(∫ v, phiDB D B (featArr v) β γ ∂gaussianSample d n) -
          ∫ G, phiDB D B G β γ ∂frobGaussSample d n| ≤
        Cm * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + β⁻¹ * ((d : ℝ) * Real.sqrt d / n)) ∧
      MemLp (fun v : Fin n → Fin d → ℝ => phiDB D B (featArr v) β γ) 2 (gaussianSample d n) ∧
      variance (fun v : Fin n → Fin d → ℝ => phiDB D B (featArr v) β γ) (gaussianSample d n) ≤
        Cv / (β ^ 2 * n) ∧
      Integrable (fun G : Fin n → SqMat d => phiDB D B G β γ) (frobGaussSample d n)

/-- `KSMomentForm` and the Main Lemma give `KSMeanVarAt`. -/
theorem ksMeanVarAt_of_momentForm {C n0 Mbar : ℝ} {d1 : ℕ} (hC : 0 ≤ C) (hMbar : 0 ≤ Mbar)
    (hks : KSMomentForm C n0) (hml : MainLemmaHyp Mbar d1) :
    KSMeanVarAt (C * (1 + Mbar)) (C * Mbar) n0 (max d1 1) := by
  intro d n D B β γ hadm hdd hn2 hn8 hβd hβ1 hγ hng
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hdd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hβd
  have hmom := hml d n D B β γ hadm (le_trans (le_max_left _ _) hdd) hn8 hβd hγ
  obtain ⟨h1, h2, h3, h4⟩ := hks d n D B β γ Mbar Mbar hadm hd1 hn2 hβ hγ hng hmom
  refine ⟨h1.trans ?_, h2, h3.trans ?_, h4⟩
  · have hs : 0 ≤ (Real.sqrt ((n : ℝ) * γ))⁻¹ := by positivity
    have hw : 0 ≤ β⁻¹ * ((d : ℝ) * Real.sqrt d / n) := by positivity
    have : (Real.sqrt ((n : ℝ) * γ))⁻¹ * (1 + Mbar) + β⁻¹ * ((d : ℝ) * Real.sqrt d / n) * Mbar ≤
        (1 + Mbar) * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + β⁻¹ * ((d : ℝ) * Real.sqrt d / n)) := by
      nlinarith
    calc _ ≤ C * ((1 + Mbar) * ((Real.sqrt ((n : ℝ) * γ))⁻¹ +
          β⁻¹ * ((d : ℝ) * Real.sqrt d / n))) := mul_le_mul_of_nonneg_left this hC
      _ = _ := by ring
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hb2 : β ^ 2 ≤ 1 := by nlinarith
    rw [div_le_div_iff₀ hn0 (by positivity)]
    have : 0 ≤ C * Mbar := mul_nonneg hC hMbar
    nlinarith [mul_le_mul_of_nonneg_left hb2 (mul_nonneg this hn0.le)]

/-- The small-ball event with an absolute threshold `A` (Lemma B). -/
def SmallBallGoodAbs {d n : ℕ} (A c : ℝ) (Z : Fin n → SqMat d) : Prop :=
  ∀ R : SqMat d, R.PosSemidef → R.trace = d → ∀ b : ℝ, A ≤ ridgeFrob d R + b ^ 2 →
    c * (ridgeFrob d R + b ^ 2) ≤ (1 / (n : ℝ)) * ∑ i, (b - frobPair d (Z i) R) ^ 2

/-- The small-ball event on the `n - 1` rows `j ≠ i` (normalization `1/n`). -/
def SmallBallGoodAbsLOO {d n : ℕ} (A c : ℝ) (Z : Fin n → SqMat d) (i : Fin n) : Prop :=
  ∀ R : SqMat d, R.PosSemidef → R.trace = d → ∀ b : ℝ, A ≤ ridgeFrob d R + b ^ 2 →
    c * (ridgeFrob d R + b ^ 2) ≤
      (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, (b - frobPair d (Z j) R) ^ 2

theorem smallBallGoodAbs_of_LOO {d n : ℕ} {A c : ℝ} {Z : Fin n → SqMat d} {i : Fin n}
    (h : SmallBallGoodAbsLOO A c Z i) : SmallBallGoodAbs A c Z := by
  intro R hR htr b hb
  refine (h R hR htr b hb).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
    fun j _ _ => sq_nonneg _

/-- **Lemma B** (hybrid small ball on the rows `j ≠ i`, independent non-identical rows, fixed
hybrid laws), with failure rate `exp(-q₀ d)` (prose: `exp(-q₀² (n-1)/8)`, which is smaller for
`n ≥ d²/9` and `d` large; A07's concentration route gives `exp(-q d)`). -/
def HybridSmallBallHyp (A c Cf q0 : ℝ) (dR : ℕ) : Prop :=
  ∀ d n : ℕ, dR ≤ d → (d : ℝ) ^ 2 / 9 ≤ n → ∀ (p : Fin n → Bool) (i : Fin n),
    hybridLaw d n p {Z | ¬ SmallBallGoodAbsLOO A c Z i} ≤
      ENNReal.ofReal (Cf * Real.exp (-(q0 * d)))

/-- GAP_G near the endpoint `m₊` (the form proved unconditionally from A01/A04's Gordon escape). -/
def HGapNear : Prop :=
  ∀ (d n : ℕ) (f : ℝ), 5 ≤ d → 0 < f → f ≤ 1 / 2 → 252 ≤ f * (d : ℝ) ^ 2 →
    (1 + f) * center d ≤ n → (n : ℝ) ≤ (1 + f) * center d + 1 →
      1 - ENNReal.ofReal (Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392))) ≤
        frobGaussSample d n {G | f ^ 2 / 98 ≤ Phi0 G}

/-- A02's `HGap` implies `HGapNear`. -/
theorem hGapNear_of_hGap (h : Upper.HGap) : HGapNear := by
  intro d n f hd hf hf1 hfd hlo hhi
  refine h d n f hd hf hf1 (by linarith) hlo ?_
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  unfold center at hhi
  nlinarith

/-- **Step S1** of the SAT side (FIT_G witness plus KS Lemma 2.11, in expectation, under the fixed
reference law): `E Φ_G(box, B_box; β, γ) ≤ C_G β + 3/n + γ · 2d log n`. -/
def GaussMeanBoxHyp (CG : ℝ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, (d : ℝ) ^ 2 / 8 ≤ n →
    (n : ℝ) ≤ (1 - fS K d) * center d → ∀ γ : ℝ, 0 < γ →
      Integrable (fun G : Fin n → SqMat d => phiDB (boxDomain d (fS K d / 98) (2450 / fS K d))
          (boxBarrier (fS K d / 98) (2450 / fS K d)) G (betaS d) γ) (frobGaussSample d n) →
      (∫ G, phiDB (boxDomain d (fS K d / 98) (2450 / fS K d))
          (boxBarrier (fS K d / 98) (2450 / fS K d)) G (betaS d) γ ∂frobGaussSample d n) ≤
        CG * betaS d + 3 / n + γ * (2 * d * Real.log n)

/-- The closed SAT box `{(f/98) I ⪯ R ⪯ (2450/f) I, Tr R = d}`. -/
noncomputable def boxS (K : ℝ) (d : ℕ) : Set (Mat d) := lowerBox d (fS K d / 98) (2450 / fS K d)

/-- The approximate-minimizer tolerance `ε = β/(4(m₋ + 1))`. -/
noncomputable def epsS (K : ℝ) (d : ℕ) : ℝ := betaS d / (4 * ((mMinus (fS K) d : ℝ) + 1))

/-- **LOO_RESIDUAL (L3)**, conditional Hanson–Wright on the box, with `M` independent of `K`. -/
def LOOHansonWrightUniform : Prop :=
  ∀ A : ℝ, 0 < A → ∃ M : ℝ, 0 < M ∧ ∀ K : ℝ, 1 ≤ K →
    Tendsto (fun d => stdGaussianSample d (mMinus (fS K) d)
      {v | ¬ LOOChaosGood (betaS d) (epsS K d) (A * d) (M * Real.sqrt (logScale d)) (boxS K d) v})
      atTop (𝓝 0)

/-- **EXACT** (KS Theorem 1.9 with A03's `p_T` rate), one constant for all `m ≤ 3d²/10`. -/
def ExactifierUniform (C : ℝ) : Prop :=
  ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, 0 < m d) → (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
    Tendsto (fun d => stdGaussianSample d (m d) {v | ExactifierBound C v}ᶜ) atTop (𝓝 0)

/-! ## UNSAT side (prose `stretch_two_sided.md` Sec. 2, Theorem U') -/

/-- The deterministic chain of Theorem U': on a fit, one of three good events fails. -/
theorem fit_subset_bad_abs {d n : ℕ} {β γ ε A c Ew Eg C1 K : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 < A) (hc : 0 < c)
    (hbar : γ * (d * Real.log (1 / ε)) ≤ β) (hmean : Eg ≤ Ew + C1 * β)
    (hgapE : K ^ 2 * β / 196 ≤ Eg) (hK : 196 * (A + 3 + C1) < K ^ 2) :
    {v : Fin n → Fin d → ℝ | HasEllipsoidFit v} ⊆
      ({v | ¬ SmallBallGoodAbs A c (featArr v)} ∪ {v | β < ε * anchorF (featArr v) β}) ∪
        {v | PhiB (featArr v) β γ < Ew - β} := by
  intro v hv
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hcon
  obtain ⟨⟨hsb, hanc⟩, hvar⟩ := hcon
  obtain ⟨R, hR, htr, b, hres⟩ := exists_zero_loss_of_fit hd hn hv
  have hs : ridgeFrob d R + b ^ 2 < A := by
    by_contra hs
    push Not at hs
    have h1 := hsb R hR htr b hs
    simp only [hres, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
      mul_zero] at h1
    nlinarith [mul_pos hc (lt_of_lt_of_le hA hs)]
  have hobj : objF (frobPair d) (ridgeFrob d) (featArr v) β R b =
      β * (ridgeFrob d R + b ^ 2) := by
    unfold objF
    simp only [hres, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
      mul_zero, zero_add]
  have hBR := phiB_le_of_psd (featArr v) hβ.le hγ hε0 hε1 hR htr b
  rw [hobj] at hBR
  have h2 : β * (ridgeFrob d R + b ^ 2) ≤ β * A := mul_le_mul_of_nonneg_left hs.le hβ.le
  have hKb : K ^ 2 * β ≤ 196 * (A + 3 + C1) * β := by nlinarith
  have := (mul_le_mul_iff_left₀ hβ).1 hKb
  linarith

theorem aux_le_three {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) : (1 + 2 * b) * b ≤ 3 := by nlinarith

/-- The UNSAT failure bound `e(d, n)`. -/
noncomputable def upperErr (Cv Cf q0 : ℝ) (d n : ℕ) : ℝ :=
  Cf * Real.exp (-(q0 * (d : ℝ))) + 3 * (1 / ((n : ℝ) * betaS d ^ 2)) +
    Cv * (1 / ((n : ℝ) * betaS d ^ 4))

/-- Theorem U', pointwise in `d`: under the scalar side conditions, `fitProb d n ≤ e(d, n)`. -/
theorem upper_pointwise_stretch {Cm Cv n0 A c Cf q0 : ℝ} {d1 dR : ℕ} (hCm : 0 ≤ Cm)
    (hCv : 0 ≤ Cv) (hA : 0 < A) (hc : 0 < c) (hCf : 0 ≤ Cf)
    (hkv : KSMeanVarAt Cm Cv n0 d1) (hsb : HybridSmallBallHyp A c Cf q0 dR)
    (hgap : HGapNear) {K : ℝ} (hK1 : 1 ≤ K) (hK : 196 * (A + 3 + 9 * Cm) < K ^ 2)
    {d n : ℕ} (hd5 : 5 ≤ d) (hd1' : d1 ≤ d) (hdR : dR ≤ d)
    (hnlo : (d : ℝ) ^ 2 / 5 ≤ n) (hnhi : (n : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10)
    (hcen : (1 + fS K d) * center d ≤ n)
    (hm1 : 8 ≤ mono (1 / 6) (-(2 / 3)) d) (hm2 : mono (-(1 / 12)) (1 / 3) d ≤ 1 / 4)
    (hm3 : 8 * |n0| ≤ mono (2 / 3) (-(2 / 3)) d) (hfh : fS K d < 1 / 2)
    (hnup : (n : ℝ) ≤ (1 + fS K d) * center d + 1)
    (h168 : 252 ≤ K * (d : ℝ) ^ (15 / 8 : ℝ))
    (hexp : Real.exp (-(K ^ 2 * (d : ℝ) ^ (7 / 4 : ℝ) / 392)) < 1 / 2) :
    fitProb d n ≤ ENNReal.ofReal (upperErr Cv Cf q0 d n) := by
  have hKpos : 0 < K := by linarith
  have hd1 : 1 ≤ d := by omega
  have hd0 := natCast_pos_of_one_le hd1
  have hdr5 : (5 : ℝ) ≤ d := by exact_mod_cast hd5
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnlo
  have hn5 : (5 : ℝ) ≤ n := by nlinarith
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hβ : 0 < betaS d := betaS_pos hd1
  have hγ : 0 < gammaS d := gammaS_pos hd1
  have hfpos : 0 < fS K d := fS_pos hKpos hd1
  have hn8 : (d : ℝ) ^ 2 / 8 ≤ n := by nlinarith
  have hnd2 : (n : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hng : n0 ≤ (n : ℝ) * gammaS d := by
    have hid := sq_gammaS hd1
    have h1 : (d : ℝ) ^ 2 / 8 * gammaS d ≤ n * gammaS d := mul_le_mul_of_nonneg_right hn8 hγ.le
    have h3 : (d : ℝ) ^ 2 / 8 * gammaS d = mono (2 / 3) (-(2 / 3)) d / 8 := by rw [← hid]; ring
    have := le_abs_self n0
    linarith
  obtain ⟨hmean, hL2, hV, hintG⟩ := hkv d n (traceDomain d) logDetBarrier (betaS d) (gammaS d)
    (Or.inl ⟨rfl, rfl⟩) hd1' hn2 hn8 (inv_le_betaS hd1) (betaS_le_one hd1) hγ hng
  change |(∫ v, PhiB (featArr v) (betaS d) (gammaS d) ∂gaussianSample d n) -
      ∫ G, PhiB G (betaS d) (gammaS d) ∂frobGaussSample d n| ≤ _ at hmean
  change MemLp (fun v : Fin n → Fin d → ℝ => PhiB (featArr v) (betaS d) (gammaS d)) 2
    (gaussianSample d n) at hL2
  change variance (fun v : Fin n → Fin d → ℝ => PhiB (featArr v) (betaS d) (gammaS d))
    (gaussianSample d n) ≤ _ at hV
  change Integrable (fun G : Fin n → SqMat d => PhiB G (betaS d) (gammaS d))
    (frobGaussSample d n) at hintG
  have herr : Cm * ((Real.sqrt ((n : ℝ) * gammaS d))⁻¹ +
      (betaS d)⁻¹ * ((d : ℝ) * Real.sqrt d / n)) ≤ (9 * Cm) * betaS d := by
    have t1 := inv_sqrt_le_betaS hd1 hn8 hm1
    have t2 := feature_term_le hd1 hn8
    calc _ ≤ Cm * (betaS d + 8 * betaS d) := mul_le_mul_of_nonneg_left (add_le_add t1 t2) hCm
      _ = (9 * Cm) * betaS d := by ring
  have hmeanE : (∫ G, PhiB G (betaS d) (gammaS d) ∂frobGaussSample d n) ≤
      (∫ v, PhiB (featArr v) (betaS d) (gammaS d) ∂gaussianSample d n) +
        (9 * Cm) * betaS d := by
    have := (abs_le.1 hmean).1; linarith
  have hgapE : K ^ 2 * betaS d / 196 ≤ ∫ G, PhiB G (betaS d) (gammaS d) ∂frobGaussSample d n := by
    have hfd2 : 252 ≤ fS K d * (d : ℝ) ^ 2 := by rw [fS_mul_sq K hd1]; exact h168
    have hgp := hgap d n (fS K d) hd5 hfpos hfh.le hfd2 hcen hnup
    have he' : Real.exp (-(fS K d ^ 2 * (d : ℝ) ^ 2 / 392)) < 1 / 2 := by
      rw [fS_sq_mul_sq K hd1]; exact hexp
    have key : fS K d ^ 2 / 98 * (1 - Real.exp (-(fS K d ^ 2 * (d : ℝ) ^ 2 / 392))) ≤
        ∫ G, PhiB G (betaS d) (gammaS d) ∂frobGaussSample d n :=
      gauss_mean_ge hβ.le hγ.le (Real.exp_pos _).le (le_trans he'.le (by norm_num)) hintG hgp
    have hKb : 0 ≤ fS K d ^ 2 / 98 := by positivity
    have h12 : (1 : ℝ) / 2 ≤ 1 - Real.exp (-(fS K d ^ 2 * (d : ℝ) ^ 2 / 392)) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h12 hKb
    rw [← fS_sq K hd1]
    linarith
  have hε0 : (0 : ℝ) < 1 / n := by positivity
  have hε1 : (1 : ℝ) / n < 1 := by rw [div_lt_one hn0]; linarith
  have hbar : gammaS d * (d * Real.log (1 / (1 / (n : ℝ)))) ≤ betaS d := by
    rw [one_div_one_div]
    have hb := barrier_term_le hd1 hn1 hnd2 hm2
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have h2 : (d : ℝ) * Real.log n ≤ 2 * d * Real.log n := by
      have := mul_nonneg hd0.le hl; linarith
    have := mul_le_mul_of_nonneg_left h2 hγ.le
    linarith
  have hsub := fit_subset_bad_abs hd1 hn1 hβ hγ.le hε0 hε1 hA hc hbar hmeanE hgapE hK
  have hd2n : (d : ℝ) ^ 2 / 9 ≤ n := by nlinarith
  have p1 : gaussianSample d n {v | ¬ SmallBallGoodAbs A c (featArr v)} ≤
      ENNReal.ofReal (Cf * Real.exp (-(q0 * (d : ℝ)))) := by
    have i0 : Fin n := ⟨0, by omega⟩
    refine le_trans (measure_mono fun v hv => ?_)
      ((gaussianSample_featArr_le d n {Z | ¬ SmallBallGoodAbsLOO A c Z i0}).trans
      ((hsb d n hdR hd2n (fun _ => true) i0).trans (ENNReal.ofReal_le_ofReal ?_)))
    · exact fun h => hv (smallBallGoodAbs_of_LOO h)
    · exact le_rfl
  have hnb : 0 < (n : ℝ) * betaS d ^ 2 := by positivity
  have p2 := anchor_bad_le (d := d) (n := n) hd1 hn1 (β := betaS d) hε0 hβ hβ.le
  have p2' : ENNReal.ofReal (1 / (n : ℝ) * (1 + 2 * betaS d) / betaS d) ≤
      ENNReal.ofReal (3 * (1 / ((n : ℝ) * betaS d ^ 2))) := by
    apply ENNReal.ofReal_le_ofReal
    have hβ1 : betaS d ≤ 1 := betaS_le_one hd1
    have e1 : 1 / (n : ℝ) * (1 + 2 * betaS d) / betaS d = (1 + 2 * betaS d) * betaS d *
        (1 / ((n : ℝ) * betaS d ^ 2)) := by field_simp
    rw [e1]
    have hpos : 0 ≤ 1 / ((n : ℝ) * betaS d ^ 2) := by positivity
    exact mul_le_mul_of_nonneg_right (aux_le_three hβ.le hβ1) hpos
  have p3 := var_bad_le (d := d) (n := n) (β := betaS d) (γ := gammaS d) hβ hL2
  have p3' : ENNReal.ofReal (variance (fun v : Fin n → Fin d → ℝ =>
      PhiB (featArr v) (betaS d) (gammaS d)) (gaussianSample d n) / betaS d ^ 2) ≤
      ENNReal.ofReal (Cv * (1 / ((n : ℝ) * betaS d ^ 4))) := by
    apply ENNReal.ofReal_le_ofReal
    have : Cv * (1 / ((n : ℝ) * betaS d ^ 4)) = Cv / (betaS d ^ 2 * n) / betaS d ^ 2 := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hV (by positivity)
  set μ := gaussianSample d n with hμ
  set S1 := {v : Fin n → Fin d → ℝ | ¬ SmallBallGoodAbs A c (featArr v)}
  set S2 := {v : Fin n → Fin d → ℝ | betaS d < 1 / (n : ℝ) * anchorF (featArr v) (betaS d)}
  set S3 := {v : Fin n → Fin d → ℝ | PhiB (featArr v) (betaS d) (gammaS d) <
    (∫ w, PhiB (featArr w) (betaS d) (gammaS d) ∂μ) - betaS d}
  have hU : μ {v | HasEllipsoidFit v} ≤ μ S1 + μ S2 + μ S3 :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le S1 S2) le_rfl))
  have hc3 : 0 ≤ Cv * (1 / ((n : ℝ) * betaS d ^ 4)) := by positivity
  have hc2 : 0 ≤ 3 * (1 / ((n : ℝ) * betaS d ^ 2)) := by positivity
  have hc1 : 0 ≤ Cf * Real.exp (-(q0 * (d : ℝ))) := mul_nonneg hCf (Real.exp_pos _).le
  have hsum : μ S1 + μ S2 + μ S3 ≤ ENNReal.ofReal (upperErr Cv Cf q0 d n) := by
    unfold upperErr
    rw [ENNReal.ofReal_add (add_nonneg hc1 hc2) hc3, ENNReal.ofReal_add hc1 hc2]
    exact add_le_add (add_le_add p1 (p2.trans p2')) (p3.trans p3')
  unfold fitProb
  exact hU.trans hsum

/-- **Theorem U' (conditional).** For `K ≥ 1` with `K² > 196 (A + 3 + C(1 + 9 M̄))`,
`fitProb d m₊ → 0` at `m₊ = ⌈(1 + K d^(-1/8)) μ_d⌉`. -/
theorem upper_tendsto_zero_stretch {Cm Cv n0 A c Cf q0 : ℝ} {d1 dR : ℕ} (hCm : 0 ≤ Cm)
    (hCv : 0 ≤ Cv) (hA : 0 < A) (hc : 0 < c) (hCf : 0 ≤ Cf) (hq0 : 0 < q0)
    (hkv : KSMeanVarAt Cm Cv n0 d1) (hsb : HybridSmallBallHyp A c Cf q0 dR)
    (hgap : HGapNear) {K : ℝ} (hK1 : 1 ≤ K) (hK : 196 * (A + 3 + 9 * Cm) < K ^ 2) :
    Tendsto (fun d => fitProb d (mPlus (fS K) d)) atTop (𝓝 0) := by
  have hKpos : 0 < K := by linarith
  have hmem := eventually_mPlus_mem (tendsto_fS K)
  have hlim : Tendsto (fun d => upperErr Cv Cf q0 d (mPlus (fS K) d)) atTop (𝓝 0) := by
    have h1 := tendsto_exp_neg_mul_natCast_pow (c := q0) hq0 1 (by norm_num)
    simp only [pow_one] at h1
    have h2 := tendsto_one_div_n_betaS_sq (mPlus (fS K)) (hmem.mono fun _ h => h.1)
    have h4 := tendsto_one_div_n_betaS_pow4 (mPlus (fS K)) (hmem.mono fun _ h => h.1)
    have := ((h1.const_mul Cf).add (h2.const_mul 3)).add (h4.const_mul Cv)
    simpa [upperErr] using this
  have hd87 : Tendsto (fun d : ℕ => K * (d : ℝ) ^ (15 / 8 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 15 / 8)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hKpos
  have hd74 : Tendsto (fun d : ℕ => Real.exp (-(K ^ 2 * (d : ℝ) ^ (7 / 4 : ℝ) / 392))) atTop
      (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    exact (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)).atTop_div_const
        (by norm_num)
  have hfm : ∀ d : ℕ, 1 ≤ d → (mPlus (fS K) d : ℝ) ≤ (1 + fS K d) * center d + 1 := by
    intro d hd
    have h0 := fS_pos hKpos hd
    exact (mPlus_lt (f := fS K) (d := d) (by linarith)).le
  have hbound : ∀ᶠ d : ℕ in atTop,
      fitProb d (mPlus (fS K) d) ≤ ENNReal.ofReal (upperErr Cv Cf q0 d (mPlus (fS K) d)) := by
    filter_upwards [hmem, (tendsto_mono_atTop (by norm_num : (0 : ℝ) < 1 / 6)
        (-(2 / 3))).eventually_ge_atTop 8,
      (tendsto_mono_zero (by norm_num : (-(1 / 12) : ℝ) < 0) (1 / 3)).eventually
        (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      (tendsto_mono_atTop (by norm_num : (0 : ℝ) < 2 / 3) (-(2 / 3))).eventually_ge_atTop
        (8 * |n0|),
      (tendsto_fS K).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      hd87.eventually_ge_atTop 252,
      hd74.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      eventually_ge_atTop (max (max 5 d1) dR)] with d hmd hm1 hm2 hm3 hfh h168 hexp hdge
    exact upper_pointwise_stretch hCm hCv hA hc hCf hkv hsb hgap hK1 hK
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hdge))
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hdge))
      (le_trans (le_max_right _ _) hdge) hmd.1 hmd.2 le_mPlus hm1 hm2 hm3 hfh
      (hfm d (le_trans (by norm_num) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hdge))))
      h168 hexp
  have hlim' : Tendsto (fun d => ENNReal.ofReal (upperErr Cv Cf q0 d (mPlus (fS K) d))) atTop
      (𝓝 0) := by
    have := ENNReal.tendsto_ofReal hlim
    rwa [ENNReal.ofReal_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) hbound

/-! ## SAT side (prose `stretch_two_sided.md` Sec. 3, Theorem L') -/

section Bridge

variable {d n : ℕ}

theorem feature_transpose (g : Fin d → ℝ) : (feature d g)ᵀ = feature d g := by
  unfold feature
  rw [transpose_smul, transpose_sub, transpose_one, transpose_vecMulVec]

/-- `featArr ((√d)⁻¹ w) = features w`: the two feature conventions agree. -/
theorem featArr_sampleSmul (hd : 0 < d) (w : Fin n → Fin d → ℝ) :
    featArr (sampleSmul (Real.sqrt d)⁻¹ w) = features w := by
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
  funext i
  simp only [featArr, featW, features, feature, sampleSmul, smul_smul, mul_inv_cancel₀ hs,
    one_smul]

/-- Outer-measure transfer from the standard sample to the repository sample. -/
theorem std_preimage_le (S : Set (Fin n → Fin d → ℝ)) :
    stdGaussianSample d n {w | sampleSmul (Real.sqrt d)⁻¹ w ∈ S} ≤ gaussianSample d n S := by
  rw [gaussianSample_eq_map_smul]
  exact Measure.le_map_apply (measurable_sampleSmul _).aemeasurable S

theorem frobInner_eq_frobPair_of_symm {Z : Mat d} (hZ : Zᵀ = Z) (R : Mat d) :
    frobInner Z R = frobPair d Z R := by
  rw [frobPair_apply]; unfold frobInner; rw [hZ]

theorem ridge_eq_ridgeFrob (R : Mat d) : (2 / (d : ℝ)) * frobInner R R = ridgeFrob d R := by
  unfold ridgeFrob; rw [frobInner_eq_sum]; simp only [sq]

theorem phiObj_eq_objF {Z : Fin n → Mat d} (hZ : ∀ i, (Z i)ᵀ = Z i) (β : ℝ) (R : Mat d) (c : ℝ) :
    phiObj Z β R c = objF (frobPair d) (ridgeFrob d) Z β R c := by
  unfold phiObj objF
  rw [ridge_eq_ridgeFrob]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [frobInner_eq_frobPair_of_symm (hZ i)]

theorem boxDomain_subset_lowerBox {a b : ℝ} : boxDomain d a b ⊆ lowerBox d a b := by
  rintro R ⟨hH, hlo, hhi, htr⟩
  have hS : R.IsSymm := by
    unfold Matrix.IsSymm; rw [← conjTranspose_eq_transpose_of_trivial]; exact hH
  refine ⟨⟨hS, fun x => ?_⟩, ⟨(isSymm_one.smul b).sub hS, fun x => ?_⟩, htr⟩
  · have h := hlo.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at h
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
    linarith
  · have h := hhi.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at h
    rw [zero_mul]; exact h

/-- `Φ_Z(closed box; β) ≤ Φ_Z(open box, B_box; β, γ)` for symmetric features. -/
theorem phiVal_le_phiDB_box {Z : Fin n → Mat d} (hZ : ∀ i, (Z i)ᵀ = Z i) {a b β γ : ℝ}
    (ha : a < 1) (hb : 1 < b) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    phiVal Z β (lowerBox d a b) ≤ phiDB (boxDomain d a b) (boxBarrier a b) Z β γ := by
  have : Nonempty (boxDomain d a b × ℝ) := ⟨(⟨1, one_mem_boxDomain ha hb⟩, 0)⟩
  unfold phiDB barrierPhi
  refine le_ciInf fun p => ?_
  have h1 := phiVal_le_phiObj Z hβ (boxDomain_subset_lowerBox p.1.2) p.2
  rw [phiObj_eq_objF hZ] at h1
  have h3 := mul_nonneg hγ (boxBarrier_nonneg ha hb p.1.2)
  linarith

end Bridge

/-! ### Exactification with a fixed constant -/

/-- A07's `tendsto_fitProb_one_of_exactifier_conditional` with the exactifier constant exposed. -/
theorem tendsto_fitProb_one_of_exactifier_const {m : ℕ → ℕ} {C : ℝ}
    (hKS : Tendsto (fun d => stdGaussianSample d (m d) {v | ExactifierBound C v}ᶜ) atTop (𝓝 0))
    (a : ℕ → ℝ) (Good : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ))
    (hGood : Tendsto (fun d => stdGaussianSample d (m d) (Good d)ᶜ) atTop (𝓝 0))
    (hwit : ∀ᶠ d in atTop, ∀ v ∈ Good d, ∃ R : Mat d, ∃ B : ℝ,
      LoewnerLB R (a d) ∧ (∀ i, |(-centeredMap (features v) R) i| ≤ B) ∧
        exactifierRadius C v R B < a d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  set E : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ) := fun d =>
    (Good d ∩ {v | ExactifierBound C v}) ∩ {v | ∀ i, v i ≠ 0} with hE
  refine tendsto_fitProb_one_of_std_subset E ?_ ?_
  · filter_upwards [hwit, eventually_gt_atTop 0] with d hd hd0
    rintro v ⟨⟨hg, hex⟩, hv⟩
    obtain ⟨R, B, hR, hB, hrad⟩ := hd v hg
    exact hasEllipsoidFit_of_exactifierBound hd0 hex hv hR hB hrad
  · have h3 : Tendsto (fun d => stdGaussianSample d (m d)
        {v : Fin (m d) → Fin d → ℝ | ∀ i, v i ≠ 0}ᶜ) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with d hd
      exact (stdGaussianSample_not_ne_zero hd _).symm
    have hsum : Tendsto (fun d => stdGaussianSample d (m d) (Good d)ᶜ +
        stdGaussianSample d (m d) {v | ExactifierBound C v}ᶜ +
        stdGaussianSample d (m d) {v : Fin (m d) → Fin d → ℝ | ∀ i, v i ≠ 0}ᶜ) atTop (𝓝 0) := by
      simpa using (hGood.add hKS).add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun d => ?_)
    calc stdGaussianSample d (m d) (E d)ᶜ
        ≤ stdGaussianSample d (m d) (((Good d)ᶜ ∪ {v | ExactifierBound C v}ᶜ) ∪
            {v : Fin (m d) → Fin d → ℝ | ∀ i, v i ≠ 0}ᶜ) := by
          refine measure_mono fun v hv => ?_
          simp only [hE, Set.compl_inter, Set.mem_union] at hv ⊢
          tauto
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)

/-! ### The SAT rate at `β = d^(-1/4)`, `f = K d^(-1/8)` (Condition (P')) -/

theorem sat_rate {K C C1 M : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (hM : 0 ≤ M)
    (hK : 196 * C * Real.sqrt (C1 + 1) < K) :
    ∀ᶠ d : ℕ in atTop, ∀ m : ℕ, 2 * (m : ℝ) ≤ (d : ℝ) ^ 2 →
      C * (Real.sqrt (2 * m * ((C1 + 1) * betaS d)) / d +
        logL d ^ 4 * (2 * (M * Real.sqrt (logScale d) + Real.sqrt (C1 + 1) + 1)) /
          Real.sqrt d) < fS K d / 98 := by
  set s := Real.sqrt (C1 + 1) with hs
  have hs1 : 1 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hT : 0 < M + s + 1 := by linarith
  have hK0 : 0 < K := lt_of_le_of_lt (by positivity) hK
  filter_upwards [(tendsto_mono_zero (by norm_num : (-(3 / 8) : ℝ) < 0) (9 / 2)).eventually
      (ge_mem_nhds (show (0 : ℝ) < s / (2 * (M + s + 1)) by positivity)),
    eventually_ge_atTop 1] with d hmono hd m hm
  have hd0 := natCast_pos_of_one_le hd
  have hβ := betaS_pos hd
  have hp : (0 : ℝ) < (d : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
  have hL := one_le_logScale d
  have hsqL : 1 ≤ Real.sqrt (logScale d) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL
  have t1 : Real.sqrt (2 * m * ((C1 + 1) * betaS d)) / d ≤ s * (d : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [div_le_iff₀ hd0, ← sqrt_betaS hd, hs, ← Real.sqrt_mul (by linarith)]
    calc Real.sqrt (2 * m * ((C1 + 1) * betaS d)) ≤ Real.sqrt ((d : ℝ) ^ 2 * ((C1 + 1) * betaS d)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hm (by positivity))
      _ = Real.sqrt ((C1 + 1) * betaS d) * d := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hd0.le, mul_comm]
  have hlogL : logL d = logScale d := (logScale_eq_log hd).symm
  have hw : logScale d ^ 4 * Real.sqrt (logScale d) / Real.sqrt d =
      mono (-(3 / 8)) (9 / 2) d * (d : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [logScale_pow_four_mul_sqrt hd, rpow_half_split hd]
  have t2 : logL d ^ 4 * (2 * (M * Real.sqrt (logScale d) + s + 1)) / Real.sqrt d ≤
      s * (d : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [hlogL]
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
    have hl4 : 0 ≤ logScale d ^ 4 := by positivity
    have h1 : M * Real.sqrt (logScale d) + s + 1 ≤ (M + s + 1) * Real.sqrt (logScale d) := by
      nlinarith
    have h2 : logScale d ^ 4 * (2 * (M * Real.sqrt (logScale d) + s + 1)) / Real.sqrt d ≤
        2 * (M + s + 1) * (logScale d ^ 4 * Real.sqrt (logScale d) / Real.sqrt d) := by
      rw [div_le_iff₀ hsd, mul_div_assoc', div_mul_cancel₀ _ hsd.ne']
      nlinarith [mul_le_mul_of_nonneg_left h1 hl4]
    rw [hw] at h2
    have h3 : 2 * (M + s + 1) * mono (-(3 / 8)) (9 / 2) d ≤ s := by
      have := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2 * (M + s + 1) by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    calc _ ≤ 2 * (M + s + 1) * (mono (-(3 / 8)) (9 / 2) d * (d : ℝ) ^ (-(1 / 8 : ℝ))) := h2
      _ = (2 * (M + s + 1) * mono (-(3 / 8)) (9 / 2) d) * (d : ℝ) ^ (-(1 / 8 : ℝ)) := by ring
      _ ≤ s * (d : ℝ) ^ (-(1 / 8 : ℝ)) := mul_le_mul_of_nonneg_right h3 hp.le
  have hsum := add_le_add t1 t2
  have hCs : C * (2 * s) < K / 98 := by nlinarith
  calc C * (Real.sqrt (2 * m * ((C1 + 1) * betaS d)) / d +
        logL d ^ 4 * (2 * (M * Real.sqrt (logScale d) + s + 1)) / Real.sqrt d)
      ≤ C * (s * (d : ℝ) ^ (-(1 / 8 : ℝ)) + s * (d : ℝ) ^ (-(1 / 8 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum hC
    _ = C * (2 * s) * (d : ℝ) ^ (-(1 / 8 : ℝ)) := by ring
    _ < K / 98 * (d : ℝ) ^ (-(1 / 8 : ℝ)) := mul_lt_mul_of_pos_right hCs hp
    _ = fS K d / 98 := by unfold fS; ring

/-! ### The SAT value bound (Steps S1–S2) -/

/-- The SAT value constant `C₁' = C_G + 3 + C(1 + 9 M̄)`. -/
noncomputable def satC1 (Cm CG : ℝ) : ℝ := CG + 3 + 9 * Cm

theorem sat_value_pointwise {Cm Cv n0 CG : ℝ} {d1 : ℕ} (hCm : 0 ≤ Cm) (_hCv : 0 ≤ Cv)
    (hkv : KSMeanVarAt Cm Cv n0 d1) {K : ℝ} {d n : ℕ}
    (hd1' : d1 ≤ d) (hd1 : 1 ≤ d) (hn2 : 2 ≤ n) (hn8 : (d : ℝ) ^ 2 / 8 ≤ n)
    (hnd2 : (n : ℝ) ≤ (d : ℝ) ^ 2) (hf0 : 0 < fS K d) (hf : fS K d ≤ 1 / 2)
    (hm1 : 8 ≤ mono (1 / 6) (-(2 / 3)) d) (hm2 : mono (-(1 / 12)) (1 / 3) d ≤ 1 / 4)
    (hng : n0 ≤ (n : ℝ) * gammaS d) (h3n : 3 / (n : ℝ) ≤ betaS d)
    (hgm : Integrable (fun G : Fin n → SqMat d => phiDB (boxDomain d (fS K d / 98)
          (2450 / fS K d)) (boxBarrier (fS K d / 98) (2450 / fS K d)) G (betaS d) (gammaS d))
          (frobGaussSample d n) →
        (∫ G, phiDB (boxDomain d (fS K d / 98) (2450 / fS K d))
          (boxBarrier (fS K d / 98) (2450 / fS K d)) G (betaS d) (gammaS d)
            ∂frobGaussSample d n) ≤
        CG * betaS d + 3 / n + gammaS d * (2 * d * Real.log n)) :
    gaussianSample d n {v | ¬ phiDB (boxDomain d (fS K d / 98) (2450 / fS K d))
        (boxBarrier (fS K d / 98) (2450 / fS K d)) (featArr v) (betaS d) (gammaS d) ≤
          satC1 Cm CG * betaS d} ≤
      ENNReal.ofReal (Cv * (1 / ((n : ℝ) * betaS d ^ 4))) := by
  have hβ := betaS_pos hd1
  have hγ := gammaS_pos hd1
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha0 : 0 < fS K d / 98 := by positivity
  have ha1 : fS K d / 98 < 1 := by linarith
  have hb1 : 1 < 2450 / fS K d := by rw [lt_div_iff₀ hf0]; linarith
  have hadm : AdmissiblePair d (boxDomain d (fS K d / 98) (2450 / fS K d))
      (boxBarrier (fS K d / 98) (2450 / fS K d)) := Or.inr ⟨_, _, ha0, ha1, hb1, rfl, rfl⟩
  obtain ⟨hmean, hL2, hV, hintG⟩ := hkv d n _ _ (betaS d) (gammaS d) hadm hd1' hn2 hn8
    (inv_le_betaS hd1) (betaS_le_one hd1) hγ hng
  have hgm := hgm hintG
  have herr : Cm * ((Real.sqrt ((n : ℝ) * gammaS d))⁻¹ +
      (betaS d)⁻¹ * ((d : ℝ) * Real.sqrt d / n)) ≤ (9 * Cm) * betaS d := by
    have t1 := inv_sqrt_le_betaS hd1 hn8 hm1
    have t2 := feature_term_le hd1 hn8
    calc _ ≤ Cm * (betaS d + 8 * betaS d) := mul_le_mul_of_nonneg_left (add_le_add t1 t2) hCm
      _ = (9 * Cm) * betaS d := by ring
  have hbar := barrier_term_le hd1 hn1 hnd2 hm2
  have hEw : (∫ v, phiDB (boxDomain d (fS K d / 98) (2450 / fS K d))
      (boxBarrier (fS K d / 98) (2450 / fS K d)) (featArr v) (betaS d) (gammaS d)
        ∂gaussianSample d n) ≤ (satC1 Cm CG - 1) * betaS d := by
    have := (abs_le.1 hmean).2
    unfold satC1
    nlinarith
  refine le_trans (measure_mono ?_) ((meas_ge_le_variance_div_sq hL2 hβ).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · intro v hv
    simp only [Set.mem_ofPred_eq, not_le] at hv ⊢
    rw [abs_of_pos (by linarith)]
    linarith
  · have : Cv * (1 / ((n : ℝ) * betaS d ^ 4)) = Cv / (betaS d ^ 2 * n) / betaS d ^ 2 := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hV (by positivity)

/-! ### Theorem L' -/

/-- **Theorem L' (conditional).** For `K ≥ 1` with `K > 196 C_T √(C₁' + 1)`, `fitProb d m₋ → 1`
at `m₋ = ⌊(1 − K d^(-1/8)) μ_d⌋`. -/
theorem lower_tendsto_one_stretch {Cm Cv n0 CG CT : ℝ} {d1 : ℕ} (hCm : 0 ≤ Cm)
    (hCv : 0 ≤ Cv) (hCG : 0 ≤ CG) (hCT : 0 ≤ CT)
    (hkv : KSMeanVarAt Cm Cv n0 d1) (hgm : GaussMeanBoxHyp CG)
    (hhw : LOOHansonWrightUniform) (hex : ExactifierUniform CT) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : 196 * CT * Real.sqrt (satC1 Cm CG + 1) < K) :
    Tendsto (fun d => fitProb d (mMinus (fS K) d)) atTop (𝓝 1) := by
  set C1 := satC1 Cm CG with hC1def
  have hC1 : 0 ≤ C1 := by rw [hC1def]; unfold satC1; positivity
  have hKpos : 0 < K := by linarith
  obtain ⟨M, hM, hHW⟩ := hhw ((C1 + 1) / 2) (by positivity)
  have hHWK := hHW K hK1
  have hmem := eventually_mMinus_mem (tendsto_fS K)
  have hKS := hex (mMinus (fS K)) (by
    filter_upwards [hmem, eventually_ge_atTop 1] with d h hd
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : (0 : ℝ) < (d : ℝ) ^ 2 / 5 := by positivity
    exact_mod_cast lt_of_lt_of_le h2 h.1) (hmem.mono fun _ h => h.2)
  have hinv := tendsto_one_div_n_betaS_sq (mMinus (fS K)) (hmem.mono fun _ h => h.1)
  have hinv4 := tendsto_one_div_n_betaS_pow4 (mMinus (fS K)) (hmem.mono fun _ h => h.1)
  set Good : (d : ℕ) → Set (Fin (mMinus (fS K) d) → Fin d → ℝ) := fun d =>
    {w | phiVal (features w) (betaS d) (boxS K d) ≤ C1 * betaS d} ∩
      {w | LOOChaosGood (betaS d) (epsS K d) ((C1 + 1) / 2 * d) (M * Real.sqrt (logScale d))
        (boxS K d) w} with hGood
  -- the value-bound failure
  have hval : ∀ᶠ d : ℕ in atTop,
      stdGaussianSample d (mMinus (fS K) d)
          {w | ¬ phiVal (features w) (betaS d) (boxS K d) ≤ C1 * betaS d} ≤
        ENNReal.ofReal (Cv * (1 / ((mMinus (fS K) d : ℝ) * betaS d ^ 4))) := by
    filter_upwards [hmem, (tendsto_mono_atTop (by norm_num : (0 : ℝ) < 1 / 6)
        (-(2 / 3))).eventually_ge_atTop 8,
      (tendsto_mono_zero (by norm_num : (-(1 / 12) : ℝ) < 0) (1 / 3)).eventually
        (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      (tendsto_mono_atTop (by norm_num : (0 : ℝ) < 2 / 3) (-(2 / 3))).eventually_ge_atTop
        (8 * |n0|),
      (tendsto_fS K).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      hinv.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)),
      hgm K hK1, eventually_ge_atTop (max 15 d1)] with d hmd hm1 hm2 hm3 hfh hi3 hgmd hdge
    set n := mMinus (fS K) d
    have hd1' : d1 ≤ d := le_trans (le_max_right _ _) hdge
    have hd15 : 15 ≤ d := le_trans (le_max_left _ _) hdge
    have hd1 : 1 ≤ d := by omega
    have hd0 := natCast_pos_of_one_le hd1
    have hdr : (15 : ℝ) ≤ d := by exact_mod_cast hd15
    have hβ := betaS_pos hd1
    have hγ := gammaS_pos hd1
    have hf0 := fS_pos hKpos hd1
    have hnlo := hmd.1
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnlo
    have hn2r : (2 : ℝ) ≤ n := by nlinarith
    have hn2 : 2 ≤ n := by exact_mod_cast hn2r
    have hn8 : (d : ℝ) ^ 2 / 8 ≤ n := by nlinarith
    have hnd2 : (n : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [hmd.2]
    have hng : n0 ≤ (n : ℝ) * gammaS d := by
      have hid := sq_gammaS hd1
      have h1 : (d : ℝ) ^ 2 / 8 * gammaS d ≤ n * gammaS d := mul_le_mul_of_nonneg_right hn8 hγ.le
      have h3 : (d : ℝ) ^ 2 / 8 * gammaS d = mono (2 / 3) (-(2 / 3)) d / 8 := by rw [← hid]; ring
      have := le_abs_self n0
      linarith
    have h3n : 3 / (n : ℝ) ≤ betaS d := by
      have hb2 : betaS d ^ 2 ≤ betaS d := by
        have := betaS_le_one hd1; nlinarith
      have e : 3 / (n : ℝ) = 3 * betaS d ^ 2 * (1 / ((n : ℝ) * betaS d ^ 2)) := by field_simp
      rw [e]
      have : 3 * betaS d ^ 2 * (1 / ((n : ℝ) * betaS d ^ 2)) ≤ 3 * betaS d ^ 2 * (1 / 3) :=
        mul_le_mul_of_nonneg_left hi3 (by positivity)
      linarith
    have hcen : (n : ℝ) ≤ (1 - fS K d) * center d := mMinus_le (by linarith)
    have hgmn := hgmd n hn8 hcen (gammaS d) hγ
    have hpt := sat_value_pointwise (K := K) hCm hCv hkv hd1' hd1 hn2 hn8 hnd2 hf0 hfh hm1
      hm2 hng h3n hgmn
    refine le_trans ?_ hpt
    refine le_trans (measure_mono ?_) (std_preimage_le _)
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw ⊢
    intro hle
    apply hw
    have hsym : ∀ i, (features w i)ᵀ = features w i := fun i => feature_transpose _
    have := phiVal_le_phiDB_box hsym (a := fS K d / 98) (b := 2450 / fS K d) (by linarith)
      (by rw [lt_div_iff₀ hf0]; linarith) hβ.le hγ.le (γ := gammaS d)
    rw [featArr_sampleSmul (by omega)] at hle
    exact this.trans hle
  have hvalT : Tendsto (fun d => stdGaussianSample d (mMinus (fS K) d)
      {w | ¬ phiVal (features w) (betaS d) (boxS K d) ≤ C1 * betaS d}) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (hinv4.const_mul Cv)
    rw [mul_zero, ENNReal.ofReal_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => zero_le) hval
  have hGoodT : Tendsto (fun d => stdGaussianSample d (mMinus (fS K) d) (Good d)ᶜ) atTop
      (𝓝 0) := by
    have hsum := hvalT.add hHWK
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun d => ?_)
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro w hw
    simp only [hGood, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or] at hw
    exact hw
  refine tendsto_fitProb_one_of_exactifier_const hKS (fun d => fS K d / 98) Good hGoodT ?_
  filter_upwards [sat_rate (K := K) (C := CT) (C1 := C1) (M := M) hCT hC1 hM.le hK, hmem,
    (tendsto_fS K).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    eventually_ge_atTop 1] with d hrate hmd hfh hd1
  intro w hw
  have hvw : phiVal (features w) (betaS d) (lowerBox d (fS K d / 98) (2450 / fS K d)) ≤
      C1 * betaS d := hw.1
  have hHWw : LOOChaosGood (betaS d) (epsS K d) ((C1 + 1) / 2 * d) (M * Real.sqrt (logScale d))
      (lowerBox d (fS K d / 98) (2450 / fS K d)) w := hw.2
  have hd0 : 0 < d := by omega
  have hβ := betaS_pos hd1
  have hf0 := fS_pos hKpos hd1
  have hm0 : (0 : ℝ) ≤ (mMinus (fS K) d : ℝ) := Nat.cast_nonneg _
  have hden : (0 : ℝ) < 4 * ((mMinus (fS K) d : ℝ) + 1) := by positivity
  have hε : 0 < epsS K d := div_pos hβ hden
  have hεβ : epsS K d ≤ betaS d := by
    unfold epsS; rw [div_le_iff₀ hden]; nlinarith
  have hεm : 4 * (mMinus (fS K) d : ℝ) * epsS K d ≤ 1 := by
    unfold epsS
    rw [← mul_div_assoc, div_le_one hden]
    have := betaS_le_one hd1; nlinarith
  have ha : fS K d / 98 ≤ 1 := by linarith
  have hb : 1 ≤ 2450 / fS K d := by rw [le_div_iff₀ hf0]; linarith
  have hMs : (0 : ℝ) ≤ M * Real.sqrt (logScale d) := by positivity
  obtain ⟨R, hR, h2, hinf⟩ := lower_witness hd0 w hβ hε hεβ hεm ha hb hC1 hMs hvw hHWw
  refine ⟨R, 2 * (M * Real.sqrt (logScale d) + Real.sqrt (C1 + 1) + 1), hR, hinf, ?_⟩
  have hm2 : 2 * (mMinus (fS K) d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [hmd.2]
  refine lt_of_le_of_lt ?_ (hrate (mMinus (fS K) d) hm2)
  unfold exactifierRadius
  apply mul_le_mul_of_nonneg_left _ hCT
  refine add_le_add (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)) le_rfl
  simpa [mul_assoc] using h2

/-! ## The two-sided window (Theorem 2S, conditional) -/

/-- **Theorem 2S (conditional).** From the named hypotheses (Theorem 2.9' in moment form, the
Main Lemma, the hybrid small ball, `GAP_G`, Step S1 under the fixed Gaussian law, the
leave-one-out Hanson–Wright bound and the exactifier), the two-sided relative window
`K d^(-1/8)` holds for every `K` above an explicit threshold. -/
theorem stretch_window_of_large_K_kv {Cm Cv n0 A c Cf q0 CG CT : ℝ} {d1 dR : ℕ}
    (hCm : 0 ≤ Cm) (hCv : 0 ≤ Cv) (hA : 0 < A) (hc : 0 < c) (hCf : 0 ≤ Cf) (hq0 : 0 < q0) (hCG : 0 ≤ CG)
    (hCT : 0 ≤ CT)
    (hkv : KSMeanVarAt Cm Cv n0 d1) (hsb : HybridSmallBallHyp A c Cf q0 dR)
    (hgap : HGapNear) (hgm : GaussMeanBoxHyp CG) (hhw : LOOHansonWrightUniform)
    (hex : ExactifierUniform CT) {K : ℝ} (hK1 : 1 ≤ K)
    (hKU : 196 * (A + 3 + 9 * Cm) < K ^ 2)
    (hKL : 196 * CT * Real.sqrt (satC1 Cm CG + 1) < K) :
    RelativeWindow (fun d => K * (d : ℝ) ^ (-(1 / 8 : ℝ))) :=
  relativeWindow_of_endpoints (f := fS K)
    (lower_tendsto_one_stretch hCm hCv hCG hCT hkv hgm hhw hex hK1 hKL)
    (upper_tendsto_zero_stretch hCm hCv hA hc hCf hq0 hkv hsb hgap hK1 hKU)

/-- **Theorem 2S, existential form (conditional).** -/
theorem stretch_window_kv {Cm Cv n0 A c Cf q0 CG CT : ℝ} {d1 dR : ℕ}
    (hCm : 0 ≤ Cm) (hCv : 0 ≤ Cv) (hA : 0 < A) (hc : 0 < c) (hCf : 0 ≤ Cf) (hq0 : 0 < q0) (hCG : 0 ≤ CG)
    (hCT : 0 ≤ CT)
    (hkv : KSMeanVarAt Cm Cv n0 d1) (hsb : HybridSmallBallHyp A c Cf q0 dR)
    (hgap : HGapNear) (hgm : GaussMeanBoxHyp CG) (hhw : LOOHansonWrightUniform)
    (hex : ExactifierUniform CT) :
    ∃ K : ℝ, 0 < K ∧ RelativeWindow (fun d => K * (d : ℝ) ^ (-(1 / 8 : ℝ))) := by
  set X := 196 * (A + 3 + 9 * Cm)
  set Y := 196 * CT * Real.sqrt (satC1 Cm CG + 1)
  have hY : 0 ≤ Y := by positivity
  set K := 1 + Real.sqrt X + Y
  have hs : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  have hK1 : 1 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  have hKU : X < K ^ 2 := (Real.sqrt_lt' hKpos).1 (by linarith)
  have hKL : Y < K := by linarith
  exact ⟨K, hKpos, stretch_window_of_large_K_kv hCm hCv hA hc hCf hq0 hCG hCT hkv hsb hgap hgm hhw
    hex hK1 hKU hKL⟩

/-- The same window for A07's goal predicate `RelativeWindowSpec`. -/
theorem stretch_windowSpec_kv {Cm Cv n0 A c Cf q0 CG CT : ℝ} {d1 dR : ℕ}
    (hCm : 0 ≤ Cm) (hCv : 0 ≤ Cv) (hA : 0 < A) (hc : 0 < c) (hCf : 0 ≤ Cf) (hq0 : 0 < q0) (hCG : 0 ≤ CG)
    (hCT : 0 ≤ CT)
    (hkv : KSMeanVarAt Cm Cv n0 d1) (hsb : HybridSmallBallHyp A c Cf q0 dR)
    (hgap : HGapNear) (hgm : GaussMeanBoxHyp CG) (hhw : LOOHansonWrightUniform)
    (hex : ExactifierUniform CT) :
    ∃ K : ℝ, 0 < K ∧ RelativeWindowSpec (fun d => K * (d : ℝ) ^ (-(1 / 8 : ℝ))) := by
  obtain ⟨K, hK, h⟩ := stretch_window_kv hCm hCv hA hc hCf hq0 hCG hCT hkv hsb hgap
    hgm hhw hex
  exact ⟨K, hK, h.toSpec⟩

/-- **Theorem 2S (Theorem 2.9' + Main Lemma form, conditional).** -/
theorem stretch_window_conditional {C n0 Mbar A c Cf q0 CG CT : ℝ} {d1 dR : ℕ}
    (hC : 0 ≤ C) (hMbar : 0 ≤ Mbar) (hA : 0 < A) (hc : 0 < c) (hCf : 0 ≤ Cf) (hq0 : 0 < q0)
    (hCG : 0 ≤ CG) (hCT : 0 ≤ CT)
    (hks : KSMomentForm C n0) (hml : MainLemmaHyp Mbar d1) (hsb : HybridSmallBallHyp A c Cf q0 dR)
    (hgap : HGapNear) (hgm : GaussMeanBoxHyp CG) (hhw : LOOHansonWrightUniform)
    (hex : ExactifierUniform CT) :
    ∃ K : ℝ, 0 < K ∧ RelativeWindow (fun d => K * (d : ℝ) ^ (-(1 / 8 : ℝ))) :=
  stretch_window_kv (by positivity) (mul_nonneg hC hMbar) hA hc hCf hq0 hCG hCT
    (ksMeanVarAt_of_momentForm hC hMbar hks hml) hsb hgap hgm hhw hex

/-- The same window for A07's goal predicate `RelativeWindowSpec`. -/
theorem stretch_windowSpec_conditional {C n0 Mbar A c Cf q0 CG CT : ℝ} {d1 dR : ℕ}
    (hC : 0 ≤ C) (hMbar : 0 ≤ Mbar) (hA : 0 < A) (hc : 0 < c) (hCf : 0 ≤ Cf) (hq0 : 0 < q0)
    (hCG : 0 ≤ CG) (hCT : 0 ≤ CT)
    (hks : KSMomentForm C n0) (hml : MainLemmaHyp Mbar d1) (hsb : HybridSmallBallHyp A c Cf q0 dR)
    (hgap : HGapNear) (hgm : GaussMeanBoxHyp CG) (hhw : LOOHansonWrightUniform)
    (hex : ExactifierUniform CT) :
    ∃ K : ℝ, 0 < K ∧ RelativeWindowSpec (fun d => K * (d : ℝ) ^ (-(1 / 8 : ℝ))) := by
  obtain ⟨K, hK, h⟩ := stretch_window_conditional hC hMbar hA hc hCf hq0 hCG hCT hks hml hsb hgap
    hgm hhw hex
  exact ⟨K, hK, h.toSpec⟩

end EllipsoidFitting.TighterWindow.Stretch
