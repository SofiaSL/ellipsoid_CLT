import Mathlib
import tighter.lower_value
import tighter.lower_hw
import tighter.upper_integrated2

/-!
# Lower side, integration round 4 (worker A03)

Successor of `lower_tendsto_one_final`. The value bound is now derived from the decoupled KS inputs
on the moving box (`lower_value_failure`), FIT_G comes from A04's `fit_final_gordon_only`, KS
Lemma 2.2 is proved (`ksDualityLemma`), and the leave-one-out Hanson–Wright step is proved.

Remaining named hypotheses of `lower_tendsto_one_final2`:
* `hG : ∀ d, GordonMinMaxStatement (MatE d)` (Gordon's min–max lower tail);
* `hmean`: KS (25) decoupled mean bound on the box `R_d^(a,b)` with barrier `B_{a,b}`, in the
  same shape as the upper side's `KSMeanBound` input;
* `hvar`: KS (26) `KSVarianceW` on the box;
* `hL2`, `hintG`: `L²` of the actual and integrability of the Gaussian box barrier values;
* `hup`, `hsp`, `hlt`: KS Proposition 3.1 (45), 3.3 (48), 3.4.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal BigOperators

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- Generic SAT limit from a value hypothesis (no coupling). -/
theorem lower_tendsto_one_of_value {m : ℕ → ℕ} {β ε a b : ℕ → ℝ}
    (hval : ∃ C1 : ℝ, 0 ≤ C1 ∧ Tendsto (fun d => stdGaussianSample d (m d)
      {v | ¬ phiVal (features v) (β d) (lowerBox d (a d) (b d)) ≤ C1 * β d}) atTop (𝓝 0))
    (hHW : LOOHansonWrightHyp m β ε (fun d => lowerBox d (a d) (b d)))
    (hKS : KSExactifierHyp m)
    (hpar : ∀ᶠ d in atTop, 0 < β d ∧ 0 < ε d ∧ ε d ≤ β d ∧ 4 * (m d : ℝ) * ε d ≤ 1 ∧
      a d ≤ 1 ∧ 1 ≤ b d)
    (hrate : ∀ C A M : ℝ, 0 ≤ C → 0 ≤ A → 0 ≤ M → ∀ᶠ d in atTop,
      C * (Real.sqrt (2 * m d * (A * β d)) / d +
        logL d ^ 4 * (2 * (M * Real.sqrt (logScale d) + A)) / Real.sqrt d) < a d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  obtain ⟨C1, hC1, hCt⟩ := hval
  obtain ⟨M, hM, hMt⟩ := hHW ((C1 + 1) / 2) (by positivity)
  refine tendsto_fitProb_one_of_exactifier_conditional hKS a (fun d =>
    {v | phiVal (features v) (β d) (lowerBox d (a d) (b d)) ≤ C1 * β d} ∩
    {v | LOOChaosGood (β d) (ε d) ((C1 + 1) / 2 * d) (M * Real.sqrt (logScale d))
      (lowerBox d (a d) (b d)) v}) ?_ ?_
  · have hsum := hCt.add hMt
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun d => ?_)
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro v hv
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or] at hv
    rcases hv with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro CT hCT
    filter_upwards [hpar, eventually_gt_atTop 0,
      hrate CT (C1 + 2) M hCT.le (by positivity) hM.le] with d hd hd0 hr
    obtain ⟨hβ, hε, hεβ, hεm, ha, hb⟩ := hd
    rintro v ⟨hval, hHWv⟩
    obtain ⟨R, hR, h2, hinf⟩ := lower_witness hd0 v hβ hε hεβ hεm ha hb hC1
      (by positivity) hval hHWv
    set s := Real.sqrt (C1 + 1)
    set L := logScale d
    have hL : 1 ≤ L := one_le_logScale d
    have hsqL : 1 ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL
    have hs : s ≤ C1 + 1 := by
      have : s ^ 2 = C1 + 1 := Real.sq_sqrt (by linarith)
      have h0 : 0 ≤ s := Real.sqrt_nonneg _
      nlinarith
    refine ⟨R, 2 * (M * Real.sqrt L + s + 1), hR, ?_, ?_⟩
    · intro i
      refine (hinf i).trans ?_
      nlinarith
    · refine lt_of_le_of_lt ?_ hr
      unfold exactifierRadius
      apply mul_le_mul_of_nonneg_left _ hCT.le
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
      have hl4 : 0 ≤ logL d ^ 4 := by positivity
      have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ hdpos.le
        refine h2.trans (Real.sqrt_le_sqrt ?_)
        have : (C1 + 1) * β d ≤ (C1 + 2) * β d := by nlinarith
        have h0 : (0 : ℝ) ≤ 2 * m d := by positivity
        exact mul_le_mul_of_nonneg_left this h0
      · apply div_le_div_of_nonneg_right _ hsd
        apply mul_le_mul_of_nonneg_left _ hl4
        nlinarith

/-! ### Scalar facts for the value bound -/

theorem eventually_exp_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, 28 * (d : ℝ) * Real.exp (-(c * d)) ≤ 1 := by
  have h : Tendsto (fun d : ℕ => (c * d) ^ 1 * Real.exp (-(c * d))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < c / 28 by positivity)] with d hd
  rw [pow_one] at hd
  have he := Real.exp_pos (-(c * d))
  have : c * (28 * d * Real.exp (-(c * d))) ≤ c * 1 := by nlinarith
  exact le_of_mul_le_mul_left this hc

theorem fK_sq_mul_sq_ge {K : ℝ} (hK : 0 < K) {d : ℕ} (hd : 1 ≤ d) :
    K ^ 2 * d ≤ fK K d ^ 2 * (d : ℝ) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL := one_le_logScale d
  have hf : K * (d : ℝ) ^ (-(1 / 14) : ℝ) ≤ fK K d := by
    unfold fK slack
    have : (1 : ℝ) ≤ logScale d ^ (5 / 14 : ℝ) := Real.one_le_rpow hL (by norm_num)
    have h0 : 0 ≤ K * (d : ℝ) ^ (-(1 / 14) : ℝ) := by positivity
    nlinarith
  have h0 : 0 ≤ K * (d : ℝ) ^ (-(1 / 14) : ℝ) := by positivity
  have hsq : (K * (d : ℝ) ^ (-(1 / 14) : ℝ)) ^ 2 ≤ fK K d ^ 2 := pow_le_pow_left₀ h0 hf 2
  have e : (K * (d : ℝ) ^ (-(1 / 14) : ℝ)) ^ 2 * (d : ℝ) ^ 2 =
      K ^ 2 * d * (d : ℝ) ^ (6 / 7 : ℝ) := by
    have e1 : ((d : ℝ) ^ (-(1 / 14) : ℝ)) ^ 2 = (d : ℝ) ^ (-(1 / 7) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
    have e2 : (d : ℝ) ^ (-(1 / 7) : ℝ) * d = (d : ℝ) ^ (6 / 7 : ℝ) := by
      rw [show (6 / 7 : ℝ) = -(1 / 7) + 1 by norm_num, Real.rpow_add hd0, Real.rpow_one]
    rw [mul_pow, e1, ← e2]; ring
  have h67 : (1 : ℝ) ≤ (d : ℝ) ^ (6 / 7 : ℝ) := Real.one_le_rpow hd1 (by norm_num)
  have : K ^ 2 * d ≤ K ^ 2 * d * (d : ℝ) ^ (6 / 7 : ℝ) := by
    have : 0 ≤ K ^ 2 * (d : ℝ) := by positivity
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (d : ℝ))]

theorem betaL_sq_ge {d : ℕ} (hd : 1 ≤ d) (hb1 : betaL d ≤ 1) : 1 / (d : ℝ) ≤ betaL d ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hb := betaL_pos hd
  have hid := betaL_identity hd
  have hL := one_le_logScale d
  have h7 : 1 / (d : ℝ) ≤ betaL d ^ 7 := by
    rw [div_le_iff₀ hd0]; linarith
  have : betaL d ^ 7 ≤ betaL d ^ 2 := pow_le_pow_of_le_one hb.le hb1 (by norm_num)
  linarith

theorem gammaL_eq (d : ℕ) : gammaL d = betaL d / (d * logScale d) := rfl


/-- The Gaussian tail term. -/
theorem lower_exp_term_le {K : ℝ} (hK : 0 < K) {d : ℕ} (hd1 : 1 ≤ d) (hb1 : betaL d ≤ 1)
    (hexp : 28 * (d : ℝ) * Real.exp (-(K ^ 2 / 1024 * d)) ≤ 1) :
    14 / betaL d * (2 * Real.exp (-(fK K d ^ 2 * (d : ℝ) ^ 2 / 1024))) ≤ betaL d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hb := betaL_pos hd1
  have hsq := fK_sq_mul_sq_ge hK hd1
  have he : Real.exp (-(fK K d ^ 2 * (d : ℝ) ^ 2 / 1024)) ≤ Real.exp (-(K ^ 2 / 1024 * d)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hbsq := betaL_sq_ge hd1 hb1
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  have : 28 * Real.exp (-(K ^ 2 / 1024 * d)) ≤ 1 / d := by
    rw [le_div_iff₀ hd0]; linarith
  nlinarith

/-- The log term `γ (2d) log n ≤ 4 β`. -/
theorem lower_log_term_le {d n : ℕ} (hd1 : 1 ≤ d) (hn1 : 1 ≤ n) (hnd : (n : ℝ) ≤ (d : ℝ) ^ 2)
    {β : ℝ} (hb : 0 < β) :
    β / (d * logScale d) * (2 * d) * Real.log (1 / (1 / (n : ℝ))) ≤ 4 * β := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL := one_le_logScale d
  rw [one_div_one_div]
  have hlogn : Real.log n ≤ 2 * logScale d :=
    calc Real.log n ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log hn0 hnd
      _ = 2 * Real.log d := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * logScale d := by rw [logScale_eq_one_add hd1]; linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have e : β / (d * logScale d) * (2 * d) * Real.log n = 2 * β * Real.log n / logScale d := by
    field_simp
  rw [e, div_le_iff₀ (by linarith)]
  nlinarith

/-- The comparison term `A ≤ Cm (√5 + 5) β`. -/
theorem lower_A_term_le {d n : ℕ} (hd1 : 1 ≤ d) (hn : (d : ℝ) ^ 2 / 5 ≤ n) {Cm : ℝ} (hCm : 0 ≤ Cm)
    (hfeat : (betaL d ^ 2)⁻¹ / Real.sqrt d / betaL d ≤ 1) :
    Cm / betaL d ^ 2 * ((Real.sqrt ((n : ℝ) * gammaL d))⁻¹ + (d : ℝ) * Real.sqrt d / n) ≤
      Cm * (Real.sqrt 5 + 5) * betaL d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  set β := betaL d
  have hb : 0 < β := betaL_pos hd1
  have hγ : 0 < gammaL d := by rw [gammaL_eq]; have := logScale_pos d; positivity
  have hsg : 0 < Real.sqrt (gammaL d) := Real.sqrt_pos.mpr hγ
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hbal : (β ^ 2)⁻¹ / (d * Real.sqrt (gammaL d)) = β := by
    rw [gammaL_eq]; exact lower_balance_first hb hd0 (logScale_pos d) (betaL_identity hd1)
  have hsn : (d : ℝ) / Real.sqrt 5 ≤ Real.sqrt n := by
    rw [div_le_iff₀ (by positivity), ← Real.sqrt_mul hn0.le]
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith
  have a1 : (Real.sqrt ((n : ℝ) * gammaL d))⁻¹ ≤ Real.sqrt 5 / (d * Real.sqrt (gammaL d)) := by
    rw [Real.sqrt_mul hn0.le]
    have h5 : (0 : ℝ) < Real.sqrt 5 := by positivity
    rw [show Real.sqrt 5 / (d * Real.sqrt (gammaL d)) = ((d / Real.sqrt 5) * Real.sqrt (gammaL d))⁻¹ by
      field_simp]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hsn hsg.le)
  have a2 : (d : ℝ) * Real.sqrt d / n ≤ 5 / Real.sqrt d := by
    rw [div_le_div_iff₀ hn0 hsd]
    have : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
    nlinarith
  have a3 : (β ^ 2)⁻¹ * (5 / Real.sqrt d) ≤ 5 * β := by
    have h := hfeat
    rw [div_le_one hb] at h
    calc (β ^ 2)⁻¹ * (5 / Real.sqrt d) = 5 * ((β ^ 2)⁻¹ / Real.sqrt d) := by ring
      _ ≤ 5 * β := by linarith
  have a4 : (β ^ 2)⁻¹ * (Real.sqrt 5 / (d * Real.sqrt (gammaL d))) = Real.sqrt 5 * β := by
    rw [show (β ^ 2)⁻¹ * (Real.sqrt 5 / (d * Real.sqrt (gammaL d))) =
      Real.sqrt 5 * ((β ^ 2)⁻¹ / (d * Real.sqrt (gammaL d))) by ring, hbal]
  have hmain : (β ^ 2)⁻¹ * ((Real.sqrt ((n : ℝ) * gammaL d))⁻¹ + (d : ℝ) * Real.sqrt d / n) ≤
      (Real.sqrt 5 + 5) * β := by
    calc (β ^ 2)⁻¹ * ((Real.sqrt ((n : ℝ) * gammaL d))⁻¹ + (d : ℝ) * Real.sqrt d / n)
        ≤ (β ^ 2)⁻¹ * (Real.sqrt 5 / (d * Real.sqrt (gammaL d)) + 5 / Real.sqrt d) :=
          mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by positivity)
      _ = (β ^ 2)⁻¹ * (Real.sqrt 5 / (d * Real.sqrt (gammaL d))) +
          (β ^ 2)⁻¹ * (5 / Real.sqrt d) := by ring
      _ ≤ Real.sqrt 5 * β + 5 * β := by rw [a4]; linarith
      _ = (Real.sqrt 5 + 5) * β := by ring
  calc Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * gammaL d))⁻¹ + (d : ℝ) * Real.sqrt d / n)
      = Cm * ((β ^ 2)⁻¹ * ((Real.sqrt ((n : ℝ) * gammaL d))⁻¹ + (d : ℝ) * Real.sqrt d / n)) := by
        ring
    _ ≤ Cm * ((Real.sqrt 5 + 5) * β) := mul_le_mul_of_nonneg_left hmain hCm
    _ = Cm * (Real.sqrt 5 + 5) * β := by ring

/-- `T ≤ C₁ β` for the threshold of `lower_value_failure`. -/
theorem lower_T_le {K Cm : ℝ} (hK : 0 < K) (hCm : 0 ≤ Cm) {d : ℕ} (hd1 : 1 ≤ d)
    (hn : (d : ℝ) ^ 2 / 5 ≤ mMinus (fK K) d) (hn' : (mMinus (fK K) d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10)
    (hb1 : betaL d ≤ 1) (hanc : 1 / ((mMinus (fK K) d : ℝ) * betaL d) ≤ 1 / 3)
    (hfeat : (betaL d ^ 2)⁻¹ / Real.sqrt d / betaL d ≤ 1)
    (hexp : 28 * (d : ℝ) * Real.exp (-(K ^ 2 / 1024 * d)) ≤ 1) :
    1250 * betaL d + (6 + 8 * betaL d ^ 2) / (14 / betaL d) +
      14 / betaL d * (2 * Real.exp (-(fK K d ^ 2 * (d : ℝ) ^ 2 / 1024))) +
      1 / (mMinus (fK K) d : ℝ) * (1 + 2 * betaL d) +
      gammaL d * (2 * d) * Real.log (1 / (1 / (mMinus (fK K) d : ℝ))) +
      Cm / betaL d ^ 2 * ((Real.sqrt ((mMinus (fK K) d : ℝ) * gammaL d))⁻¹ +
        (d : ℝ) * Real.sqrt d / (mMinus (fK K) d : ℝ)) + betaL d ≤
      (1258 + Cm * (Real.sqrt 5 + 5)) * betaL d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hb := betaL_pos hd1
  have hn0 : (0 : ℝ) < mMinus (fK K) d := lt_of_lt_of_le (by positivity) hn
  have hn1 : 1 ≤ mMinus (fK K) d := by exact_mod_cast hn0
  have t1 : (6 + 8 * betaL d ^ 2) / (14 / betaL d) ≤ betaL d := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]; nlinarith
  have t2 := lower_exp_term_le hK hd1 hb1 hexp
  have t3 : 1 / (mMinus (fK K) d : ℝ) * (1 + 2 * betaL d) ≤ betaL d := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hanc
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn0]
    nlinarith
  have t4 := lower_log_term_le hd1 hn1 (by nlinarith) hb
  rw [← gammaL_eq] at t4
  have t5 := lower_A_term_le hd1 hn hCm hfeat
  nlinarith

/-- The KS inputs on the moving box, in the shape of the upper side's `KSMeanBound` input. -/
def LowerKSMeanInput (Cm n0 : ℝ) : Prop :=
  ∀ (d n : ℕ) (β γ f : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
    0 < f → f < 1 →
    KSMeanBound (stdGaussianSample d n) (designMeasure (MatE d) n)
      (boxDomain d (f / 98) (2450 / f)) (boxBarrier (f / 98) (2450 / f)) β γ
      (fun v i => quadFeature (v i)) (fun X => featG X)
      (Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n))

/-- KS (26) on the moving box. -/
def LowerKSVarianceInput (Cv n0 : ℝ) : Prop :=
  ∀ (d n : ℕ) (β γ f : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
    0 < f → f < 1 →
    KSVarianceW (stdGaussianSample d n) (boxDomain d (f / 98) (2450 / f))
      (boxBarrier (f / 98) (2450 / f)) β γ (fun v i => quadFeature (v i)) (Cv / (β ^ 2 * n))

/-- `L²` of the actual and integrability of the Gaussian box barrier values. -/
def LowerBoxIntegrability : Prop :=
  ∀ (d n : ℕ) (β γ f : ℝ), 1 ≤ d → 0 < β → 0 < γ → 0 < f → f < 1 →
    MemLp (phiWBox d n f β γ) 2 (stdGaussianSample d n) ∧
      Integrable (phiGBox d n f β γ) (designMeasure (MatE d) n)

theorem lower_value_tendsto {K Cm Cv n0 : ℝ} (hK : 0 < K) (hCm : 0 ≤ Cm)
    (hG : ∀ d : ℕ, GordonMinMaxStatement (MatE d)) (hmean : LowerKSMeanInput Cm n0)
    (hvar : LowerKSVarianceInput Cv n0) (hint : LowerBoxIntegrability) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ Tendsto (fun d => stdGaussianSample d (mMinus (fK K) d)
      {v | ¬ phiVal (features v) (betaL d) (lowerBox d (fK K d / 98) (2450 / fK K d)) ≤
        C1 * betaL d}) atTop (𝓝 0) := by
  refine ⟨1258 + Cm * (Real.sqrt 5 + 5), by positivity, ?_⟩
  have hmem := eventually_mMinus_mem (tendsto_fK K)
  have hlo : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 5 ≤ mMinus (fK K) d := hmem.mono fun _ h => h.1
  have hlim : Tendsto (fun d => ENNReal.ofReal (Cv * ((betaL d ^ 2)⁻¹ /
      ((mMinus (fK K) d : ℝ) * betaL d ^ 2)))) atTop (𝓝 0) := by
    have h1 := (tendsto_lower_comparison_failure (mMinus (fK K)) hlo).const_mul Cv
    rw [mul_zero] at h1
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rwa [ENNReal.ofReal_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hmem, eventually_ge_atTop 90000,
    eventually_fK_le K (show (0 : ℝ) < 1 / 2 by norm_num),
    (tendsto_natCast_mul_fK hK).eventually_ge_atTop 72, tendsto_betaL.eventually_le_const one_pos,
    (tendsto_mul_gammaL (mMinus (fK K)) hlo).eventually_ge_atTop n0,
    (tendsto_lower_anchor_failure (mMinus (fK K)) hlo).eventually_le_const
      (show (0 : ℝ) < 1 / 3 by norm_num),
    tendsto_lower_feature_ratio.eventually_le_const one_pos,
    eventually_exp_small (show (0 : ℝ) < K ^ 2 / 1024 by positivity)]
    with d hm hd9 hfh hfd hb1 hnγ hanc hfeat hexp
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hf := fK_pos hK hd1
  have hb := betaL_pos hd1
  have hn0 : (0 : ℝ) < mMinus (fK K) d := lt_of_lt_of_le (by positivity) hm.1
  have hn1 : 1 ≤ mMinus (fK K) d := by exact_mod_cast hn0
  have hγ : 0 < gammaL d := by rw [gammaL_eq]; have := logScale_pos d; positivity
  have hf1 : fK K d < 1 := by linarith
  have hε1 : (1 : ℝ) / mMinus (fK K) d < 1 := by
    rw [div_lt_one hn0]; nlinarith [hm.1]
  have hk : (mMinus (fK K) d : ℝ) ≤ (1 - fK K d) * muD d := by
    rw [Upper.muD_eq_center]; exact mMinus_le (by linarith)
  have hfit := fit_final_gordon_only (hG d) (k := mMinus (fK K) d) hd9 hf hf1.le
    (by rw [mul_comm]; exact hfd) hk
  obtain ⟨hL2, hintG⟩ := hint d (mMinus (fK K) d) (betaL d) (gammaL d) (fK K d) hd1 hb hγ hf hf1
  have key := lower_value_failure (d := d) (n := mMinus (fK K) d) (ε := 1 / mMinus (fK K) d)
    (h := betaL d) (Mt := 14 / betaL d) (by omega) (by omega) hf hf1 hb.le hγ.le
    (by positivity) hε1 hb (by positivity) (by positivity)
    (hmean d _ _ _ _ hd1 hn1 hb hb1 hγ hnγ hf hf1) (hvar d _ _ _ _ hd1 hn1 hb hb1 hγ hnγ hf hf1)
    hL2 hintG hfit
  have hT := lower_T_le hK hCm hd1 hm.1 hm.2 hb1 hanc hfeat hexp
  refine le_trans (measure_mono ?_) (key.trans (le_of_eq ?_))
  · intro v hv
    simp only [Set.mem_ofPred_eq, not_le] at hv ⊢
    exact lt_of_le_of_lt hT hv
  · congr 1
    field_simp

/-- **Lower side, round 4.** Remaining named hypotheses: Gordon's min–max statement, the KS mean
and variance bounds on the moving box, the box integrability side conditions, and KS
Propositions 3.1 (45), 3.3 (48), 3.4. KS Lemma 2.2 and the leave-one-out Hanson–Wright step are
proved. -/
theorem lower_tendsto_one_final2 {K Cm Cv n0 : ℝ} (hK : 0 < K) (hCm : 0 ≤ Cm)
    (hG : ∀ d : ℕ, GordonMinMaxStatement (MatE d)) (hmean : LowerKSMeanInput Cm n0)
    (hvar : LowerKSVarianceInput Cv n0) (hint : LowerBoxIntegrability)
    (hup : KSUpperHyp (mMinus (fK K))) (hsp : KSSparseHyp (mMinus (fK K)))
    (hlt : KSLightTailHyp (mMinus (fK K)))
    (n : ℕ → ℕ) (hn : ∀ᶠ d in atTop, (n d : ℝ) ≤ (1 - fK K d) * center d) :
    Tendsto (fun d => fitProb d (n d)) atTop (𝓝 1) := by
  refine tendsto_fitProb_one_of_eventually_le ?_ (hn.mono fun d hd => le_mMinus_of_le hd)
  refine lower_tendsto_one_of_value (β := betaL) (ε := lowerEpsK K)
    (a := fun d => fK K d / 98) (b := fun d => 2450 / fK K d)
    (lower_value_tendsto hK hCm hG hmean hvar hint) (looHansonWrightHyp_lowerK hK)
    (ksExactifierHyp_of_subLemmas (eventually_mMinus_pos K) ksDualityLemma hup hsp hlt) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, tendsto_betaL.eventually_le_const one_pos,
      eventually_fK_le K (show (0 : ℝ) < 1 by norm_num)] with d hd hb1 hf1
    have hb := betaL_pos hd
    have hf := fK_pos hK hd
    have hm : (0 : ℝ) ≤ mMinus (fK K) d := Nat.cast_nonneg _
    have hden : (0 : ℝ) < 4 * ((mMinus (fK K) d : ℝ) + 1) := by positivity
    refine ⟨hb, div_pos hb hden, ?_, ?_, by linarith, ?_⟩
    · rw [lowerEpsK, div_le_iff₀ hden]; nlinarith
    · rw [lowerEpsK, ← mul_div_assoc, div_le_one hden]; nlinarith
    · rw [le_div_iff₀ hf]; linarith
  · intro C A M hC hA hM
    exact lower_rate hK C A M hC hA hM

end EllipsoidFitting.TighterWindow
