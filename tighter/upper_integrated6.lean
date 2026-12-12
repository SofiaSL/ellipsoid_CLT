import tighter.ks_mean_bound
import tighter.small_ball_assembly

/-!
# Upper side, integration round 5 (worker A02): A07's small ball discharged

`upper_tendsto_zero_integrated6`: hypotheses Gordon escape and the KS mean bound only
(threshold `T = log d`, `c = 1/3840`, failure `≤ 4√240 (2/√n + 400(√5+5)/√(log d)) → 0`).
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.Upper

open EllipsoidFitting

/-- **Upper window, integration round 5.** For `K > K₀ = upperK0 Cm 1`, eventually
`(1 + f_K(d)) μ_d ≤ m(d)` implies `fitProb → 0`, given only Gordon escape and the KS mean bound
(small ball discharged by A07's `ksRidgeSmallBall_wArr`). -/
theorem upper_tendsto_zero_integrated6 {Cm n0 : ℝ} (hCm : 0 ≤ Cm)
    (hG : ∀ d : ℕ, GordonEscapeStatement (MatE d))
    (hmean : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      KSMeanBound (gaussianSample d n) (designMeasure (MatE d) n) (traceDomain d)
        logDetBarrier β γ (fun v => wArr v) (fun X => featG (d := d) X)
        (Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n))) :
    0 < upperK0 Cm 1 ∧ ∀ K : ℝ, upperK0 Cm 1 < K → ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (1 + fK K d) * center d ≤ m d) →
        Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  refine ⟨Real.sqrt_pos.2 (by have := Real.sqrt_nonneg 5; positivity), fun K hK m hm => ?_⟩
  have hK0 : 0 ≤ upperK0 Cm 1 := Real.sqrt_nonneg _
  have hKpos : 0 < K := lt_of_le_of_lt hK0 hK
  have hK2 : 196 * (1 + 4 + Cm * (Real.sqrt 5 + 5)) < K ^ 2 := (Real.sqrt_lt' hKpos).1 hK
  have hexp := (tendsto_exp_neg_fK_sq (K := K) (c := 1 / 392) hKpos.ne' (by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hmem := eventually_mPlus_mem (tendsto_fK K)
  set pd : ℕ → ℝ := fun d => devRate (mPlus (fK K) d) d (d / Real.sqrt (1 * Real.log d)) /
    (1 / (4 * Real.sqrt 240))
  have hev : ∀ᶠ d : ℕ in atTop, fitProb d (mPlus (fK K) d) ≤ ENNReal.ofReal (pd d) +
      ENNReal.ofReal (3 / ((mPlus (fK K) d : ℝ) * hU d) +
        2280 * ((betaU d ^ 2)⁻¹ / ((mPlus (fK K) d : ℝ) * hU d ^ 2))) := by
    filter_upwards [hmem, eventually_fK_lt_half K,
      (tendsto_natCast_mul_fK hKpos).eventually_ge_atTop 252,
      (tendsto_mul_gammaU (mPlus (fK K)) (hmem.mono fun d hd => hd.1)).eventually_ge_atTop n0,
      hexp, eventually_ge_atTop 5] with d hmd hhalf hfd hng he hdge
    have hd5 : 5 ≤ d := hdge
    have hd1 : 1 ≤ d := by omega
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hγ : 0 < gammaU d := by
      unfold gammaU upperGamma; exact div_pos (upperBeta_pos hd0 (logScale_pos d)) hd0
    have hn0 : (0 : ℝ) < mPlus (fK K) d := lt_of_lt_of_le (by positivity) hmd.1
    have hn1 : 1 ≤ mPlus (fK K) d := by exact_mod_cast hn0
    have hfd2 : 252 ≤ fK K d * (d : ℝ) ^ 2 := by
      have h1 : (d : ℝ) * fK K d ≤ fK K d * (d : ℝ) ^ 2 := by
        have := fK_pos hKpos hd1
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        nlinarith
      linarith
    have he' : Real.exp (-(fK K d ^ 2 * (d : ℝ) ^ 2 / 392)) < 1 / 2 := by
      have : -(fK K d ^ 2 * (d : ℝ) ^ 2 / 392) = -(1 / 392 * fK K d ^ 2 * (d : ℝ) ^ 2) := by ring
      rw [this]; exact he
    have hβ := betaU_pos hd1
    have hβ1 := betaU_le_one hd1
    have hlog : 0 < 1 * Real.log d := by
      rw [one_mul]; exact Real.log_pos (by exact_mod_cast (show 1 < d by omega))
    have hsb := ksRidgeSmallBall_wArr (d := d) (n := mPlus (fK K) d) (by omega) (by omega) hlog
    exact upper_fixed_integrated_p (Cv := 2280) (by norm_num) one_pos (by norm_num : (0 : ℝ) < 1 / 3840)
      hd5 hmd.1 hmd.2 hβ hβ1 hγ (hU_pos hd1)
      (gammaU_mul hd1) (betaU_mul_logScale d) (mean_term_le hd1 hCm hmd.1) (fK_pos hKpos hd1)
      hhalf.le hfd2 (le_mPlus (f := fK K) (d := d))
      (mPlus_lt (f := fK K) (d := d) (by linarith [fK_pos hKpos hd1])).le he'
      (slack_sq K hd0 (logScale_pos d)) hK2 (hG d) (gaussWidth_psdSphere_le (by omega))
      (hmean d _ _ _ hd1 hn1 hβ hβ1 hγ hng)
      (ksVarianceW_wArr (by omega) (by omega) hβ hβ1 hγ.le)
      (memLp_barrierPhi_wArr (by omega) hβ.le hγ.le)
      (integrable_barrierPhi_featG (by omega) hβ.le hγ.le) hsb
  have hlo := hmem.mono fun d hd => hd.1
  have t2 := (tendsto_upper_anchor_failure (mPlus (fK K)) hlo).const_mul 3
  have t3 := (tendsto_upper_comparison_failure (mPlus (fK K)) hlo).const_mul 2280
  have hB : Tendsto (fun d => ENNReal.ofReal (pd d) +
      ENNReal.ofReal (3 / ((mPlus (fK K) d : ℝ) * hU d) +
        2280 * ((betaU d ^ 2)⁻¹ / ((mPlus (fK K) d : ℝ) * hU d ^ 2)))) atTop (𝓝 0) := by
    have a1 : Tendsto (fun d => ENNReal.ofReal (pd d)) atTop (𝓝 0) := by
      have hn_top : Tendsto (fun d => (mPlus (fK K) d : ℝ)) atTop atTop := by
        refine tendsto_atTop_mono' atTop (hmem.mono fun d hd => hd.1) ?_
        exact ((tendsto_pow_atTop (two_ne_zero)).comp tendsto_natCast_atTop_atTop).atTop_div_const
          (by norm_num)
      have hlog_top : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have u1 : Tendsto (fun d => 2 / Real.sqrt (mPlus (fK K) d : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hn_top)
      have u2 : Tendsto (fun d : ℕ => 400 * (Real.sqrt 5 + 5) / Real.sqrt (1 * Real.log d)) atTop
          (𝓝 0) := by
        simp only [one_mul]
        exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlog_top)
      have u := (u1.add u2).const_mul (4 * Real.sqrt 240)
      simp only [add_zero, mul_zero] at u
      rw [← ENNReal.ofReal_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (ENNReal.tendsto_ofReal u) (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [hmem, eventually_ge_atTop 2] with d hmd hd2
      apply ENNReal.ofReal_le_ofReal
      have hd0 : 0 < d := by omega
      have hlog : 0 < 1 * Real.log d := by
        rw [one_mul]; exact Real.log_pos (by exact_mod_cast (show 1 < d by omega))
      have h := devRate_le (n := mPlus (fK K) d) hd0 hmd.1 hlog
      simp only [pd]
      rw [div_div_eq_mul_div, div_one, mul_comm]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have a2 : Tendsto (fun d => ENNReal.ofReal (3 / ((mPlus (fK K) d : ℝ) * hU d) +
        2280 * ((betaU d ^ 2)⁻¹ / ((mPlus (fK K) d : ℝ) * hU d ^ 2)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      apply ENNReal.tendsto_ofReal
      have := t2.add t3
      simp only [mul_zero, add_zero] at this
      refine this.congr fun d => ?_
      ring
    simpa using a1.add a2
  have h0 : Tendsto (fun d => fitProb d (mPlus (fK K) d)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (Eventually.of_forall fun _ => zero_le) hev
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm] with d hd
  exact fitProb_antitone d (mPlus_le_of_le hd)

end EllipsoidFitting.TighterWindow.Upper
