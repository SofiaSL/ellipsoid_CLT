import tighter.upper_integrated2
import tighter.comparison_variance
import tighter.small_ball

/-!
# Upper side, integration round 3 (worker A02): variance and small ball wired in

* `ksVarianceW_wArr`: A06's `variance_barrierPhi_std_le` (KS (26), proved) transported to the
  repository sample: `Var Φ_W ≤ 2280/(β² n)` for `0 < β ≤ 1`.
* Small ball: A07's `ksRidgeSmallBall_wArr_of_deviation` reduces `KSRidgeSmallBall` (constant
  `1/3840`) to `SmallBallDeviation` with an arbitrary failure probability `p_d`; the upper theorem
  is stated for any `p_d → 0`.

Main result `upper_tendsto_zero_integrated4`. Remaining hypotheses: Gordon escape,
`KSMeanBound`, `SmallBallDeviation` with failure probability `p_d → 0`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.Upper

open EllipsoidFitting

variable {d n : ℕ}

theorem ksVarianceW_wArr (hd : 0 < d) (hn : 0 < n) {β γ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hγ : 0 ≤ γ) :
    KSVarianceW (gaussianSample d n) (traceDomain d) logDetBarrier β γ (fun v => wArr v)
      (2280 / (β ^ 2 * n)) := by
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
  have hv := variance_barrierPhi_std_le (n := n) hd hn hβ hγ
  unfold KSVarianceW at hv ⊢
  set Φ : (Fin n → Fin d → ℝ) → ℝ := fun g => barrierPhi (traceDomain d) TighterWindow.frobPair
    frobRidge logDetBarrier (fun i => quadFeature (g i)) β γ
  have hΦ : Measurable Φ := measurable_barrierPhi_std β γ hβ.le hγ
  have heq : (fun v : Fin n → Fin d → ℝ => barrierPhi (traceDomain d) TighterWindow.frobPair
      frobRidge logDetBarrier (wArr v) β γ) = Φ ∘ sampleSmul (Real.sqrt d) := rfl
  rw [heq, gaussianSample_eq_map_smul, variance_map
    (hΦ.comp (measurable_sampleSmul _)).aemeasurable (measurable_sampleSmul _).aemeasurable]
  have : (Φ ∘ sampleSmul (Real.sqrt d)) ∘ sampleSmul (Real.sqrt d)⁻¹ = Φ := by
    funext g
    show Φ (sampleSmul _ (sampleSmul _ g)) = Φ g
    congr 1
    funext i
    simp only [sampleSmul, smul_smul, mul_inv_cancel₀ hs, one_smul]
  rw [this]
  refine hv.trans ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : β ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_pos hn' (pow_pos hβ 2)]

/-- **Upper window, integration round 3.** For `K > K₀ = upperK0 Cm A`, eventually
`(1 + f_K(d)) μ_d ≤ m(d)` implies `fitProb → 0`, given Gordon escape, the KS mean bound, and the
small-ball deviation event at threshold `A log d` with failure probability `p_d → 0`. -/
theorem upper_tendsto_zero_integrated4 {Cm n0 A : ℝ} {dR : ℕ} (hCm : 0 ≤ Cm) (hA : 0 < A)
    (hG : ∀ d : ℕ, GordonEscapeStatement (MatE d))
    (hmean : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      KSMeanBound (gaussianSample d n) (designMeasure (MatE d) n) (traceDomain d)
        logDetBarrier β γ (fun v => wArr v) (fun X => featG (d := d) X)
        (Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n)))
    {pd : ℕ → ℝ} (hpd : Tendsto pd atTop (𝓝 0))
    (hdev : ∀ d n : ℕ, dR ≤ d → (d : ℝ) ^ 2 / 5 ≤ n → (n : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10 →
      SmallBallDeviation (gaussianSample d n) (psdTraceSet d) (fun v i => Real.sqrt d • v i)
        (1 / (4 * Real.sqrt 240)) (A * Real.log d) (ENNReal.ofReal (pd d))) :
    0 < upperK0 Cm A ∧ ∀ K : ℝ, upperK0 Cm A < K → ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (1 + fK K d) * center d ≤ m d) →
        Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  refine ⟨Real.sqrt_pos.2 (by have := Real.sqrt_nonneg 5; positivity), fun K hK m hm => ?_⟩
  have hK0 : 0 ≤ upperK0 Cm A := Real.sqrt_nonneg _
  have hKpos : 0 < K := lt_of_le_of_lt hK0 hK
  have hK2 : 196 * (A + 4 + Cm * (Real.sqrt 5 + 5)) < K ^ 2 := (Real.sqrt_lt' hKpos).1 hK
  have hexp := (tendsto_exp_neg_fK_sq (K := K) (c := 1 / 392) hKpos.ne' (by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hmem := eventually_mPlus_mem (tendsto_fK K)
  have hev : ∀ᶠ d : ℕ in atTop, fitProb d (mPlus (fK K) d) ≤ ENNReal.ofReal (pd d) +
      ENNReal.ofReal (3 / ((mPlus (fK K) d : ℝ) * hU d) +
        2280 * ((betaU d ^ 2)⁻¹ / ((mPlus (fK K) d : ℝ) * hU d ^ 2))) := by
    filter_upwards [hmem, eventually_fK_lt_half K,
      (tendsto_natCast_mul_fK hKpos).eventually_ge_atTop 252,
      (tendsto_mul_gammaU (mPlus (fK K)) (hmem.mono fun d hd => hd.1)).eventually_ge_atTop n0,
      hexp, eventually_ge_atTop (max 5 dR)] with d hmd hhalf hfd hng he hdge
    have hd5 : 5 ≤ d := le_trans (le_max_left _ _) hdge
    have hdR : dR ≤ d := le_trans (le_max_right _ _) hdge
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
    have hsb := ksRidgeSmallBall_wArr_of_deviation (n := mPlus (fK K) d) (by omega) (by omega)
      (hdev d _ hdR hmd.1 hmd.2)
    exact upper_fixed_integrated_p (Cv := 2280) (by norm_num) hA (by norm_num : (0 : ℝ) < 1 / 3840)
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
      rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal hpd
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
