import roadmap.critical_gram_frequency_fourths
import roadmap.critical_gram_truncation_error
import roadmap.critical_gram_common_event
import roadmap.critical_gram_clipped_center
import roadmap.critical_gram_calibrated_prices
import roadmap.critical_mixed_word_volume

/-! # The centered nonlinear Gram score on the upper Gaussian sample

Quadratic growth in the alternating fourth trace at each frequency controls
the original centered score, including the discarded complete words and
the finite backtrack. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof HorizontalJoin HorizontalTasks
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private score_weights_subpower from roadmap.critical_window_tasks
open private secondCostBound from roadmap.critical_remainder_word_mass

/-- A dimension-dependent fourth-trace multiplier is allowed throughout
the halving horizon, with the original clipping level and centering. -/
theorem centered_gram_word_volume_bound_varying {ε : ℝ} (he : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    (k : ℕ) {T : ℕ → ℝ} (hT : ∀ᶠ d : ℕ in atTop,16*T d≤(d:ℝ)^(ε/2))
    (fourth : let P := witness he hu
      ∀ᶠ d : ℕ in atTop,let f := retainedWith ε P.dualCoefficients P.size d
        ∀j, 1≤ j → j≤2^k*(2*(12*degree ε d+2)) →
          (∫v : Fin (P.samplePlus d) → Fin d → ℝ,
            let A := gramApproximation f (P.size d) (wordCostBudget ε d) j v
            ((A*A.transpose)^2).trace ∂gaussianSample d (P.samplePlus d)) ≤ T d*(j:ℝ)^2/d) :
    ∀ᶠ d : ℕ in atTop,let μ := gaussianSample d ((witness he hu).samplePlus d)
      let Q := dualGramScore he hu .nonlinear d
      let M := max (2*((d:ℝ)^(-ε/2))^k) ((1+20*(weightBound (degree ε d))^2)*(d:ℝ)^(-(1/2:ℝ)+ε/8))
      (∫v,min ((Q v-∫w,Q w ∂μ)^2) ((d:ℝ)^2) ∂μ) ≤ 2*(d:ℝ)^2*M^2+2*(16*(1+10*300000000):ℝ)^2+8 := by
  let P := witness he hu
  let B : ℝ := 2*(1+12*300000000)^2*(1+300000000)
  have fam : IsCalibratedHorizontalFamily he hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
  have lim := (tendsto_rpow_neg_atTop (by positivity : 0<ε/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [fourth,calibrated_gram_error_prices_varying he hu k hT (by dsimp only [B]; positivity : 0≤ B),
    calibrated_gram_horizon he hu k,nonlinear_gram_mean he hu hs,calibrated_backtrack_energy he hu hs fam,
    calibrated_backtrack_inputs he hu hs fam,calibrated_word_mass he hu hs fam,
    lim.eventually_le_const (by norm_num : (0:ℝ)<1/2)]
    with d hF price horizon mean back ⟨hd,hdm,hc,_,hV,_⟩ word hq μ Q M
  let f := retainedWith ε P.dualCoefficients P.size d
  let K := degree ε d
  let L := 2^k*(2*(12*K+2))
  let S := P.size d
  let W := wordCostBudget ε d
  let r := (d:ℝ)^(-(1/2:ℝ)+ε/8)
  let q := (d:ℝ)^(-ε/2)
  let A := gramApproximation (d:=d) (m:=P.samplePlus d) f S W
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hcal : (P.samplePlus d:ℝ)/(d:ℝ)^2=aspect d (P.samplePlus d)/2 := by unfold aspect; ring
  have hγ : 0≤ aspect d (P.samplePlus d) := by unfold aspect; positivity
  have mass : VerticalTailVariance.orderedMass (aspect d (P.samplePlus d)) f ≤ 1 := by
    simpa only [VerticalTailVariance.orderedMass,f,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hV
  have mono : Monotone W := by
    intro i j h
    unfold W wordCostBudget
    dsimp only [secondCostBound]
    gcongr
  obtain ⟨G,hG,bad,good⟩ := common_collision_event μ (L:=L) (randomCollisionPart f) (selectedMode f S W)
    (r:=3/(d:ℝ)^12) (by positivity : 0≤8/(d:ℝ)^15) (by
      intro j hj
      obtain ⟨n,hn⟩ : ∃n,j=n+2 := ⟨j-2,by have := (Finset.mem_Icc.mp hj).1; omega⟩
      rw [hn]
      exact random_tail_word_volume_failure hd hdm hγ hcal f (retained_support_proper _ _ _ _ hc) mass
        (retained_support_cost _ _ _ _) W mono word)
  have score := clipped_gram_of_frequency_fourths (K:=K) hd f (μ:=μ.restrict G) Measure.restrict_le_self k
    (Real.rpow_pos_of_pos hd0 _ : 0< r) (Real.rpow_nonneg hd0.le _ : 0≤ q)
    (by simpa only [q,neg_div,Function.comp_apply] using hq)
    horizon.1 (fun j hj _ => retained_level_energy_le hd hγ hcal.le (P.dualCoefficients d) K
      (12*K+2) S hc hV j hj) A (gramApproximation_poly f S W) (by
      intro j hj hl
      exact (mul_le_mul_of_nonneg_left (hF j hj hl) hd0.le).trans (price j hj hl).1) (by
      intro j hj hl
      exact (gramApproximation_error hd (hd.trans_le hdm) hj f W G hG (by positivity : 0≤3/(d:ℝ)^12)
        (fun v hv hj' => good v hv j (Finset.mem_Icc.mpr ⟨hj',hl⟩)) (back j hj)).trans (price j hj hl).2)
  have hpow := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/4:ℝ)≤1)
  rw [Real.rpow_one] at hpow
  have hL : (L:ℝ)≤ d := horizon.2.trans hpow
  have bnd : (d:ℝ)^2*μ.real Gᶜ≤8 := by
    apply (mul_le_mul_of_nonneg_left (bad.trans (mul_le_mul_of_nonneg_right hL (by positivity))) (sq_nonneg _)).trans
    rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [pow_le_pow_right₀ hd1 (by decide : 3≤15)]
  have hmean := pow_le_pow_left₀ (abs_nonneg _) mean 2
  rw [sq_abs] at hmean
  apply (centered_clipped_of_event (μ:=μ) (Q:=Q) (score_poly f K .nonlinear).continuous.measurable G hG (d:ℝ)).trans
  change (∫v in G,min ((Q v)^2) ((d:ℝ)^2) ∂μ) ≤ (d:ℝ)^2*M^2 at score
  change (∫v,Q v ∂μ)^2 ≤ _ at hmean
  linarith only [score,hmean,bnd]

/-- The price of centering and returning from the common event is bounded
uniformly in the dimension. The degree enters only through the logarithmic
activation weight. -/
theorem centered_gram_word_volume_bound {ε : ℝ} (he : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    (k : ℕ) {T : ℝ} (hT : 0≤ T)
    (fourth : let P := witness he hu
      ∀ᶠ d : ℕ in atTop,let f := retainedWith ε P.dualCoefficients P.size d
        ∀j, 1≤ j → j≤2^k*(2*(12*degree ε d+2)) →
          (∫v : Fin (P.samplePlus d) → Fin d → ℝ,
            let A := gramApproximation f (P.size d) (wordCostBudget ε d) j v
            ((A*A.transpose)^2).trace ∂gaussianSample d (P.samplePlus d)) ≤ T*(j:ℝ)^2/d) :
    ∀ᶠ d : ℕ in atTop,let μ := gaussianSample d ((witness he hu).samplePlus d)
      let Q := dualGramScore he hu .nonlinear d
      let M := max (2*((d:ℝ)^(-ε/2))^k) ((1+20*(weightBound (degree ε d))^2)*(d:ℝ)^(-(1/2:ℝ)+ε/8))
      (∫v,min ((Q v-∫w,Q w ∂μ)^2) ((d:ℝ)^2) ∂μ) ≤ 2*(d:ℝ)^2*M^2+2*(16*(1+10*300000000):ℝ)^2+8 := by
  apply centered_gram_word_volume_bound_varying he hu hs k (T:=fun _ => T) _ fourth
  exact ((tendsto_rpow_atTop (by positivity : 0<ε/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (16*T)

end EllipsoidFitting.Roadmap.CriticalGram
