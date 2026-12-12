import tighter.stretch_main_lemma
import tighter.stretch_gauss_law
import tighter.gaussian_unconditional
import tighter.lower_value
import tighter.lower_generic_domain
import tighter.lower_hw
import tighter.exact_sparse
import tighter.lower_duality

/-!
# Discharging the `d^(-1/8)` Gaussian, leave-one-out and exactifier hypotheses (worker A08)

* `hGapNear_holds : HGapNear`, from the coordinator's `gap_final_unconditional`.
* `gaussMeanBoxHyp_holds : GaussMeanBoxHyp 1252`, from A04's `fit_final_unconditional` and A03's
  box lemmas (`barrierPhi_box_le`, `ridgePhi_box_le_of_fit`, `ridgePhi_box_le_anchor`,
  `anchor_moments`).
* `looHansonWrightUniform_holds : LOOHansonWrightUniform`, from A03's `looChaos_failure_le`.
* `exactifierUniform_of_KS`: `ExactifierUniform` from uniform-in-`m` versions of A03/A06's KS
  Section 3 inputs (`UpperGood`, `KS44Good`, `LightTailGood`), via A03's `exactifierBound_of_good`,
  A06's `sparseGood_of_ks44Good` and the proved `ksDualityLemma`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.Stretch

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Upper

variable {d n : ℕ}

/-! ### The two Frobenius pairings agree on symmetric rows -/

theorem upperPair_eq {Z : SqMat d} (hZ : Zᵀ = Z) (R : SqMat d) :
    Upper.frobPair d Z R = TighterWindow.frobPair Z R := by
  rw [Upper.frobPair_apply, TighterWindow.frobPair_apply]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := congrFun (congrFun hZ i) j
  simp only [Matrix.transpose_apply] at this
  rw [← this]

theorem ridgeFrob_eq_frobRidge (R : SqMat d) : ridgeFrob d R = frobRidge R := rfl

theorem objF_pair_eq {Z : Fin n → SqMat d} (hZ : ∀ i, (Z i)ᵀ = Z i) :
    objF (Upper.frobPair d) (ridgeFrob d) Z = objF TighterWindow.frobPair frobRidge Z := by
  funext β θ b
  unfold objF
  rw [ridgeFrob_eq_frobRidge]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [upperPair_eq (hZ i)]

theorem barrierPhi_pair_eq {Z : Fin n → SqMat d} (hZ : ∀ i, (Z i)ᵀ = Z i) (D : Set (SqMat d))
    (B : SqMat d → ℝ) (β γ : ℝ) :
    barrierPhi D (Upper.frobPair d) (ridgeFrob d) B Z β γ =
      barrierPhi D TighterWindow.frobPair frobRidge B Z β γ := by
  unfold barrierPhi; rw [objF_pair_eq hZ]

theorem ridgePhi_pair_eq {Z : Fin n → SqMat d} (hZ : ∀ i, (Z i)ᵀ = Z i) (D : Set (SqMat d))
    (β : ℝ) :
    ridgePhi D (Upper.frobPair d) (ridgeFrob d) Z β = ridgePhi D TighterWindow.frobPair frobRidge Z β := by
  unfold ridgePhi; rw [objF_pair_eq hZ]

theorem featG_transpose (X : Fin n → MatE d) (i : Fin n) : (featG X i)ᵀ = featG X i := by
  unfold featG symPart
  rw [transpose_smul, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-! ### GAP_G at the endpoint, unconditionally -/

/-- **`HGapNear` holds** (from `gap_final_unconditional`). -/
theorem hGapNear_holds : HGapNear := by
  intro d n f hd hf hf1 hfd hlo hhi
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hc0 : (0 : ℝ) < (1 + f) * center d := by unfold center; positivity
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hc0 hlo
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hmu : muD (d : ℝ) = center d := rfl
  have h := gap_final_unconditional (d := d) (k := k) (f := f) (β := 0) le_rfl hd hf hf1 hfd
    (by rw [hmu]; exact_mod_cast hlo) (by rw [hmu]; exact_mod_cast hhi)
  rw [frobGaussSample_eq_refFeatureSample, refFeatureSample]
  set good := {G : Fin (k + 1) → SqMat d | f ^ 2 / 98 ≤ Phi0 G}
  set bad := {X : Fin (k + 1) → MatE d |
    ridgePhi (traceDomain d) TighterWindow.frobPair frobRidge (featG X) 0 < f ^ 2 / 98}
  have hpre : (fun X => featG X) ⁻¹' good = badᶜ := by
    ext X
    simp only [good, bad, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    unfold Phi0
    rw [ridgePhi_pair_eq (featG_transpose X)]
  have h1 : designMeasure (MatE d) (k + 1) badᶜ ≤
      (designMeasure (MatE d) (k + 1)).map (fun X => featG X) good := by
    rw [← hpre]; exact Measure.le_map_apply (measurable_featG d (k + 1)).aemeasurable good
  have h2 : 1 - ENNReal.ofReal (Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392))) ≤
      designMeasure (MatE d) (k + 1) badᶜ := by
    have hU : (1 : ℝ≥0∞) ≤ designMeasure (MatE d) (k + 1) bad +
        designMeasure (MatE d) (k + 1) badᶜ := by
      rw [← measure_univ (μ := designMeasure (MatE d) (k + 1)), ← Set.union_compl_self bad]
      exact measure_union_le _ _
    calc 1 - ENNReal.ofReal (Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392)))
        ≤ 1 - designMeasure (MatE d) (k + 1) bad := tsub_le_tsub_left h _
      _ ≤ designMeasure (MatE d) (k + 1) badᶜ := by
          rw [tsub_le_iff_left]; exact hU
  exact h2.trans h1

/-! ### Step S1: the Gaussian box mean (A03's computation, generic in the parameters) -/

theorem gaussBox_mean_le {f β γ ε Mt p : ℝ} (hd : 0 < d) (hn : 0 < n) (hf : 0 < f) (hf1 : f < 1)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hε0 : 0 < ε) (hε1 : ε < 1) (hMt : 0 < Mt) (hp : 0 ≤ p)
    (hintG : Integrable (phiGBox d n f β γ) (designMeasure (MatE d) n))
    (hfit : designMeasure (MatE d) n {X | ¬ HasWellConditionedFit d f X} ≤ ENNReal.ofReal p) :
    ∫ X, phiGBox d n f β γ X ∂designMeasure (MatE d) n ≤
      1250 * β + (6 + 8 * β ^ 2) / Mt + Mt * p + ε * (1 + 2 * β) +
        γ * (2 * d) * Real.log (1 / ε) := by
  set ν := designMeasure (MatE d) n
  set FG : (Fin n → MatE d) → ℝ := fun X => objF TighterWindow.frobPair frobRidge (featG X) β 1 0
  obtain ⟨hFi, hFE, hF2i, hF2E⟩ := anchor_moments (n := n) hd hn β
  set c0 := γ * (2 * d) * Real.log (1 / ε)
  set S := toMeasurable ν {X | ¬ HasWellConditionedFit d f X}
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  have hSν : ν S ≤ ENNReal.ofReal p := by rw [measure_toMeasurable]; exact hfit
  have hSr : (ν S).toReal ≤ p := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSν
    rwa [ENNReal.toReal_ofReal hp] at this
  have hpt : ∀ X, phiGBox d n f β γ X ≤
      1250 * β + FG X ^ 2 / Mt + Mt * S.indicator (fun _ => (1 : ℝ)) X + ε * FG X + c0 := by
    intro X
    have h1 := barrierPhi_box_le (featG X) hd hf hf1 hβ hγ hε0 hε1
    have hsq : 0 ≤ FG X ^ 2 / Mt := div_nonneg (sq_nonneg _) hMt.le
    have hFnn : 0 ≤ FG X := objF_nonneg hβ frobRidge_nonneg _ _
    by_cases hX : X ∈ S
    · have h2 := ridgePhi_box_le_anchor (featG X) hf hf1 hβ
      have hamgm : FG X ≤ FG X ^ 2 / Mt + Mt := by
        rw [div_add' _ _ _ hMt.ne', le_div_iff₀ hMt]; nlinarith [sq_nonneg (FG X - Mt)]
      rw [Set.indicator_of_mem hX]
      unfold phiGBox
      simp only [FG] at *
      nlinarith
    · have hfit' : HasWellConditionedFit d f X := by
        by_contra hc; exact hX (subset_toMeasurable _ _ hc)
      have h2 := ridgePhi_box_le_of_fit X hd hf hβ hfit'
      rw [Set.indicator_of_notMem hX]
      unfold phiGBox
      simp only [FG] at *
      nlinarith
  have i1 : Integrable (fun X => 1250 * β + FG X ^ 2 / Mt) ν :=
    (integrable_const _).add (hF2i.div_const _)
  have i2 : Integrable (fun X => Mt * S.indicator (fun _ => (1 : ℝ)) X) ν :=
    ((integrable_const (1 : ℝ)).indicator hSm).const_mul _
  have i3 : Integrable (fun X => ε * FG X) ν := hFi.const_mul _
  have i12 : Integrable (fun X => 1250 * β + FG X ^ 2 / Mt +
      Mt * S.indicator (fun _ => (1 : ℝ)) X) ν := i1.add i2
  have i123 : Integrable (fun X => 1250 * β + FG X ^ 2 / Mt +
      Mt * S.indicator (fun _ => (1 : ℝ)) X + ε * FG X) ν := i12.add i3
  have hint : Integrable (fun X => 1250 * β + FG X ^ 2 / Mt +
      Mt * S.indicator (fun _ => (1 : ℝ)) X + ε * FG X + c0) ν := i123.add (integrable_const _)
  have i0 : Integrable (fun X => FG X ^ 2 / Mt) ν := hF2i.div_const _
  have hcomp : ∫ X, (1250 * β + FG X ^ 2 / Mt + Mt * S.indicator (fun _ => (1 : ℝ)) X +
      ε * FG X + c0) ∂ν =
      1250 * β + (∫ X, FG X ^ 2 ∂ν) / Mt + Mt * (ν S).toReal + ε * (∫ X, FG X ∂ν) + c0 := by
    rw [integral_add i123 (integrable_const _), integral_add i12 i3,
      integral_add i1 i2, integral_add (integrable_const _) i0,
      integral_const_mul, integral_const_mul, integral_div, integral_indicator hSm,
      integral_const, integral_const, integral_const]
    simp [Measure.real]
    exact integral_const_mul _ _
  refine (integral_mono hintG hint hpt).trans ?_
  rw [hcomp]
  have e1 : (∫ X, FG X ^ 2 ∂ν) / Mt ≤ (6 + 8 * β ^ 2) / Mt :=
    div_le_div_of_nonneg_right hF2E hMt.le
  have e2 : Mt * (ν S).toReal ≤ Mt * p := mul_le_mul_of_nonneg_left hSr hMt.le
  have e3 : ε * (∫ X, FG X ∂ν) = ε * (1 + 2 * β) := by rw [hFE]
  linarith

theorem exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) hx, one_mul, one_mul]
  linarith [Real.add_one_le_exp x]

/-- The scalar side of Step S1 at `β = d^(-1/4)`, `f = K d^(-1/8)`, `d ≥ 90000`. -/
theorem stepS1_scalar {K : ℝ} (hK1 : 1 ≤ K) {d n : ℕ} (hd : 90000 ≤ d) (hn : 1 ≤ n) {γ : ℝ}
    (_hγ : 0 ≤ γ) :
    1250 * betaS d + (6 + 8 * betaS d ^ 2) / (14 / betaS d) +
        14 / betaS d * (2 * Real.exp (-(fS K d ^ 2 * (d : ℝ) ^ 2 / 1024))) +
        1 / (n : ℝ) * (1 + 2 * betaS d) + γ * (2 * d) * Real.log (1 / (1 / (n : ℝ))) ≤
      1252 * betaS d + 3 / n + γ * (2 * d * Real.log n) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdr : (90000 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ := betaS_pos hd1
  have hβ1 := betaS_le_one hd1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have t1 : (6 + 8 * betaS d ^ 2) / (14 / betaS d) ≤ betaS d := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]; nlinarith
  -- the Gordon tail term
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hsd2 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
  have hb2 := betaS_sq_mul_sqrt hd1
  set x := fS K d ^ 2 * (d : ℝ) ^ 2 / 1024
  have hx : x = K ^ 2 * (d : ℝ) ^ (7 / 4 : ℝ) / 1024 := by simp only [x]; rw [fS_sq_mul_sq K hd1]
  have h74 : (d : ℝ) * Real.sqrt d ≤ (d : ℝ) ^ (7 / 4 : ℝ) := by
    have e : (d : ℝ) * Real.sqrt d = (d : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd0,
        Real.rpow_one]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd1) (by norm_num)
  have hx1 : 28 * Real.sqrt d ≤ x := by
    rw [hx]
    have hK2 : 1 ≤ K ^ 2 := by nlinarith
    have : 28 * 1024 * Real.sqrt d ≤ (d : ℝ) * Real.sqrt d :=
      mul_le_mul_of_nonneg_right (by linarith) hsd.le
    have h2 : (d : ℝ) ^ (7 / 4 : ℝ) ≤ K ^ 2 * (d : ℝ) ^ (7 / 4 : ℝ) := by
      have : 0 ≤ (d : ℝ) ^ (7 / 4 : ℝ) := by positivity
      nlinarith
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have he := exp_neg_le_inv hx0
  have t2 : 14 / betaS d * (2 * Real.exp (-x)) ≤ betaS d := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ]
    have h1 : 28 * Real.exp (-x) ≤ 28 / x := by
      calc 28 * Real.exp (-x) ≤ 28 * (1 / x) :=
            mul_le_mul_of_nonneg_left he (by norm_num)
        _ = 28 / x := by ring
    have h2 : 28 / x ≤ 1 / Real.sqrt d := by
      rw [div_le_div_iff₀ hx0 hsd]; linarith
    have h3 : 1 / Real.sqrt d = betaS d ^ 2 := by
      rw [eq_comm, eq_div_iff hsd.ne']; exact hb2
    nlinarith
  have t3 : 1 / (n : ℝ) * (1 + 2 * betaS d) ≤ 3 / n := by
    rw [one_div_mul_eq_div, div_le_div_iff_of_pos_right hn0]; linarith
  rw [one_div_one_div]
  have t4 : γ * (2 * d) * Real.log n = γ * (2 * d * Real.log n) := by ring
  linarith

/-- **`GaussMeanBoxHyp` holds** with `C_G = 1252`. -/
theorem gaussMeanBoxHyp_holds : GaussMeanBoxHyp 1252 := by
  intro K hK1
  have hKpos : 0 < K := by linarith
  filter_upwards [eventually_ge_atTop 90000,
    (tendsto_fS K).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with d hd hfh
  intro n hn8 hnc γ hγ hint
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdr : (90000 : ℝ) ≤ d := by exact_mod_cast hd
  have hf0 := fS_pos hKpos hd1
  have hf1 : fS K d < 1 := by linarith
  have hβ := betaS_pos hd1
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn8
  have hn : 0 < n := by exact_mod_cast hn0
  -- FIT_G
  have h72 : 72 ≤ fS K d * d := by
    have e : fS K d * d = K * (d : ℝ) ^ (7 / 8 : ℝ) := by
      unfold fS
      rw [mul_assoc, show (d : ℝ) ^ (-(1 / 8 : ℝ)) * d = (d : ℝ) ^ (-(1 / 8 : ℝ)) * (d : ℝ) ^ (1 : ℝ)
        by rw [Real.rpow_one], ← Real.rpow_add hd0]
      norm_num
    rw [e]
    have h1 : Real.sqrt d ≤ (d : ℝ) ^ (7 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd1) (by norm_num)
    have h2 : 300 ≤ Real.sqrt d := by rw [Real.le_sqrt (by norm_num) hd0.le]; linarith
    have : 0 ≤ (d : ℝ) ^ (7 / 8 : ℝ) := by positivity
    nlinarith
  have hfit := fit_final_unconditional (d := d) (k := n) hd hf0 hf1.le h72 hnc
  -- box facts
  have ha : fS K d / 98 < 1 := by linarith
  have hb : 1 < 2450 / fS K d := by rw [lt_div_iff₀ hf0]; linarith
  have hintG : Integrable (phiGBox d n (fS K d) (betaS d) γ) (designMeasure (MatE d) n) :=
    integrable_phiGGen (n := n) _ _ (by omega) (one_mem_boxDomain ha hb) continuousOn_boxBarrier
      (fun θ hθ => boxBarrier_nonneg ha hb hθ) (boxBarrier_one ha hb) hβ.le hγ.le
  have hm := gaussBox_mean_le (d := d) (n := n) (ε := 1 / n) (Mt := 14 / betaS d)
    (p := 2 * Real.exp (-(fS K d ^ 2 * (d : ℝ) ^ 2 / 1024))) (by omega) hn hf0 hf1 hβ.le hγ.le
    (by positivity) (by rw [div_lt_one hn0]; nlinarith) (by positivity) (by positivity) hintG hfit
  have hconv : ∫ G, phiDB (boxDomain d (fS K d / 98) (2450 / fS K d))
      (boxBarrier (fS K d / 98) (2450 / fS K d)) G (betaS d) γ ∂frobGaussSample d n =
      ∫ X, phiGBox d n (fS K d) (betaS d) γ X ∂designMeasure (MatE d) n := by
    rw [frobGaussSample_eq_refFeatureSample, refFeatureSample] at hint ⊢
    rw [integral_map (measurable_featG d n).aemeasurable hint.1]
    congr 1; funext X
    unfold phiDB phiGBox
    exact barrierPhi_pair_eq (featG_transpose X) _ _ _ _
  rw [hconv]
  exact hm.trans (stepS1_scalar hK1 hd hn hγ.le)

/-! ### LOO_RESIDUAL (L3) on the box, uniformly in `K` (A03's argument at the new parameters) -/

theorem eventually_sqrt_logScale_le_fS {K : ℝ} (hK1 : 1 ≤ K) :
    ∀ᶠ d : ℕ in atTop, Real.sqrt (logScale d) ≤ fS K d * Real.sqrt d := by
  filter_upwards [eventually_logScale_rpow_le (a := 3 / 4) (by norm_num) 1, eventually_ge_atTop 1]
    with d hd hd1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  rw [Real.rpow_one] at hd
  have e : fS K d * Real.sqrt d = K * (d : ℝ) ^ (3 / 8 : ℝ) := by
    unfold fS
    rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hd0]; norm_num
  have e2 : Real.sqrt ((d : ℝ) ^ (3 / 4 : ℝ)) = (d : ℝ) ^ (3 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd0.le]; norm_num
  rw [e]
  have h1 : Real.sqrt (logScale d) ≤ (d : ℝ) ^ (3 / 8 : ℝ) := by
    rw [← e2]; exact Real.sqrt_le_sqrt hd
  have : 0 ≤ (d : ℝ) ^ (3 / 8 : ℝ) := by positivity
  nlinarith

theorem looHansonWrightUniform_holds : LOOHansonWrightUniform := by
  intro A hA
  set M : ℝ := 2 * Real.sqrt 3 * Real.sqrt (A + 1) + 14700 + 8 with hMdef
  refine ⟨M, by positivity, ?_⟩
  intro K hK1
  have hK : 0 < K := by linarith
  have hmem := eventually_mMinus_mem (tendsto_fS K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_looChaos_rate (mMinus (fS K)) (hmem.mono fun d h => h.2))
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hmem, eventually_ge_atTop 1, eventually_sqrt_logScale_le_fS hK1] with d hm hd1 hfL
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd : 0 < d := by omega
  have hf := fS_pos hK hd1
  have hb := betaS_pos hd1
  have hL := one_le_logScale d
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
  have hlogL : Real.log d ≤ logScale d := by rw [logScale_eq_one_add hd1]; linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsL : 1 ≤ Real.sqrt (logScale d) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL
  have hm1 : (d : ℝ) ^ 2 / 5 ≤ (mMinus (fS K) d : ℝ) + 1 := by linarith [hm.1]
  refine looChaos_failure_le hd (by positivity) (by positivity) hb
    (div_pos hb (by positivity)) (by positivity) ?_
  -- the threshold inequality
  set L := logScale d
  set m := (mMinus (fS K) d : ℝ)
  set f := fS K d
  have t1 : 2 * Real.sqrt (A * d + 1) * Real.sqrt (3 * Real.log d) / Real.sqrt d ≤
      2 * Real.sqrt 3 * Real.sqrt (A + 1) * Real.sqrt L := by
    rw [div_le_iff₀ hsd]
    have e1 : Real.sqrt (A * d + 1) ≤ Real.sqrt (A + 1) * Real.sqrt d := by
      have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt (by nlinarith)
    have e2 : Real.sqrt (3 * Real.log d) ≤ Real.sqrt 3 * Real.sqrt L := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
    have := mul_le_mul e1 e2 (Real.sqrt_nonneg _) (by positivity)
    nlinarith [Real.sqrt_nonneg (A * d + 1), Real.sqrt_nonneg (3 * Real.log d)]
  have t2 : 2 * (2450 / f) * (3 * Real.log d) / Real.sqrt d ≤ 14700 * Real.sqrt L := by
    rw [div_le_iff₀ hsd]
    have hLsq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt (by linarith)).symm
    have key : Real.log d ≤ Real.sqrt L * (f * Real.sqrt d) := by
      calc Real.log d ≤ L := hlogL
        _ = Real.sqrt L * Real.sqrt L := hLsq
        _ ≤ Real.sqrt L * (f * Real.sqrt d) :=
            mul_le_mul_of_nonneg_left hfL (Real.sqrt_nonneg _)
    rw [show 2 * (2450 / f) * (3 * Real.log d) = 14700 * Real.log d / f by ring,
      div_le_iff₀ hf]
    nlinarith
  have t3 : (2 * d + Real.sqrt d) * Real.sqrt (4 * epsS K d * d / betaS d) /
      Real.sqrt d ≤ 7 := by
    have he : 4 * epsS K d * d / betaS d = d / (m + 1) := by
      unfold epsS
      rw [show ((mMinus (fS K) d : ℕ) : ℝ) = m from rfl]
      field_simp
    rw [he]
    have h5 : d / (m + 1) ≤ 5 / d := by
      rw [div_le_div_iff₀ (by positivity) hd0]; nlinarith [hm1]
    have hs5 : Real.sqrt (d / (m + 1)) ≤ Real.sqrt 5 / Real.sqrt d := by
      rw [← Real.sqrt_div (by norm_num)]; exact Real.sqrt_le_sqrt h5
    have hsdd : Real.sqrt d ≤ d := by
      have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      rw [Real.sqrt_le_left hd0.le]; nlinarith
    have h5' : Real.sqrt 5 ≤ 7 / 3 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [div_le_iff₀ hsd]
    calc (2 * d + Real.sqrt d) * Real.sqrt (d / (m + 1))
        ≤ (2 * d + Real.sqrt d) * (Real.sqrt 5 / Real.sqrt d) :=
          mul_le_mul_of_nonneg_left hs5 (by positivity)
      _ = (2 * d + Real.sqrt d) / Real.sqrt d * Real.sqrt 5 := by ring
      _ ≤ (3 * d) / Real.sqrt d * (7 / 3) := by
          apply mul_le_mul _ h5' (Real.sqrt_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right (by linarith) hsd.le
      _ = 7 * Real.sqrt d := by
          rw [show 3 * (d : ℝ) / Real.sqrt d * (7 / 3) = 7 * ((d : ℝ) / Real.sqrt d) by ring,
            Real.div_sqrt]
  have hsplit : (2 * Real.sqrt (A * d + 1) * Real.sqrt (3 * Real.log d) +
      2 * (2450 / f) * (3 * Real.log d)) / Real.sqrt d =
      2 * Real.sqrt (A * d + 1) * Real.sqrt (3 * Real.log d) / Real.sqrt d +
      2 * (2450 / f) * (3 * Real.log d) / Real.sqrt d := add_div _ _ _
  rw [hsplit]
  have hMs : M * Real.sqrt L = (2 * Real.sqrt 3 * Real.sqrt (A + 1) + 14700) * Real.sqrt L +
      8 * Real.sqrt L := by rw [hMdef]; ring
  nlinarith

/-! ### EXACT: reduction to uniform-in-`m` KS Section 3 inputs (shared with the `d^(-1/14)` route) -/

/-- KS Proposition 3.1 (45) (A03's `UpperGood`), with one constant for all `m ≤ 3d²/10`. -/
def KSUpperUniform (C : ℝ) : Prop :=
  ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
    Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ UpperGood C v}) atTop (𝓝 0)

/-- KS Proposition 3.1 (44) (A06's `KS44Good`), uniform in `m`. -/
def KS44Uniform (C0 C : ℝ) : Prop :=
  ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
    Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ KS44Good C C0 v}) atTop (𝓝 0)

/-- KS Proposition 3.4 (A03's `LightTailGood`), uniform in `m`. -/
def KSLightTailUniform (K γ C0 : ℝ) : Prop :=
  ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
    Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ LightTailGood K γ C0 v}) atTop (𝓝 0)

theorem KSUpperUniform.toHyp {C : ℝ} (hC : 0 < C) (h : KSUpperUniform C) {m : ℕ → ℕ}
    (hm : ∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) : KSUpperHyp m := ⟨C, hC, h m hm⟩

theorem KS44Uniform.toHyp (h : ∀ C0 : ℝ, 0 < C0 → ∃ C : ℝ, 0 < C ∧ KS44Uniform C0 C)
    {m : ℕ → ℕ} (hm : ∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) : KS44Hyp m := by
  intro C0 hC0
  obtain ⟨C, hC, hu⟩ := h C0 hC0
  exact ⟨C, hC, hu m hm⟩

/-- The exactifier constant `C_T(C, K, γ, C₄₄)`. -/
noncomputable def exConst (C K γ C44 : ℝ) : ℝ :=
  max ((1 + C / γ) / (1 / (C44 ^ 2 + 2 * C44 ^ 3 * Real.sqrt (5 * K) + 2 * (5 * K))))
    (max (1 / γ) (2 / (1 / (C44 ^ 2 + 2 * C44 ^ 3 * Real.sqrt (5 * K) + 2 * (5 * K)))))

theorem exConst_pos {C K γ C44 : ℝ} (hγ : 0 < γ) : 0 < exConst C K γ C44 :=
  lt_of_lt_of_le (div_pos one_pos hγ) ((le_max_left _ _).trans (le_max_right _ _))

/-- **`ExactifierUniform` from the uniform KS Section 3 inputs** (KS Lemma 2.2 is proved). -/
theorem exactifierUniform_of_KS {C K γ C44 : ℝ} (hC : 0 < C) (hK : 0 < K) (hγ : 0 < γ)
    (hC44 : 0 < C44) (hup : KSUpperUniform C) (h44 : KS44Uniform (5 * K) C44)
    (hlt : KSLightTailUniform K γ (5 * K)) : ExactifierUniform (exConst C K γ C44) := by
  intro m hm0 hm
  set c := 1 / (C44 ^ 2 + 2 * C44 ^ 3 * Real.sqrt (5 * K) + 2 * (5 * K))
  have hc : 0 < c := by positivity
  have hCt := hup m hm
  have h4t := h44 m hm
  have hLt := hlt m hm
  have hsum := (hCt.add h4t).add hLt
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm0, eventually_exact_conditions hK hc hC.le, eventually_eps_small C44,
    eventually_ge_atTop 1] with d hmd hcond heps hd1
  obtain ⟨hd2, hKd, hlog, hk, hpow, h13, h13'⟩ := hcond
  have hsub : {v : Fin (m d) → Fin d → ℝ | ExactifierBound (exConst C K γ C44) v}ᶜ ⊆
      ({v | ¬ UpperGood C v} ∪ {v | ¬ KS44Good C44 (5 * K) v}) ∪
        {v | ¬ LightTailGood K γ (5 * K) v} := by
    intro v hv
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    have hS : SparseGood c (5 * K) v :=
      sparseGood_of_ks44Good hC44 (by positivity) (by omega) heps.1 heps.2 hn.1.2
    exact hv (exactifierBound_of_good hmd v ksDualityLemma hγ hc hC.le hn.1.1 hS hn.2 hd2 hKd
      hlog hk hpow h13 h13')
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))

/-! ## The reduced two-sided theorem -/

/-- **Theorem 2S with GAP_G, Step S1, LOO_RESIDUAL discharged and EXACT reduced to the KS
Section 3 inputs (conditional).** Remaining named hypotheses: Theorem 2.9' (`KSMomentForm`), the
hybrid small ball (`HybridSmallBallHyp`), and uniform-in-`m` KS Propositions 3.1 (45), 3.1 (44)
and 3.4. -/
theorem stretch_window_of_KS {C n0 A c Cf q0 CU K γ C44 : ℝ} {dR : ℕ}
    (hC : 0 ≤ C) (hA : 0 < A) (hc : 0 < c) (hCf : 0 ≤ Cf) (hq0 : 0 < q0)
    (hCU : 0 < CU) (hK : 0 < K) (hγ : 0 < γ) (hC44 : 0 < C44)
    (hks : KSMomentForm C n0) (hsb : HybridSmallBallHyp A c Cf q0 dR)
    (hup : KSUpperUniform CU) (h44 : KS44Uniform (5 * K) C44)
    (hlt : KSLightTailUniform K γ (5 * K)) :
    ∃ K' : ℝ, 0 < K' ∧ RelativeWindow (fun d => K' * (d : ℝ) ^ (-(1 / 8 : ℝ))) :=
  stretch_window_of_smallBall hC hA hc hCf hq0 (by norm_num) (exConst_pos hγ).le hks hsb
    hGapNear_holds gaussMeanBoxHyp_holds looHansonWrightUniform_holds
    (exactifierUniform_of_KS hCU hK hγ hC44 hup h44 hlt)

end EllipsoidFitting.TighterWindow.Stretch
