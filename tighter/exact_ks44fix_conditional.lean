import Mathlib
import tighter.exact_sparse_log2
import tighter.exact_upper44_uniform_conditional
import tighter.exact_lighttail_final_conditional
import tighter.two_sided_conditional
import tighter.ks_row_input_final
import tighter.stretch_row_input
import tighter.exact_covering_final

/-!
# Corrected window theorems on KS (44) with `‖X_I‖_op ≤ C √d log d` (worker A15)

**Conditional module.** A06's `KS44Good` / `KS44Hyp` / A08's `KS44Uniform` (column bound
`C² d log d`) are false w.h.p.; the theorems taking them are vacuous. This file rebuilds both
window chains on A04's `KS44GoodLog2` (column bound `C² d log² d`), through
A06's `ksSparseHyp_of_ks44Log2` / `sparseGood_of_ks44GoodLog2` (tighter/exact_sparse_log2.lean), which give
the same `KSSparseHyp` / `SparseGood` constant `1/(C² + 2C³√C₀ + 2C₀)` at the same scale
`√d / log⁴ d`. No downstream rate changes.

Final results, with only the named hypotheses `ALPTJ33` (ALPTJ Theorem 3.3, A04) and
`NucCoveringHyp` (KS Lemma 3.10, A12/A13):

* `two_sided_window_of_alptj_cov : ALPTJ33 → NucCoveringHyp → ∃ K > 0, RelativeWindow (fK K)`
  (`fK K d = K d^(-1/14) (log d)^(5/14)`), and the `d^(-1/15)` corollary;
* `Stretch.stretch_window_of_alptj_cov : ALPTJ33 → NucCoveringHyp →
  ∃ K' > 0, RelativeWindow (fun d => K' * d^(-1/8))`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- KS (44) (corrected) for any `m ≤ 3d²/10`, from ALPTJ Theorem 3.3. -/
theorem ks44HypLog2_of_alptj' (hA : ALPTJ33) {m : ℕ → ℕ}
    (hm : ∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) : KS44HypLog2 m := by
  intro C0 hC0
  obtain ⟨C, hC, h⟩ := ks44UniformLog2_of_alptj hA C0 hC0
  exact ⟨C, hC, h m hm⟩

/-- KS Proposition 3.3 (48) for any `m ≤ 3d²/10`, from ALPTJ Theorem 3.3. -/
theorem ksSparseHyp_of_alptj (hA : ALPTJ33) {m : ℕ → ℕ}
    (hm : ∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) : KSSparseHyp m :=
  ksSparseHyp_of_ks44Log2 (ks44HypLog2_of_alptj' hA hm)

/-- A03's `lower_tendsto_one_final4` with `KS44Hyp` replaced by `KSSparseHyp`. -/
theorem lower_tendsto_one_sparse {K Cm n0 : ℝ} (hK : 0 < K) (hCm : 0 ≤ Cm)
    (hmean : LowerKSMeanInput Cm n0) (hup : KSUpperHyp (mMinus (fK K)))
    (hsp : KSSparseHyp (mMinus (fK K))) (hlt : KSLightTailHyp (mMinus (fK K)))
    (n : ℕ → ℕ) (hn : ∀ᶠ d in atTop, (n d : ℝ) ≤ (1 - fK K d) * center d) :
    Tendsto (fun d => fitProb d (n d)) atTop (𝓝 1) :=
  lower_tendsto_one_final2 hK hCm (fun _ => gordonMinMax_holds) hmean
    (lowerKSVarianceInput_holds n0) lowerBoxIntegrability_holds hup hsp hlt n hn

/-- A03's `two_sided_window_conditional` with `KS44Hyp` replaced by `KSSparseHyp`. -/
theorem two_sided_window_sparse {CmU n0U CmL n0L : ℝ} (hCmU : 0 ≤ CmU) (hCmL : 0 ≤ CmL)
    (hmeanU : UpperKSMeanInput CmU n0U) (hmeanL : LowerKSMeanInput CmL n0L)
    (hup : ∀ K : ℝ, 0 < K → KSUpperHyp (mMinus (fK K)))
    (hsp : ∀ K : ℝ, 0 < K → KSSparseHyp (mMinus (fK K)))
    (hlt : ∀ K : ℝ, 0 < K → KSLightTailHyp (mMinus (fK K))) :
    ∃ K : ℝ, 0 < K ∧ RelativeWindow (fK K) := by
  obtain ⟨hK0, hupper⟩ := Upper.upper_tendsto_zero_integrated6 (n0 := n0U) hCmU
    (fun d => gordonEscapeStatement (MatE d)) hmeanU
  set K := Upper.upperK0 CmU 1 + 1
  have hK : 0 < K := by positivity
  refine ⟨K, hK, relativeWindow_of_endpoints ?_ ?_⟩
  · refine lower_tendsto_one_sparse hK hCmL hmeanL (hup K hK) (hsp K hK) (hlt K hK) _ ?_
    filter_upwards [eventually_fK_le K (show (0 : ℝ) < 1 by norm_num)] with d hd
    exact mMinus_le hd
  · exact hupper K (by linarith) _ (Eventually.of_forall fun d => le_mPlus)

/-- A03's `two_sided_window_rowInput` with `KS44Hyp` replaced by `KSSparseHyp`. -/
theorem two_sided_window_rowInput_sparse {n0U n0L C8 cV : ℝ} (hC8 : 0 < C8) (hcV : 0 ≤ cV)
    (hrowU : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ →
      n0U ≤ (n : ℝ) * γ →
      ∃ V : ℝ, 0 < V ∧ Real.sqrt V ≤ cV / β * (d * Real.sqrt d) ∧
        KSMeanGen.KSRowInput (traceDomain d) logDetBarrier n β γ C8 V)
    (hrowL : ∀ (d n : ℕ) (β γ f : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ →
      n0L ≤ (n : ℝ) * γ → 0 < f → f < 1 →
      ∃ V : ℝ, 0 < V ∧ Real.sqrt V ≤ cV / β * (d * Real.sqrt d) ∧
        KSMeanGen.KSRowInput (boxDomain d (f / 98) (2450 / f)) (boxBarrier (f / 98) (2450 / f))
          n β γ C8 V)
    (hup : ∀ K : ℝ, 0 < K → KSUpperHyp (mMinus (fK K)))
    (hsp : ∀ K : ℝ, 0 < K → KSSparseHyp (mMinus (fK K)))
    (hlt : ∀ K : ℝ, 0 < K → KSLightTailHyp (mMinus (fK K))) :
    ∃ K : ℝ, 0 < K ∧ RelativeWindow (fK K) := by
  have hcm : 0 ≤ KSMeanGen.cmOf C8 480 cV := by
    unfold KSMeanGen.cmOf; positivity
  exact two_sided_window_sparse hcm hcm (KSMeanGen.upperKSMeanInput_of_rowInput hC8 hcV hrowU)
    (KSMeanGen.lowerKSMeanInput_of_rowInput hC8 hcV hrowL) hup hsp hlt

/-- A10's `two_sided_window_of_hyps` with `KS44Hyp` replaced by `KSSparseHyp`. -/
theorem two_sided_window_of_hyps_sparse
    (hup : ∀ K : ℝ, 0 < K → KSUpperHyp (mMinus (fK K)))
    (hsp : ∀ K : ℝ, 0 < K → KSSparseHyp (mMinus (fK K)))
    (hlt : ∀ K : ℝ, 0 < K → KSLightTailHyp (mMinus (fK K))) :
    ∃ K : ℝ, 0 < K ∧ RelativeWindow (fK K) :=
  two_sided_window_rowInput_sparse (n0U := 64) (n0L := 64) (C8 := 120)
    (cV := KSRowInputA10.cVA10) (by norm_num)
    (by unfold KSRowInputA10.cVA10; positivity)
    (fun d n β γ hd hn hβ _ hγ hng => ⟨KSRowInputA10.Vd d β, KSRowInputA10.Vd_pos (by omega) hβ,
      by simpa [KSRowInputA10.cVA10, mul_div_assoc] using
        KSRowInputA10.sqrt_Vd_le (d := d) (by omega) hβ,
      KSRowInputA10.ksRowInput_upper (by omega) (by omega) hβ hγ hng⟩)
    (fun d n β γ f hd hn hβ _ hγ hng hf0 hf1 => by
      have hm : f / 98 < 1 := by linarith [div_le_self hf0.le (by norm_num : (1 : ℝ) ≤ 98)]
      have hM : 1 < 2450 / f := by rw [lt_div_iff₀ hf0]; linarith
      exact ⟨KSRowInputA10.Vd d β, KSRowInputA10.Vd_pos (by omega) hβ,
        by simpa [KSRowInputA10.cVA10, mul_div_assoc] using
          KSRowInputA10.sqrt_Vd_le (d := d) (by omega) hβ,
        KSRowInputA10.ksRowInput_box hm hM (by omega) (by omega) hβ hγ hng⟩)
    hup hsp hlt

/-- **Two-sided window `f_K = K d^(-1/14) (log d)^(5/14)`, conditional only on ALPTJ Theorem 3.3
and the nuclear-ball covering (KS Lemma 3.10).** -/
theorem two_sided_window_of_alptj_cov (hA : ALPTJ33) (hcov : NucCoveringHyp) :
    ∃ K : ℝ, 0 < K ∧ RelativeWindow (fK K) :=
  two_sided_window_of_hyps_sparse
    (fun K _ => ksUpperHyp_of_alptj' hA (eventually_mMinus_le_three_tenths K))
    (fun K _ => ksSparseHyp_of_alptj hA (eventually_mMinus_le_three_tenths K))
    (fun K _ => ksLightTailHyp_of_alptj_cov hA hcov (eventually_mMinus_le_three_tenths K))

/-- Corollary: the exponent `1/15`. -/
theorem two_sided_window_one_fifteenth_of_alptj_cov (hA : ALPTJ33) (hcov : NucCoveringHyp) :
    RelativeWindow (fun d => (d : ℝ) ^ (-(1 / 15 : ℝ))) := by
  obtain ⟨K, -, hW⟩ := two_sided_window_of_alptj_cov hA hcov
  exact relativeWindow_one_fifteenth_of_fK hW

end EllipsoidFitting.TighterWindow

namespace EllipsoidFitting.TighterWindow.Stretch

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Upper

/-- Corrected KS Proposition 3.1 (44) (A04's `KS44GoodLog2`), uniform in `m ≤ 3d²/10`. -/
def KS44UniformLog2 (C0 C : ℝ) : Prop :=
  ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
    Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ KS44GoodLog2 C C0 v}) atTop (𝓝 0)

/-- A08's `exactifierUniform_of_KS` with `KS44Uniform` replaced by `KS44UniformLog2`
(same constant `exConst`). -/
theorem exactifierUniform_of_KSLog2 {C K γ C44 : ℝ} (hC : 0 < C) (hK : 0 < K) (hγ : 0 < γ)
    (hC44 : 0 < C44) (hup : KSUpperUniform C) (h44 : KS44UniformLog2 (5 * K) C44)
    (hlt : KSLightTailUniform K γ (5 * K)) : ExactifierUniform (exConst C K γ C44) := by
  intro m hm0 hm
  set c := 1 / (C44 ^ 2 + 2 * C44 ^ 3 * Real.sqrt (5 * K) + 2 * (5 * K))
  have hc : 0 < c := by positivity
  have hsum := ((hup m hm).add (h44 m hm)).add (hlt m hm)
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm0, eventually_exact_conditions hK hc hC.le, eventually_eps_small C44,
    eventually_ge_atTop 1] with d hmd hcond heps hd1
  obtain ⟨hd2, hKd, hlog, hk, hpow, h13, h13'⟩ := hcond
  have hsub : {v : Fin (m d) → Fin d → ℝ | ExactifierBound (exConst C K γ C44) v}ᶜ ⊆
      ({v | ¬ UpperGood C v} ∪ {v | ¬ KS44GoodLog2 C44 (5 * K) v}) ∪
        {v | ¬ LightTailGood K γ (5 * K) v} := by
    intro v hv
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    have hS : SparseGood c (5 * K) v :=
      sparseGood_of_ks44GoodLog2 hC44 (by positivity) (by omega) heps.1 heps.2 hn.1.2
    exact hv (exactifierBound_of_good hmd v ksDualityLemma hγ hc hC.le hn.1.1 hS hn.2 hd2 hKd
      hlog hk hpow h13 h13')
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))

/-- A08's `stretch_window_of_KS3` with `KS44Uniform` replaced by `KS44UniformLog2`. -/
theorem stretch_window_of_KS3Log2 {CU K γ C44 : ℝ} (hCU : 0 < CU) (hK : 0 < K) (hγ : 0 < γ)
    (hC44 : 0 < C44) (hup : KSUpperUniform CU) (h44 : KS44UniformLog2 (5 * K) C44)
    (hlt : KSLightTailUniform K γ (5 * K)) :
    ∃ K' : ℝ, 0 < K' ∧ RelativeWindow (fun d => K' * (d : ℝ) ^ (-(1 / 8 : ℝ))) := by
  have hA : (0 : ℝ) < 10 ^ 14 := by norm_num
  have hc : (0 : ℝ) < 1 / 16384 := by norm_num
  have hCf : (0 : ℝ) ≤ 2 := by norm_num
  have hq0 : (0 : ℝ) < 1 / 30000000 := by norm_num
  have hC8 : (0 : ℝ) < 120 := by norm_num
  have hcV : 0 ≤ KSRowInputA10.cVA10 := by unfold KSRowInputA10.cVA10; positivity
  exact stretch_window_kv
    (cmMom_nonneg hC8.le hcV (mainConst_nonneg hA hc hCf)) (by norm_num) hA hc hCf hq0
    (by norm_num) (exConst_pos hγ).le
    (ksMeanVarAt_of_rowInput hC8 hcV ksRowInputS_holds hA hc hCf hq0 Hybrid.hybridSmallBallHyp)
    Hybrid.hybridSmallBallHyp hGapNear_holds gaussMeanBoxHyp_holds looHansonWrightUniform_holds
    (exactifierUniform_of_KSLog2 hCU hK hγ hC44 hup h44 hlt)

/-- **Two-sided window `K' d^(-1/8)`, conditional only on ALPTJ Theorem 3.3 and the nuclear-ball
covering (KS Lemma 3.10).** -/
theorem stretch_window_of_alptj_cov (hA : ALPTJ33) (hcov : NucCoveringHyp) :
    ∃ K' : ℝ, 0 < K' ∧ RelativeWindow (fun d => K' * (d : ℝ) ^ (-(1 / 8 : ℝ))) := by
  obtain ⟨Cu, K, γ, hCu, hK, hγ, hup, hlt⟩ := ksLightTailUniform_of_alptj_cov hA hcov
  obtain ⟨C44, hC44, h44⟩ := ks44UniformLog2_of_alptj hA (5 * K) (by positivity)
  exact stretch_window_of_KS3Log2 hCu hK hγ hC44 hup h44 (hlt (5 * K) (by positivity))

end EllipsoidFitting.TighterWindow.Stretch

namespace EllipsoidFitting.TighterWindow

/-- **Two-sided window `f_K = K d^(-1/14) (log d)^(5/14)`, conditional only on ALPTJ Theorem 3.3**
(KS Lemma 3.10 discharged by `nucCoveringHyp_holds`). -/
theorem two_sided_window_of_alptj (hA : ALPTJ33) : ∃ K : ℝ, 0 < K ∧ RelativeWindow (fK K) :=
  two_sided_window_of_alptj_cov hA nucCoveringHyp_holds

theorem two_sided_window_one_fifteenth_of_alptj (hA : ALPTJ33) :
    RelativeWindow (fun d => (d : ℝ) ^ (-(1 / 15 : ℝ))) :=
  two_sided_window_one_fifteenth_of_alptj_cov hA nucCoveringHyp_holds

/-- **Two-sided window `K' d^(-1/8)`, conditional only on ALPTJ Theorem 3.3.** -/
theorem stretch_window_of_alptj (hA : ALPTJ33) :
    ∃ K' : ℝ, 0 < K' ∧ RelativeWindow (fun d => K' * (d : ℝ) ^ (-(1 / 8 : ℝ))) :=
  Stretch.stretch_window_of_alptj_cov hA nucCoveringHyp_holds

end EllipsoidFitting.TighterWindow

/-! ## Statements in the intermediate hypotheses (for the `ALPTJ51` plug-in)

`ALPTJ33` is probably false at the rates used (A04). The theorems below take only
`KSFrobUpperHyp` and the uniform corrected (44), whose statements A04 keeps when it re-derives
them from `ALPTJ51`; the final step is then a one-line plug-in. -/

namespace EllipsoidFitting.TighterWindow

/-- The uniform corrected KS (44): exactly the conclusion type of A04's
`ks44UniformLog2_of_alptj`. -/
def KS44UniformLog2Hyp : Prop :=
  ∀ C0 : ℝ, 0 < C0 → ∃ C : ℝ, 0 < C ∧ Stretch.KS44UniformLog2 C0 C

theorem ks44UniformLog2Hyp_of_alptj (hA : ALPTJ33) : KS44UniformLog2Hyp :=
  ks44UniformLog2_of_alptj hA

/-- A11's `ksLightTailUniform_of_alptj_cov` with `ALPTJ33` replaced by `KSFrobUpperHyp` and the
covering discharged. -/
theorem ksLightTailUniform_of_frob (hF : KSFrobUpperHyp) :
    ∃ Cu K γ : ℝ, 0 < Cu ∧ 0 < K ∧ 0 < γ ∧ Stretch.KSUpperUniform Cu ∧
      ∀ C0 : ℝ, 0 < C0 → Stretch.KSLightTailUniform K γ C0 := by
  obtain ⟨Cu, hCu, hup⟩ := ksUpperUniform_of_frob hF
  obtain ⟨K, γ, τ, hK, hγ, hτ, hfp⟩ := ksFixedPairUniform_of_hyps hF nucCoveringHyp_holds hCu
  exact ⟨Cu, K, γ, hCu, hK, hγ, hup, fun C0 hC0 =>
    ksLightTailUniform_of_fixedPair hCu hγ hτ hup hfp hC0⟩

/-- **`d^(-1/14)` window from `KSFrobUpperHyp` and the uniform corrected (44).** -/
theorem two_sided_window_of_frob (hF : KSFrobUpperHyp) (h44 : KS44UniformLog2Hyp) :
    ∃ K : ℝ, 0 < K ∧ RelativeWindow (fK K) := by
  obtain ⟨Cu, hCu, hup⟩ := ksUpperUniform_of_frob hF
  have hupK : ∀ K : ℝ, 0 < K → KSUpperHyp (mMinus (fK K)) := fun K _ =>
    ⟨Cu, hCu, hup _ (eventually_mMinus_le_three_tenths K)⟩
  refine two_sided_window_of_hyps_sparse hupK (fun K _ => ksSparseHyp_of_ks44Log2 ?_)
    (fun K hK => ksLightTailHyp_of_fixedPair
      (le_sq_of_le_three_tenths (eventually_mMinus_le_three_tenths K)) (hupK K hK)
      (ksFixedPairHyp_of_hyps hF nucCoveringHyp_holds (eventually_mMinus_le_three_tenths K)))
  intro C0 hC0
  obtain ⟨C, hC, h⟩ := h44 C0 hC0
  exact ⟨C, hC, h _ (eventually_mMinus_le_three_tenths K)⟩

theorem two_sided_window_one_fifteenth_of_frob (hF : KSFrobUpperHyp) (h44 : KS44UniformLog2Hyp) :
    RelativeWindow (fun d => (d : ℝ) ^ (-(1 / 15 : ℝ))) := by
  obtain ⟨K, -, hW⟩ := two_sided_window_of_frob hF h44
  exact relativeWindow_one_fifteenth_of_fK hW

/-- **`d^(-1/8)` window from `KSFrobUpperHyp` and the uniform corrected (44).** -/
theorem stretch_window_of_frob (hF : KSFrobUpperHyp) (h44 : KS44UniformLog2Hyp) :
    ∃ K' : ℝ, 0 < K' ∧ RelativeWindow (fun d => K' * (d : ℝ) ^ (-(1 / 8 : ℝ))) := by
  obtain ⟨Cu, K, γ, hCu, hK, hγ, hup, hlt⟩ := ksLightTailUniform_of_frob hF
  obtain ⟨C44, hC44, h4⟩ := h44 (5 * K) (by positivity)
  exact Stretch.stretch_window_of_KS3Log2 hCu hK hγ hC44 hup h4 (hlt (5 * K) (by positivity))

end EllipsoidFitting.TighterWindow
