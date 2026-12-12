import tighter.ks_mean_constants
import tighter.upper_integrated6

/-!
# Instances of the generic KS mean bound (worker A02)

* `genData_std`: standing hypotheses for any `(D, B)` with `I ∈ D`, `B ≥ 0`, `B(I) = 0`,
  `B` continuous on `D`, with actual features `quadFeature` on `stdGaussianPoint d`.
  `trace_quadFeature_fourth_le`: `E ⟨W, I⟩⁴ ≤ 480` (A06's `integral_resid_fourth_le`).
* `ksMeanBound_std_of_scale`: KS (25) on `(stdGaussianSample, quadFeature)` for any such domain
  (A03's box form), constant `cmOf C₈ 480 c_V`.
* `ksMeanBound_wArr_of_std`: transfer to the repository sample `(gaussianSample, wArr)`.
* `upper_tendsto_zero_integrated7`: the upper window with `KSMeanBound` replaced by the per-row
  leave-one-out inputs.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.KSMeanGen

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Upper

variable {d n : ℕ}

theorem genData_std {D : Set (SqMat d)} {B : SqMat d → ℝ} (hD1 : (1 : SqMat d) ∈ D)
    (hB0 : ∀ R ∈ D, 0 ≤ B R) (hB1 : B 1 = 0) (hBc : ContinuousOn B D) :
    GenData D B (stdGaussianPoint d) quadFeature :=
  ⟨hD1, hB0, hB1, hBc, continuous_quadFeature,
    integrable_frobPair_quadFeature_pow Matrix.isHermitian_one (by norm_num)⟩

theorem integrable_trace_quadFeature_four :
    Integrable (fun g => (TighterWindow.frobPair (quadFeature g) 1) ^ 4) (stdGaussianPoint d) :=
  integrable_frobPair_quadFeature_pow Matrix.isHermitian_one (by norm_num)

theorem trace_quadFeature_fourth_le (hd : 0 < d) :
    ∫ g, (TighterWindow.frobPair (quadFeature g) 1) ^ 4 ∂stdGaussianPoint d ≤ 480 := by
  have h := integral_resid_fourth_le hd Matrix.isHermitian_one 0
  rw [frobRidge_one hd] at h
  have e : (fun g : Fin d → ℝ => ((0 : ℝ) - TighterWindow.frobPair (quadFeature g) 1) ^ 4) =
      fun g => (TighterWindow.frobPair (quadFeature g) 1) ^ 4 := by funext g; ring
  rw [e] at h
  calc _ = ∫ g, (TighterWindow.frobPair (quadFeature g) 1) ^ 4 ∂stdGaussianPi d := rfl
    _ ≤ 120 * (2 + 0 ^ 2) ^ 2 := h
    _ = 480 := by norm_num

/-- **KS (25), any admissible domain, standard sample** (A03's interface shape). -/
theorem ksMeanBound_std_of_scale {D : Set (SqMat d)} {B : SqMat d → ℝ}
    (hD1 : (1 : SqMat d) ∈ D) (hB0 : ∀ R ∈ D, 0 ≤ B R) (hB1 : B 1 = 0) (hBc : ContinuousOn B D)
    (hd : 0 < d) (hn : 0 < n) {β γ V C8 cV : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ)
    (hV : 0 < V) (hC8 : 0 < C8) (hcV : 0 ≤ cV)
    (S : Fin n → (Fin n → KSMean.Row d) → ℝ) (hSm : ∀ i, Measurable (S i))
    (hS0 : ∀ i x, 0 ≤ S i x)
    (hSle : ∀ (i : Fin n) x,
      β * S i x ≤ objF TighterWindow.frobPair frobRidge (hybRowsG quadFeature x i) β 1 0)
    (hVb : Real.sqrt V ≤ cV / β * (d * Real.sqrt d))
    (hloc : RowLocalG D B (stdGaussianPoint d) quadFeature n β γ (fun i x => C8 * (S i x ^ 2 + 1)) V) :
    KSMeanBound (stdGaussianSample d n) (designMeasure (MatE d) n) D B β γ
      (fun v i => quadFeature (v i)) (fun X => featG (d := d) X)
      (cmOf C8 480 cV / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n)) :=
  ksMeanBoundG_of_scale (genData_std hD1 hB0 hB1 hBc) hd hn hβ hβ1 hγ hV hC8 hcV (by norm_num)
    integrable_trace_quadFeature_four (trace_quadFeature_fourth_le hd) S hSm hS0 hSle hVb hloc

theorem ksMean_integral_wArr (hd : 0 < d) {β γ : ℝ} (hβ' : 0 ≤ β) (hγ' : 0 ≤ γ) :
    ∫ v, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
      (wArr v) β γ ∂gaussianSample d n =
    ∫ g, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
      (fun i => quadFeature (g i)) β γ ∂stdGaussianSample d n := by
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
  have hΦ := measurable_barrierPhi_std (n := n) (d := d) β γ hβ' hγ'
  have hm := hΦ.comp (measurable_sampleSmul (d := d) (m := n) (Real.sqrt d))
  have h := integral_map (μ := stdGaussianSample d n)
    (measurable_sampleSmul (d := d) (m := n) (Real.sqrt d)⁻¹).aemeasurable
    hm.aestronglyMeasurable
  rw [← gaussianSample_eq_map_smul] at h
  refine h.trans ?_
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have e : sampleSmul (Real.sqrt d) (sampleSmul (Real.sqrt d)⁻¹ g) = g := by
    funext i; simp only [sampleSmul, smul_smul, mul_inv_cancel₀ hs, one_smul]
  simp only [Function.comp_apply, e]

/-- Transfer of `KSMeanBound` from `(stdGaussianSample, quadFeature)` to `(gaussianSample, wArr)`. -/
theorem ksMeanBound_wArr_of_std (hd : 0 < d) {β γ A : ℝ} (hβ' : 0 ≤ β) (hγ' : 0 ≤ γ)
    (h : KSMeanBound (stdGaussianSample d n) (designMeasure (MatE d) n) (traceDomain d)
      logDetBarrier β γ (fun v i => quadFeature (v i)) (fun X => featG (d := d) X) A) :
    KSMeanBound (gaussianSample d n) (designMeasure (MatE d) n) (traceDomain d) logDetBarrier β γ
      (fun v => wArr v) (fun X => featG (d := d) X) A := by
  unfold KSMeanBound at h ⊢
  rw [ksMean_integral_wArr hd hβ' hγ']
  exact h

/-- **Upper window, integration round 6**: the KS mean bound is supplied by the generic chain;
remaining hypotheses are Gordon escape and, for every `d, n, β, γ` in range, the per-row
leave-one-out inputs (`S` with the reference comparison and `RowLocalG` with
`M₄ = C₈(S²+1)`, `√V ≤ c_V β⁻¹ d^{3/2}`). -/
theorem upper_tendsto_zero_integrated7 {n0 C8 cV : ℝ} (hC8 : 0 < C8) (hcV : 0 ≤ cV)
    (hG : ∀ d : ℕ, GordonEscapeStatement (MatE d))
    (hrow : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      ∃ (V : ℝ) (S : Fin n → (Fin n → KSMean.Row d) → ℝ), 0 < V ∧ (∀ i, Measurable (S i)) ∧
        (∀ i x, 0 ≤ S i x) ∧
        (∀ (i : Fin n) x, β * S i x ≤
          objF TighterWindow.frobPair frobRidge (hybRowsG quadFeature x i) β 1 0) ∧
        Real.sqrt V ≤ cV / β * (d * Real.sqrt d) ∧
        RowLocalG (traceDomain d) logDetBarrier (stdGaussianPoint d) quadFeature n β γ
          (fun i x => C8 * (S i x ^ 2 + 1)) V) :
    0 < upperK0 (cmOf C8 480 cV) 1 ∧ ∀ K : ℝ, upperK0 (cmOf C8 480 cV) 1 < K → ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (1 + fK K d) * center d ≤ m d) →
        Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  have hCm : 0 ≤ cmOf C8 480 cV := by unfold cmOf; positivity
  refine upper_tendsto_zero_integrated6 (n0 := n0) hCm hG ?_
  intro d n β γ hd hn hβ hβ1 hγ hng
  obtain ⟨V, S, hV, hSm, hS0, hSle, hVb, hloc⟩ := hrow d n β γ hd hn hβ hβ1 hγ hng
  exact ksMeanBound_wArr_of_std (by omega) hβ.le hγ.le
    (ksMeanBound_std_of_scale one_mem_traceDomain (fun R hR => logDetBarrier_nonneg hR)
      logDetBarrier_one continuousOn_logDetBarrier (by omega) (by omega) hβ hβ1 hγ hV hC8 hcV
      S hSm hS0 hSle hVb hloc)

end EllipsoidFitting.TighterWindow.KSMeanGen
