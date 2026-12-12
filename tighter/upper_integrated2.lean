import tighter.upper_integrated
import tighter.comparison_anchor
import tighter.gaussian_width_psd

/-!
# Upper side, integration round 2: measurability side conditions discharged (worker A02)

Proves the two measurability/integrability hypotheses of `upper_tendsto_zero_integrated`:

* `memLp_barrierPhi_wArr`: `Φ_W(R_d°, B₊; β, γ) ∈ L²(gaussianSample d n)` for the repository
  sample (from A06's `memLp_barrierPhi_std` via `gaussianSample = map (√d)⁻¹ stdGaussianSample`);
* `integrable_barrierPhi_featG`: `Φ_G(R_d°, B₊; β, γ)` is integrable under A04's design
  (measurability as a countable infimum of continuous functions; domination by the anchor
  value `F_G(I, 0; β) ≤ (d/n) ∑ ‖Xᵢ‖² + 2β` and Gaussian second moments).

Corollary `upper_tendsto_zero_integrated2`: the window statement with the remaining hypotheses
Gordon escape, PSD width, `KSMeanBound`, `KSVarianceW`, `KSRidgeSmallBall`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow.Upper

open EllipsoidFitting

variable {d n : ℕ}

/-! ### (6) `L²` of the actual barrier value -/

theorem memLp_barrierPhi_wArr (hd : 0 < d) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    MemLp (fun v : Fin n → Fin d → ℝ => barrierPhi (traceDomain d) TighterWindow.frobPair
      frobRidge logDetBarrier (wArr v) β γ) 2 (gaussianSample d n) := by
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
  set Φ : (Fin n → Fin d → ℝ) → ℝ := fun g => barrierPhi (traceDomain d) TighterWindow.frobPair
    frobRidge logDetBarrier (fun i => quadFeature (g i)) β γ
  have hΦ : Measurable Φ := measurable_barrierPhi_std β γ hβ hγ
  have heq : (fun v : Fin n → Fin d → ℝ => barrierPhi (traceDomain d) TighterWindow.frobPair
      frobRidge logDetBarrier (wArr v) β γ) = Φ ∘ sampleSmul (Real.sqrt d) := rfl
  rw [heq, gaussianSample_eq_map_smul]
  have hm : Measurable (Φ ∘ sampleSmul (d := d) (m := n) (Real.sqrt d)) :=
    hΦ.comp (measurable_sampleSmul _)
  rw [memLp_map_measure_iff hm.aestronglyMeasurable (measurable_sampleSmul _).aemeasurable]
  have : (Φ ∘ sampleSmul (Real.sqrt d)) ∘ sampleSmul (Real.sqrt d)⁻¹ = Φ := by
    funext g
    show Φ (sampleSmul _ (sampleSmul _ g)) = Φ g
    congr 1
    funext i
    simp only [sampleSmul, smul_smul, mul_inv_cancel₀ hs, one_smul]
  rw [this]
  exact memLp_barrierPhi_std hd hβ hγ

/-! ### (7) integrability of the Gaussian barrier value -/

/-- Measurability of `ω ↦ Φ_{Z(ω)}(R_d°, B₊; β, γ)` for a continuous feature map. -/
theorem measurable_barrierPhi_comp {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (Zf : Ω → Fin n → SqMat d) (hZ : Continuous Zf) {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Measurable fun ω => barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge
      logDetBarrier (Zf ω) β γ := by
  have hne0 : Nonempty (traceDomain d × ℝ) := ⟨(⟨1, one_mem_traceDomain⟩, 0)⟩
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (traceDomain d × ℝ)
  have : Nonempty S := by
    obtain ⟨s, hs⟩ := hSd.nonempty
    exact ⟨⟨s, hs⟩⟩
  have hcount : Countable S := hSc.to_subtype
  set I : Ω → traceDomain d × ℝ → ℝ := fun ω p =>
    objF TighterWindow.frobPair frobRidge (Zf ω) β p.1 p.2 + γ * logDetBarrier (p.1 : SqMat d)
  have hB : Continuous fun p : traceDomain d × ℝ => logDetBarrier (p.1 : SqMat d) :=
    (continuousOn_iff_continuous_domRestrict.1 continuousOn_logDetBarrier).comp continuous_fst
  have hθ : Continuous fun p : traceDomain d × ℝ => (p.1 : SqMat d) :=
    continuous_subtype_val.comp continuous_fst
  have hpar : ∀ ω, Continuous (I ω) := by
    intro ω
    have hs : Continuous fun p : traceDomain d × ℝ =>
        ∑ i, (p.2 - TighterWindow.frobPair (Zf ω i) (p.1 : SqMat d)) ^ 2 :=
      continuous_finsetSum _ fun i _ =>
        (continuous_snd.sub ((continuous_frobPair_right _).comp hθ)).pow 2
    have hr : Continuous fun p : traceDomain d × ℝ => frobRidge (p.1 : SqMat d) :=
      continuous_frobRidge.comp hθ
    show Continuous fun p : traceDomain d × ℝ =>
      (1 / (2 * (n : ℝ))) * ∑ i, (p.2 - TighterWindow.frobPair (Zf ω i) (p.1 : SqMat d)) ^ 2 +
        β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * logDetBarrier (p.1 : SqMat d)
    exact ((continuous_const.mul hs).add (continuous_const.mul (hr.add (continuous_snd.pow 2)))).add
      (continuous_const.mul hB)
  have hsam : ∀ p, Continuous fun ω => I ω p := by
    intro p
    have hs : Continuous fun ω =>
        ∑ i, (p.2 - TighterWindow.frobPair (Zf ω i) (p.1 : SqMat d)) ^ 2 :=
      continuous_finsetSum _ fun i _ => (continuous_const.sub ((continuous_frobPair_left _).comp
        ((continuous_apply i).comp hZ))).pow 2
    show Continuous fun ω =>
      (1 / (2 * (n : ℝ))) * ∑ i, (p.2 - TighterWindow.frobPair (Zf ω i) (p.1 : SqMat d)) ^ 2 +
        β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * logDetBarrier (p.1 : SqMat d)
    exact ((continuous_const.mul hs).add continuous_const).add continuous_const
  have heq : (fun ω => barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge
      logDetBarrier (Zf ω) β γ) = fun ω => ⨅ s : S, I ω s := by
    funext ω
    exact iInf_eq_iInf_dense (hpar ω)
      (bddBelow_barrier hβ hγ frobRidge_nonneg (fun R hR => logDetBarrier_nonneg hR)) hSd
  rw [heq]
  exact Measurable.iInf fun s => (hsam s.1).measurable

theorem continuous_featG : Continuous fun X : Fin n → MatE d => featG (d := d) X := by
  refine continuous_pi fun i => ?_
  unfold featG symPart
  have h := continuous_toMat.comp (continuous_apply (A := fun _ : Fin n => MatE d) i)
  exact ((h.add h.matrix_transpose).const_smul (1 / 2 : ℝ)).const_smul (Real.sqrt (2 / d))

theorem frobPair_right_one (Z : SqMat d) : TighterWindow.frobPair Z 1 = Z.trace := by
  simp [TighterWindow.frobPair_apply, Matrix.one_apply, Matrix.trace]

theorem abs_frobPair_featG_one_le (v : MatE d) :
    |TighterWindow.frobPair (Real.sqrt (2 / d) • symPart (toMat v)) 1| ≤
      Real.sqrt (2 / d) * (d * ‖v‖) := by
  rw [frobPair_right_one, trace_smul, smul_eq_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have htr : (symPart (toMat v)).trace = ∑ j, v (j, j) := by
    simp only [symPart, toMat, Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [htr]
  calc |∑ j, v (j, j)| ≤ ∑ j : Fin d, |v (j, j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, ‖v‖ := Finset.sum_le_sum fun j _ => by
        have := PiLp.norm_apply_le v (j, j)
        simpa [Real.norm_eq_abs] using this
    _ = d * ‖v‖ := by simp

theorem integrable_barrierPhi_featG (hd : 0 < d) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Integrable (fun X : Fin n → MatE d => barrierPhi (traceDomain d) TighterWindow.frobPair
      frobRidge logDetBarrier (featG X) β γ) (designMeasure (MatE d) n) := by
  have hnorm : ∀ i : Fin n, Integrable (fun X : Fin n → MatE d => ‖X i‖ ^ 2)
      (designMeasure (MatE d) n) := by
    intro i
    have h0 : Integrable (fun v : MatE d => ‖v‖ ^ 2) (stdGaussian (MatE d)) := by
      have := (IsGaussian.memLp_two_id (μ := stdGaussian (MatE d))).integrable_norm_pow
        (by norm_num)
      simpa using this
    exact (measurePreserving_eval (fun _ : Fin n => stdGaussian (MatE d)) i).integrable_comp_of_integrable h0
  have hbound : Integrable (fun X : Fin n → MatE d =>
      (1 / (2 * (n : ℝ))) * ∑ i, (2 / d * d ^ 2) * ‖X i‖ ^ 2 + 2 * β)
      (designMeasure (MatE d) n) :=
    ((integrable_finsetSum _ fun i _ => (hnorm i).const_mul _).const_mul _).add (integrable_const _)
  refine hbound.mono' (measurable_barrierPhi_comp _ continuous_featG hβ hγ).aestronglyMeasurable
    (Eventually.of_forall fun X => ?_)
  have hne : Nonempty (traceDomain d × ℝ) := ⟨(⟨1, one_mem_traceDomain⟩, 0)⟩
  have h0 : 0 ≤ barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
      (featG X) β γ := by
    unfold barrierPhi
    exact le_ciInf fun p => add_nonneg (objF_nonneg hβ frobRidge_nonneg _ _)
      (mul_nonneg hγ (logDetBarrier_nonneg p.1.2))
  have h1 := barrierPhi_le (pair := TighterWindow.frobPair) (Z := featG X) hβ hγ
    frobRidge_nonneg (fun R hR => logDetBarrier_nonneg hR) one_mem_traceDomain 0
  rw [logDetBarrier_one, mul_zero, add_zero] at h1
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  refine h1.trans ?_
  unfold objF
  rw [frobRidge_one hd]
  have hterm : ∀ i, ((0 : ℝ) - TighterWindow.frobPair (featG X i) 1) ^ 2 ≤
      (2 / d * d ^ 2) * ‖X i‖ ^ 2 := by
    intro i
    have h := abs_frobPair_featG_one_le (X i)
    have hs : Real.sqrt (2 / d) ^ 2 = 2 / d := Real.sq_sqrt (by positivity)
    have hsq : (TighterWindow.frobPair (featG X i) 1) ^ 2 ≤ (Real.sqrt (2 / d) * (d * ‖X i‖)) ^ 2 :=
      sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    calc ((0 : ℝ) - TighterWindow.frobPair (featG X i) 1) ^ 2
        = (TighterWindow.frobPair (featG X i) 1) ^ 2 := by ring
      _ ≤ (Real.sqrt (2 / d) * (d * ‖X i‖)) ^ 2 := hsq
      _ = (2 / d * d ^ 2) * ‖X i‖ ^ 2 := by rw [mul_pow, mul_pow, hs]; ring
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hc : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum hc]

/-! ### Corollary with the measurability side conditions removed -/

theorem upper_tendsto_zero_integrated2 {Cm Cv n0 A c q0 : ℝ} {dR : ℕ} (hCm : 0 ≤ Cm)
    (hCv : 0 ≤ Cv) (hA : 0 < A) (hc : 0 < c) (hq0 : 0 < q0)
    (hG : ∀ d : ℕ, GordonEscapeStatement (MatE d))
    (hwidth : ∀ d : ℕ, 5 ≤ d → gaussWidth (psdSphere d) ≤ Real.sqrt (muD d))
    (hmean : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      KSMeanBound (gaussianSample d n) (designMeasure (MatE d) n) (traceDomain d)
        logDetBarrier β γ (fun v => wArr v) (fun X => featG (d := d) X)
        (Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n)))
    (hvar : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      KSVarianceW (gaussianSample d n) (traceDomain d) logDetBarrier β γ
        (fun v => wArr v) (Cv / (β ^ 2 * n)))
    (hsb : ∀ d n : ℕ, dR ≤ d → (d : ℝ) ^ 2 / 5 ≤ n → (n : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10 →
      KSRidgeSmallBall (gaussianSample d n) (psdTraceSet d) (fun v => wArr v) c
        (A * Real.log d) (ENNReal.ofReal (2 * Real.exp (-(q0 ^ 2 * n / 8))))) :
    0 < upperK0 Cm A ∧ ∀ K : ℝ, upperK0 Cm A < K → ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (1 + fK K d) * center d ≤ m d) →
        Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) :=
  upper_tendsto_zero_integrated hCm hCv hA hc hq0 hG hwidth hmean hvar
    (fun d _ _ _ hd _ _ _ hγ _ => memLp_barrierPhi_wArr (by omega) (by positivity) hγ.le)
    (fun d _ _ _ hd _ _ _ hγ _ => integrable_barrierPhi_featG (by omega) (by positivity) hγ.le)
    hsb

/-- Corollary with the PSD-cone width discharged by A04's `gaussWidth_psdSphere_le`. Remaining
hypotheses: Gordon escape, `KSMeanBound`, `KSVarianceW`, `KSRidgeSmallBall`. -/
theorem upper_tendsto_zero_integrated3 {Cm Cv n0 A c q0 : ℝ} {dR : ℕ} (hCm : 0 ≤ Cm)
    (hCv : 0 ≤ Cv) (hA : 0 < A) (hc : 0 < c) (hq0 : 0 < q0)
    (hG : ∀ d : ℕ, GordonEscapeStatement (MatE d))
    (hmean : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      KSMeanBound (gaussianSample d n) (designMeasure (MatE d) n) (traceDomain d)
        logDetBarrier β γ (fun v => wArr v) (fun X => featG (d := d) X)
        (Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n)))
    (hvar : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      KSVarianceW (gaussianSample d n) (traceDomain d) logDetBarrier β γ
        (fun v => wArr v) (Cv / (β ^ 2 * n)))
    (hsb : ∀ d n : ℕ, dR ≤ d → (d : ℝ) ^ 2 / 5 ≤ n → (n : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10 →
      KSRidgeSmallBall (gaussianSample d n) (psdTraceSet d) (fun v => wArr v) c
        (A * Real.log d) (ENNReal.ofReal (2 * Real.exp (-(q0 ^ 2 * n / 8))))) :
    0 < upperK0 Cm A ∧ ∀ K : ℝ, upperK0 Cm A < K → ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (1 + fK K d) * center d ≤ m d) →
        Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) :=
  upper_tendsto_zero_integrated2 hCm hCv hA hc hq0 hG
    (fun _ hd => gaussWidth_psdSphere_le (by omega)) hmean hvar hsb

end EllipsoidFitting.TighterWindow.Upper
