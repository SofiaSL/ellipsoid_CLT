import tighter.gaussian_gap_conditional
import tighter.gaussian_fit_conditional
import tighter.features
import tighter.chi_square_norm

/-!
# Adapters: Gaussian norm means (proved) and GAP_G in the A06 `ridgePhi` format (conditional)

Proved (unconditional):

* `gaussNormMean_eq_gNorm`: `E‖g_k‖` (`stdGaussian` on `EuclideanSpace ℝ (Fin k)`) equals A05's
  `∫ gNorm k ∂stdGaussianPi k`.
* `gaussNormMean_succ_ge`: `√((k+1) - 3) ≤ E‖g_k‖` (from A05's `integral_gNorm_pred_ge`).
  This discharges the hypothesis `hmean` of `gap_conditional`.
* `gaussNormMean_le_sqrt`: `E‖g_k‖ ≤ √k`. This discharges the hypothesis `hmean` of
  `fit_conditional`.
* `le_ridgePhi_of_gapLoss`: a lower bound on `gapLoss` over `R_d` gives the same lower bound on
  A06's `ridgePhi (traceDomain d) frobPair frobRidge G β` for every `β ≥ 0`.

Conditional (on `GordonEscapeStatement` / `GordonMinMaxStatement` and the width hypotheses only):

* `gap_ridgePhi_conditional`: GAP_G in the format of `tighter/comparison_conditional.lean`.
* `fit_conditional'`: FIT_G with the Gaussian mean hypothesis discharged.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

theorem gaussNormMean_eq_gNorm (k : ℕ) : gaussNormMean k = ∫ g, gNorm k g ∂stdGaussianPi k := by
  unfold gaussNormMean stdGaussianPi
  rw [← map_pi_eq_stdGaussian, integral_map (measurable_toLp 2 _).aemeasurable
    (by fun_prop)]
  congr 1; funext g
  rw [gNorm, chiSq, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem gaussNormMean_succ_ge (k : ℕ) : Real.sqrt (((k + 1 : ℕ) : ℝ) - 3) ≤ gaussNormMean k := by
  rw [gaussNormMean_eq_gNorm]
  simpa using integral_gNorm_pred_ge (n := k + 1) (by omega)

theorem gaussNormMean_le_sqrt (k : ℕ) : gaussNormMean k ≤ Real.sqrt k := by
  rw [gaussNormMean_eq_gNorm]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : ∀ g : Fin 0 → ℝ, gNorm 0 g = 0 := fun g => by simp [gNorm, chiSq]
    simp [this]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set r := Real.sqrt k
  have hr : 0 < r := Real.sqrt_pos.mpr hk'
  have hr2 : r ^ 2 = k := Real.sq_sqrt hk'.le
  -- `√x ≤ (x + k)/(2√k)`
  have hpt : ∀ g, gNorm k g ≤ (chiSq k g + k) / (2 * r) := by
    intro g
    rw [le_div_iff₀ (by positivity)]
    have h0 := chiSq_nonneg g
    have hs : Real.sqrt (chiSq k g) ^ 2 = chiSq k g := Real.sq_sqrt h0
    unfold gNorm
    nlinarith [sq_nonneg (Real.sqrt (chiSq k g) - r)]
  have hint : Integrable (fun g => (chiSq k g + k) / (2 * r)) (stdGaussianPi k) := by
    have := integrable_chiSq_pow k 1
    simp only [pow_one] at this
    exact (this.add (integrable_const _)).div_const _
  calc ∫ g, gNorm k g ∂stdGaussianPi k ≤ ∫ g, (chiSq k g + k) / (2 * r) ∂stdGaussianPi k :=
        integral_mono (integrable_gNorm k) hint hpt
    _ = (k + k) / (2 * r) := by
        rw [integral_div, integral_add _ (integrable_const _), integral_chiSq, integral_const]
        · simp
        · simpa using integrable_chiSq_pow k 1
    _ = r := by rw [← hr2]; field_simp; ring

variable {d : ℕ}

theorem frobPair_eq_frobInner (z R : SqMat d) : frobPair z R = frobInner z R := by
  rw [frobPair_apply, frobInner_eq_sum]

/-- **Adapter.** A lower bound `L` on `gapLoss G` over `R_d = {R ⪰ 0, Tr R = d}` gives
`L ≤ ridgePhi (traceDomain d) frobPair frobRidge G β` for every `β ≥ 0`. -/
theorem le_ridgePhi_of_gapLoss {n : ℕ} (G : Fin n → SqMat d) {β L : ℝ}
    (hβ : 0 ≤ β)
    (h : ∀ R : SqMat d, R.PosSemidef → R.trace = d → ∀ c : ℝ, L ≤ gapLoss G R c) :
    L ≤ ridgePhi (traceDomain d) frobPair frobRidge G β := by
  have hne : Nonempty (traceDomain d × ℝ) :=
    ⟨⟨⟨1, PosDef.one, by simp [trace_one]⟩, 0⟩⟩
  unfold ridgePhi
  refine le_ciInf fun p => ?_
  obtain ⟨⟨R, hRpd, htr⟩, b⟩ := p
  have h1 := h R hRpd.posSemidef htr b
  unfold objF
  have h2 : 0 ≤ β * (frobRidge R + b ^ 2) :=
    mul_nonneg hβ (add_nonneg (frobRidge_nonneg R) (sq_nonneg b))
  have h3 : gapLoss G R b = 1 / (2 * n) * ∑ i, (b - frobPair (G i) R) ^ 2 := by
    simp only [gapLoss, frobPair_eq_frobInner]
  simp only at h1 ⊢
  linarith

/-- **GAP_G in the A06 format (conditional on Gordon's escape theorem and the PSD-cone width).**
With `ν = designMeasure (MatE d) (k+1)` and `G = featG` (the Frobenius-Gaussian features
`√(2/d) (Xᵢ + Xᵢᵀ)/2`), for every `β ≥ 0`,
`ν {X | ridgePhi (traceDomain d) frobPair frobRidge (featG X) β < f²/98} ≤ exp(-f² d²/392)`. -/
theorem gap_ridgePhi_conditional (hG : GordonEscapeStatement (MatE d)) {k : ℕ} {f β : ℝ}
    (hβ : 0 ≤ β) (hd : 5 ≤ d) (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hfd : 252 ≤ f * (d : ℝ) ^ 2)
    (hn_lo : (1 + f) * muD d ≤ ((k + 1 : ℕ) : ℝ))
    (hn_hi : ((k + 1 : ℕ) : ℝ) ≤ (1 + f) * muD d + 1)
    (hwidth : gaussWidth (psdSphere d) ≤ Real.sqrt (muD d)) :
    designMeasure (MatE d) (k + 1)
        {X | ridgePhi (traceDomain d) frobPair frobRidge (featG X) β < f ^ 2 / 98}
      ≤ ENNReal.ofReal (Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392))) := by
  refine le_trans (measure_mono ?_)
    (gap_conditional hG hd hf0 hf1 hfd hn_lo hn_hi (gaussNormMean_succ_ge k) hwidth)
  intro X hX
  by_contra hno
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hno
  exact absurd hX (not_lt.mpr (le_ridgePhi_of_gapLoss _ hβ fun R hR htr c =>
    hno R hR htr c))

/-- FIT_G with the Gaussian mean hypothesis discharged (still conditional on Gordon's min-max
theorem and the corrected width bound). -/
theorem fit_conditional' (hG : GordonMinMaxStatement (MatE d)) {k : ℕ} {f : ℝ}
    (hd : 64 ≤ d) (hf0 : 0 < f) (hf1 : f ≤ 1) (hfd : 72 ≤ f * d)
    (hk : (k : ℝ) ≤ (1 - f) * muD d)
    (hwidth : (1 / 2 - f / 16) * d - 4 * (f / 16) * Real.sqrt d - 2 ≤ gaussWidth (boxSphere d f)) :
    designMeasure (MatE d) k {X | ¬ HasWellConditionedFit d f X} ≤
      ENNReal.ofReal (2 * Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 1024))) :=
  fit_conditional hG hd hf0 hf1 hfd hk (gaussNormMean_le_sqrt k) hwidth

end EllipsoidFitting.TighterWindow
