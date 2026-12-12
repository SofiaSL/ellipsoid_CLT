import tighter.ks_mean_bound
import tighter.ks_prop_2_14

/-!
# One Lindeberg row with A05's Prop. 2.14 (worker A02)

`row_step_of_loc`: combines A05's `prop_2_14_39_pointwise` / `prop_2_14_39` (the quadratic
approximation (39) from the local hypothesis `hloc` and the sandwich `0 ≤ Δ, q ≤ r²/(2n)`) with
Step 9 (`row_step_bound_sqrt`): for one inserted row with the shared randomness fixed,

`|E Δ(W) - E Δ(G)| ≤ 4 (1 + 2 M₄)/(√γ n √n) + √(M₄ V)/n²`.

Remaining per-row inputs: `hloc` (A05's named form: Lemma 4.2 / (40)-(42)), the sandwich
(A06's `insertionCost_nonneg`/`insertionCost_le`), (38) `E r⁴ ≤ M₄`, Prop. 2.16 `E(ℓ-ℓ̄)² ≤ V`,
covariance matching.
-/

open MeasureTheory ProbabilityTheory

namespace EllipsoidFitting.TighterWindow.KSMean

open EllipsoidFitting.TighterWindow KS214

variable {X : Type*} [MeasurableSpace X]

theorem row_step_of_loc (μW μG : Measure X) [IsProbabilityMeasure μW] [IsProbabilityMeasure μG]
    {n γ : ℝ} (hn : 0 < n) (hγ : 0 < γ) (Δ r ℓ : X → ℝ) (ℓbar : ℝ) (hℓ : ∀ z, 0 ≤ ℓ z)
    (hℓbar : 0 ≤ ℓbar) {M₄ V : ℝ} (hM : 0 < M₄) (hV : 0 < V)
    (hloc : ∀ z, r z ^ 4 ≤ n * γ →
      |Δ z - r z ^ 2 / (2 * (n + ℓ z))| ≤ 2 * |r z| ^ 3 / (√γ * n * √n))
    (hΔ0 : ∀ z, 0 ≤ Δ z) (hΔ1 : ∀ z, Δ z ≤ r z ^ 2 / (2 * n))
    (hΔW : Integrable Δ μW) (hΔG : Integrable Δ μG)
    (hqW : Integrable (fun z => r z ^ 2 / (2 * (n + ℓ z))) μW)
    (hqG : Integrable (fun z => r z ^ 2 / (2 * (n + ℓ z))) μG)
    (hr2W : Integrable (fun z => r z ^ 2) μW) (hr2G : Integrable (fun z => r z ^ 2) μG)
    (hr4W : Integrable (fun z => r z ^ 4) μW) (hr4G : Integrable (fun z => r z ^ 4) μG)
    (hvW : Integrable (fun z => (ℓ z - ℓbar) ^ 2) μW)
    (hvG : Integrable (fun z => (ℓ z - ℓbar) ^ 2) μG)
    (hmatch : ∫ z, r z ^ 2 ∂μW = ∫ z, r z ^ 2 ∂μG)
    (h38W : ∫ z, r z ^ 4 ∂μW ≤ M₄) (h38G : ∫ z, r z ^ 4 ∂μG ≤ M₄)
    (h216W : ∫ z, (ℓ z - ℓbar) ^ 2 ∂μW ≤ V) (h216G : ∫ z, (ℓ z - ℓbar) ^ 2 ∂μG ≤ V) :
    |∫ z, Δ z ∂μW - ∫ z, Δ z ∂μG| ≤
      2 * (2 * (1 + 2 * M₄) / (√γ * n * √n)) + Real.sqrt (M₄ * V) / n ^ 2 := by
  have hpt : ∀ z, |Δ z - r z ^ 2 / (2 * (n + ℓ z))| ≤ 2 * (1 + 2 * r z ^ 4) / (√γ * n * √n) := by
    intro z
    have hnl : 0 < n + ℓ z := by linarith [hℓ z]
    refine prop_2_14_39_pointwise hn hγ (hloc z) (hΔ0 z) (hΔ1 z) (by positivity) ?_
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    linarith [hℓ z]
  have hden : 0 < √γ * n * √n := by
    have := Real.sqrt_pos.2 hγ; have := Real.sqrt_pos.2 hn; positivity
  have e1 : ∀ (μ : Measure X) [IsProbabilityMeasure μ], Integrable Δ μ →
      Integrable (fun z => r z ^ 2 / (2 * (n + ℓ z))) μ → Integrable (fun z => r z ^ 4) μ →
      ∫ z, r z ^ 4 ∂μ ≤ M₄ →
      |∫ z, Δ z ∂μ - ∫ z, r z ^ 2 / (2 * (n + ℓ z)) ∂μ| ≤ 2 * (1 + 2 * M₄) / (√γ * n * √n) := by
    intro μ _ hΔ hq hr4 h38
    have h := prop_2_14_39 μ (hΔ.sub hq) hr4 hpt
    rw [← integral_sub hΔ hq]
    refine (abs_integral_le_integral_abs).trans (h.trans ?_)
    apply div_le_div_of_nonneg_right _ hden.le
    linarith
  exact row_step_bound_sqrt μW μG hn Δ r ℓ ℓbar hℓ hℓbar hM hV hqW hqG hr2W hr2G hr4W hr4G
    hvW hvG (e1 μW hΔW hqW hr4W h38W) (e1 μG hΔG hqG hr4G h38G) hmatch h38W h38G h216W h216G

end EllipsoidFitting.TighterWindow.KSMean
