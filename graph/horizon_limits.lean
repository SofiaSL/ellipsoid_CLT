import graph.original.estimates
import graph.unrestricted_wick_pairing_count

/-!
# Horizon and horizontal-norm limits for the actual activation

The original per-input semicircle estimates imply the horizon approximation
for the actual retained expansion. Variance deficit and spectral thickening
are combined only in the scalar comparison; the witness retains its smaller
spectral margin. No additional probability estimate for a truncated graph
combination is assumed.
-/

open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative


/-- Once the preceding horizon limit is available, the horizontal spectral
norm is controlled by a quadratic-degree radius, with no additional graph estimate. -/
theorem activation_horizontalNorm_failure_tendsto_zero_at_margin (margin : ℕ → ℝ) (m K L S : ℕ → ℕ)
    (defect eH : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hdefect : ∀ᶠ d in atTop, 0 ≤ defect d)
    (hcmp : ∀ᶠ d in atTop,
      0 ≤ margin d + defect d ∧
      margin d + defect d ≤ 1 / 8 ∧
      ((12 * K d + 2 : ℕ) : ℝ) ^ 2 * (margin d + defect d) ≤ 1)
    (hspec : Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
      (evaluate v (retained (c d) (L d) (12 * K d + 2) (S d)))
      (2 + margin d)}) atTop (𝓝 0))
    (hH : Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
      (horizonErr (activationCoefficients (K d) 0) (positiveLocalizedActivation (K d))
        (evaluate v (retained (c d) (L d) (12 * K d + 2) (S d)))
        (evaluateFramed v (properHorizontalPolynomial (activationCoefficients (K d)) (12 * K d + 2)
          (retained (c d) (L d) (12 * K d + 2) (S d))))) (eH d)}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
      (evaluateFramed v (properHorizontalPolynomial (activationCoefficients (K d)) (12 * K d + 2)
        (retained (c d) (L d) (12 * K d + 2) (S d))))
      (horizontalNormRadius (12 * K d + 2) 5 (eH d))}) atTop (𝓝 0) := by
  have hupper := hspec.add hH
  simp only [zero_add] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall (fun _ => zero_le))
  filter_upwards [hdefect, hcmp] with d hδ hε
  have hbound := horizontalNorm_failure_le (m := m d) (d := d)
    (activationCoefficients (K d)) (12 * K d + 2)
    (retained (c d) (L d) (12 * K d + 2) (S d))
    (B := 5) (ε := margin d + defect d) (eH := eH d)
    (by norm_num) (fun j _ => activationCoefficients_abs_le (K d) j) hε.1 hε.2.1 hε.2.2
  rw [← positiveLocalizedActivation_eq_variancePolynomial] at hbound
  apply hbound.trans
  apply add_le_add _ le_rfl
  apply measure_mono
  intro v hvbad hgood
  exact hvbad (hgood.mono (by linarith))


end EllipsoidFitting.Graph.ProperRecursion
