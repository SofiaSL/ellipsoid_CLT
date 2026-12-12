import graph.vertical.failure
import graph.unrestricted_wick_pairing_count

/-! # Vanishing padded-path tails and proper vertical errors

Polynomial degree factors do not spoil geometric MP decay. The actual two
finite graph tails therefore have norm radius smaller than the sharpened
slack. Finite failure transfer then converts the original raw seed and
vertical estimates into the proper cutoff estimates.
-/

open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Quantitative

/-- Bounded conversion factors in the primal or dual correction preserve a
radius negligible relative to the final slack. -/
theorem bounded_mul_isLittleO (slack : ℕ → ℝ) {c e : ℕ → ℝ} {B : ℝ}
    (hc : ∀ᶠ d in atTop, |c d| ≤ B) (he : e =o[atTop] slack) :
    (fun d => c d * e d) =o[atTop] slack := by
  have hbound : (fun d => c d * e d) =O[atTop] e := by
    apply IsBigO.of_bound B
    filter_upwards [hc] with d hd
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  exact hbound.trans_isLittleO he


/-- The finite union bound needs no independence hypothesis. -/
theorem failure_tendsto_zero_of_le_add {F G H : ℕ → ENNReal}
    (hG : Tendsto G atTop (𝓝 0)) (hH : Tendsto H atTop (𝓝 0))
    (hF : ∀ᶠ d in atTop, F d ≤ G d + H d) : Tendsto F atTop (𝓝 0) := by
  have hs : Tendsto (fun d => G d + H d) atTop (𝓝 0) := by simpa using hG.add hH
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall (fun _ => zero_le)) hF

/-- A finite union of two raw failures and two trace tails still has
vanishing probability. -/
theorem tendsto_zero_of_le_two_failures_two_tails {F F₁ F₂ : ℕ → ENNReal}
    (hF₁ : Tendsto F₁ atTop (𝓝 0)) (hF₂ : Tendsto F₂ atTop (𝓝 0))
    (hF : ∀ᶠ d in atTop, F d ≤ F₁ d + F₂ d +
      ENNReal.ofReal ((d : ℝ) ^ (-1 : ℝ)) + ENNReal.ofReal ((d : ℝ) ^ (-1 : ℝ))) :
    Tendsto F atTop (𝓝 0) := by
  have hp : Tendsto (fun d : ℕ => ENNReal.ofReal ((d : ℝ) ^ (-1 : ℝ))) atTop (𝓝 0) :=
    tendsto_zero_of_le_dimension_inverse (Eventually.of_forall (fun _ => le_rfl))
  exact failure_tendsto_zero_of_le_add
    (by simpa only [add_zero] using (hF₁.add hF₂).add hp) hp hF

end EllipsoidFitting.Quantitative

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative


end EllipsoidFitting.Graph.ProperRecursion

namespace EllipsoidFitting.Graph.VerticalTailVariance
open Quantitative ProperRecursion

/-- The actual proper seed has vanishing failure probability at the padded
raw radius plus its two proved graph-tail radii.

Paper: Quantitative-sharpening note §8: application of the original estimates. -/
theorem proper_seed_failure_tendsto_zero (η : ℝ) (m L : ℕ → ℕ) (γ e : ℕ → ℝ)
    (I : ∀ d, OriginalGraphEstimates d (m d) (sharpenedTraceOrder η d) (γ d))
    (hγ : ∀ᶠ d in atTop, 0 ≤ γ d ∧ γ d ≤ 3 / 4)
    (he : ∀ᶠ d in atTop, 0 < e d)
    (hraw : Tendsto (fun d => (I d).seedFailure (L d + 2)) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound (seedError v (L d))
      ((I d).seedRadius (L d + 2) +
        pathTailRadius (I d) seedCoefficients 0 0 (L d) 0 1 (degreeAdjustedMargin η d / 4) (e d) +
        pathTailRadius (I d) seedCoefficients 0 0 (L d) 0 1 (degreeAdjustedMargin η d / 4) (e d))})
      atTop (𝓝 0) := by
  apply tendsto_zero_of_le_two_failures_two_tails hraw
    (tendsto_const_nhds (x := (0 : ENNReal)))
  filter_upwards [hγ, he, eventually_sharpenedTraceOrder η] with d hγd hed hd
  simpa only [add_zero] using proper_seed_failure (I d) (L d) hγd.1 hγd.2 hed hd.1 hd.2.1
    hd.2.2.1 (show degreeAdjustedMargin η d / 4 ≤ 1 by linarith [hd.2.2.2.1])
    (a := 1) (by norm_num at hd ⊢; exact hd.2.2.2.2)

/-- The proper nonlinear vertical error has vanishing failure probability
from the original conditional raw estimate and the actual input-norm bound.

Paper: Quantitative-sharpening note §8: application of the original estimates. -/
theorem proper_vertical_failure_tendsto_zero (η : ℝ) (m D S L : ℕ → ℕ)
    (γ B e RH : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (f : ℕ → DerivationTree →₀ ℝ)
    (I : ∀ d, OriginalGraphEstimates d (m d) (sharpenedTraceOrder η d) (γ d))
    (hgood : ∀ᶠ d in atTop, b d 1 = 0 ∧
      (∀ t ∈ (f d).support, Cactus.Proper t) ∧
      (∀ t ∈ (f d).support, t.cost ≤ S d) ∧
      0 ≤ γ d ∧ γ d ≤ 3 / 4 ∧ orderedMass (γ d) (f d) ≤ 1 ∧
      (∑ j : Fin (D d + 1), b d j.val ^ 2) ≤ B d ∧ 0 < e d)
    (hraw : Tendsto (fun d => (I d).verticalFailure (L d + 2)) atTop (𝓝 0))
    (hH : Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
      (evaluateFramed v (properHorizontalPolynomial (b d) (D d) (f d))) (RH d)}) atTop (𝓝 0)) :
    Tendsto (fun d =>
      let H := properHorizontalPolynomial (b d) (D d) (f d)
      let t := pathTailRadius (I d) (nonconstantCoefficients (b d)) (D d) (S d) (L d)
        (f d) (B d) (degreeAdjustedMargin η d / 4) (e d)
      gaussianSample d (m d) {v | ¬ QFBound (verticalError v (γ d) (L d) H)
        ((I d).verticalRadius (L d + 2) (3 * (D d * S d) + 1) (finiteCoefficientL1 H) (RH d) + t + t)})
      atTop (𝓝 0) := by
  apply tendsto_zero_of_le_two_failures_two_tails hH hraw
  filter_upwards [hgood, eventually_sharpenedTraceOrder η] with d hg hd
  exact proper_vertical_failure (I d) (b d) hg.1 (D d) (S d) (L d) (f d)
    hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2.1 hg.2.2.2.2.2.2.1
    hg.2.2.2.2.2.2.2 hd.1 hd.2.1 hd.2.2.1
    (show degreeAdjustedMargin η d / 4 ≤ 1 by linarith [hd.2.2.2.1])
    (a := 1) (by norm_num at hd ⊢; exact hd.2.2.2.2) (RH d)

/-- The actual primal correction radius is negligible once the two primitive
proper radii are, using only the uniform activation coefficient bound. -/
theorem primalStepRadius_isLittleO (slack : ℕ → ℝ) {b : ℕ → ℕ → ℝ}
    {eSeed eVertical : ℕ → ℝ} (hb : ∀ᶠ d in atTop, |b d 0| ≤ 5)
    (hseed : eSeed =o[atTop] slack) (hvertical : eVertical =o[atTop] slack) :
    (fun d => |b d 0| * eSeed d + eVertical d) =o[atTop] slack :=
  (bounded_mul_isLittleO slack (by simpa only [abs_abs] using hb) hseed).add hvertical


/-- Both scalar conversion factors in the dual correction are uniformly
bounded on the admissible aspect-ratio interval. -/
theorem dualStepRadius_isLittleO (slack : ℕ → ℝ) {C c γ eSeed eVertical : ℕ → ℝ}
    (hc : ∀ᶠ d in atTop, |C d * c d| ≤ 5)
    (hρ : ∀ᶠ d in atTop, |dualRatio (γ d)| ≤ 1)
    (hseed : eSeed =o[atTop] slack) (hvertical : eVertical =o[atTop] slack) :
    (fun d => |C d * c d| * eSeed d + |dualRatio (γ d)| * eVertical d)
      =o[atTop] slack :=
  (bounded_mul_isLittleO slack (by simpa only [abs_abs] using hc) hseed).add
    (bounded_mul_isLittleO slack (by simpa only [abs_abs] using hρ) hvertical)


/-- Probability transfer to the actual dual step error, with its exact
constant and positive-arity conversion identities explicit. -/
theorem dualStepError_failure_tendsto_zero (m L D S : ℕ → ℕ) (γ C c eSeed eVertical : ℕ → ℝ)
    (b bDual : ℕ → ℕ → ℝ)
    (hgood : ∀ᶠ d in atTop, γ d ≠ 0 ∧ γ d ≠ 1 ∧ bDual d 1 = 0 ∧
      bDual d 0 = C d * c d ∧ ∀ j, 2 ≤ j → bDual d j = dualRatio (γ d) * b d j)
    (hseed : Tendsto (fun d => gaussianSample d (m d)
      {v | ¬ QFBound (seedError v (L d)) (eSeed d)}) atTop (𝓝 0))
    (hvertical : Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
      (verticalError v (γ d) (L d)
        (properHorizontalPolynomial (b d) (D d) (retained (bDual d) (L d) (D d) (S d))))
      (eVertical d)}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
      (dualStepError v (γ d) (C d) (c d)
        (evaluateFramed v (properHorizontalPolynomial (b d) (D d)
          (retained (bDual d) (L d) (D d) (S d))))
        (bDual d) (L d) (D d) (S d))
      (|C d * c d| * eSeed d + |dualRatio (γ d)| * eVertical d)}) atTop (𝓝 0) := by
  apply failure_tendsto_zero_of_le_add hseed hvertical
  filter_upwards [hgood] with d hd
  exact dualStepError_failure_le hd.1 hd.2.1 (C d) (c d) (b d) (bDual d) hd.2.2.1
    hd.2.2.2.1 hd.2.2.2.2 (L d) (D d) (S d) (eSeed d) (eVertical d)

end EllipsoidFitting.Graph.VerticalTailVariance
