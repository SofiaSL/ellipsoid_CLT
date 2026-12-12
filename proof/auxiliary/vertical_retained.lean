import proof.auxiliary.vertical
import graph.construction.moments
import graph.original.rates
import graph.horizontal.source_small_failure

/-!
# Vertical retained

This module collects the following parts, each in its own section:

- `vertical_rates`: Rates for the path levels between the witness and auxiliary cutoffs
- `vertical_limit`: The vertical comparison at the inverse-cubic activation scale
- `vertical_retained`: Unconditional control of the retained vertical correction at fixed quadratic cost
-/

/-! ## `vertical_rates` -/

section

/-!
# Rates for the path levels between the witness and auxiliary cutoffs

When the squared degree is sublogarithmic, summing all intermediate radii
still gives an error negligible on the inverse-cubic scale. The corresponding
sum of failure probabilities vanishes.
-/

open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.AuxiliaryVertical
open Quantitative OriginalEstimatesProof

private theorem dim_exponential_isLittleO_inv_cube (D : ℝ) (K : ℕ → ℕ)
    (hK : Tendsto K atTop atTop)
    (hcost : ∀ᶠ d in atTop, D * (K d : ℝ)^2 ≤ Real.log (d : ℝ)/4)
    (hdegree : ∀ᶠ d in atTop, (K d : ℝ)^2 ≤ Real.log (d : ℝ)) :
    (fun d : ℕ => (d : ℝ)^(-1/2 : ℝ) * Real.exp (D * (K d : ℝ)^2)) =o[atTop]
      fun d => (K d : ℝ)^(-(3 : ℝ)) := by
  let n := fun d => Real.sqrt (K d : ℝ)
  have hn (d : ℕ) : n d ^ 4 = (K d : ℝ)^2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hnoise := log_power_margin_of_fixed_cost D 0 (-3) n (by simpa only [hn] using hcost)
  apply (hnoise.trans_isBigO (log_inv_cube_isBigO_of_degree_sq_bound K hK hdegree)).congr' _ .rfl
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [nonidealEnvelope_eq D 0 n hd, Real.rpow_zero, mul_one, hn]

end EllipsoidFitting.Graph.AuxiliaryVertical

end

/-! ## `vertical_limit` -/

section

/-! # The vertical comparison at the inverse-cubic activation scale -/

open Filter Topology Asymptotics
open scoped BigOperators ENNReal

namespace EllipsoidFitting.Graph.AuxiliaryVertical
open Quantitative ProperRecursion VerticalRawEvaluation VerticalTailVariance OriginalEstimatesProof

/-- Conditional vertical estimates for every input in the stated degree budget. -/
def GatedVerticalControl (η B F : ℝ) : Prop :=
  ∀ {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
      (_h : AdmissibleFamily η a m γ) (K D S : ℕ → ℕ) (b : ℕ → ℕ → ℝ)
      (f : ℕ → DerivationTree →₀ ℝ) (RH : ℕ → ℝ) {E : ℝ} (_hE : 0 ≤ E) (p : ℝ)
      (_hK : Tendsto K atTop atTop)
      (_hcost : ∀ᶠ d in atTop, F * (K d : ℝ)^2 ≤ Real.log (d : ℝ)/4),
      (∀ᶠ d in atTop, b d 1 = 0) →
      (∀ᶠ d in atTop, ∀ t ∈ (f d).support, Cactus.Proper t) →
      (∀ᶠ d in atTop, ∀ t ∈ (f d).support, t.cost ≤ S d) →
      (∀ᶠ d in atTop, orderedMass (γ d) (f d) ≤ 1) →
      (∀ᶠ d in atTop, ∑ j : Fin (D d + 1), b d j.val ^ 2 ≤ E * (K d : ℝ)^p) →
      (∀ᶠ d in atTop, ((3 * (D d * S d) + 1 : ℕ) : ℝ) ≤ B * (K d : ℝ)^2) →
      (∀ᶠ d in atTop, finiteCoefficientL1 (properHorizontalPolynomial (b d) (D d) (f d))
      ≤ Real.exp (B * (K d : ℝ)^2)) →
      (∀ᶠ d in atTop, pathTailL1Budget (nonconstantCoefficients (b d)) (D d) (f d)
      ≤ Real.exp (B * (K d : ℝ)^2)) →
      (∀ᶠ d in atTop, 0 ≤ RH d ∧ RH d ≤ Real.exp (B * (K d : ℝ)^2)) →
    ∃ e : ℕ → ℝ, e =o[atTop] (fun d => (K d : ℝ)^(-(3 : ℝ))) ∧
      Tendsto (fun d => gaussianSample d (m d) {v |
        let H := properHorizontalPolynomial (b d) (D d) (f d)
        QFBound (evaluateFramed v H) (RH d) ∧ ¬ QFBound (verticalError v (γ d) (K d) H) (e d)})
        atTop (𝓝 0)

end EllipsoidFitting.Graph.AuxiliaryVertical

end

/-! ## `vertical_retained` -/

section

/-! # Unconditional control of the retained vertical correction at fixed quadratic cost

The norm gate may be as large as an exponential in the squared degree. The horizontal
source moment supplies this gate without an activation horizon estimate.
-/

open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators ENNReal

namespace EllipsoidFitting.Graph.AuxiliaryVertical
open Quantitative ProperRecursion VerticalRawEvaluation VerticalTailVariance OriginalEstimatesProof

/-- Unconditional vertical estimates obtained by controlling the horizontal norm gate. -/
def UngatedVerticalControl (η B F : ℝ) : Prop :=
  ∀ {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ},
      AdmissibleFamily η a m γ → ∀ (K D S : ℕ → ℕ) (b : ℕ → ℕ → ℝ)
      (f : ℕ → DerivationTree →₀ ℝ) {E : ℝ}, 0 ≤ E → ∀ p : ℝ, Tendsto K atTop atTop →
      (∀ᶠ d in atTop, F * (K d : ℝ)^2 ≤ Real.log (d : ℝ)/4) →
      (∀ᶠ d in atTop, b d 1 = 0) →
      (∀ᶠ d in atTop, ∀ t ∈ (f d).support, Cactus.Proper t) →
      (∀ᶠ d in atTop, ∀ t ∈ (f d).support, t.cost ≤ S d) →
      (∀ᶠ d in atTop, orderedMass (γ d) (f d) ≤ 1) →
      (∀ᶠ d in atTop, ∑ j : Fin (D d + 1), b d j.val ^ 2 ≤ E * (K d : ℝ)^p) →
      (∀ᶠ d in atTop, ((3 * (D d * S d) + 1 : ℕ) : ℝ) ≤ B * (K d : ℝ)^2) →
      (∀ᶠ d in atTop, finiteCoefficientL1 (properHorizontalPolynomial (b d) (D d) (f d))
        ≤ Real.exp (B * (K d : ℝ)^2)) →
      (∀ᶠ d in atTop, pathTailL1Budget (nonconstantCoefficients (b d)) (D d) (f d)
        ≤ Real.exp (B * (K d : ℝ)^2)) →
      ∃ e : ℕ → ℝ, e =o[atTop] (fun d => (K d : ℝ)^(-(3 : ℝ))) ∧
        Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound (verticalError v (γ d) (K d)
          (properHorizontalPolynomial (b d) (D d) (f d))) (e d)}) atTop (𝓝 0)

/-- Vertical error for the retained activation with hereditary cutoff coefficient `C`. -/
def RetainedVerticalControl (η C F : ℝ) : Prop :=
  ∀ {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ},
      AdmissibleFamily η a m γ → ∀ (K : ℕ → ℕ) (c : ℕ → ℕ → ℝ), Tendsto K atTop atTop →
      (∀ᶠ d in atTop, F * (K d : ℝ)^2 ≤ Real.log (d : ℝ)/4) →
      (∀ᶠ d in atTop, c d 1 = 0 ∧ ∀ j, |c d j| ≤ 5) →
      (∀ᶠ d in atTop,
        let M := ∑ j : Fin (12*K d + 3), c d j.val ^ 2
        0 < M ∧ γ d * M ≤ 1 - γ d) →
      ∃ e : ℕ → ℝ, e =o[atTop] (fun d => (K d : ℝ)^(-(3 : ℝ))) ∧
        Tendsto (fun d => gaussianSample d (m d) {v |
          let D := 12 * K d + 2
          let f := retained (c d) (K d) D (localizedSizeCutoff C (K d))
          ¬ QFBound (verticalError v (γ d) (K d)
            (properHorizontalPolynomial (activationCoefficients (K d)) D f)) (e d)}) atTop (𝓝 0)

/-- Linear coefficient and vertex budget encompassing the retained input and its path tails. -/
def retainedInputBudget (C : ℝ) : ℝ := max (10000 * (C + 2)) (3 * (10000 * (C + 2)) + 32)

end EllipsoidFitting.Graph.AuxiliaryVertical

end
