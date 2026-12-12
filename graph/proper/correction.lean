import graph.proper.orbit_deficit_allocation
import graph.k2.unit_scalar_envelope
import graph.vertical.tail_variance
import graph.size_witness

/-!
# Correction

This module collects the following parts, each in its own section:

- `orbit_full_deficit_allocation`: Actual coefficient allocation including the full leading step word
- `correction`: Exact correction identities for the proper horizontal/vertical operations
-/

/-! ## `orbit_full_deficit_allocation` -/

section

/-!
# Actual coefficient allocation including the full leading step word

The external two-per-block factor is multiplied into the numerical radius,
while the inverse-orbit count and ordinary row code retain exponential base
two in the unmatched cost. Only polynomial decoder metadata H is external.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.ProperOrbitCoefficientMass
open Quantitative ProperRecursion NonnegativeMoments

theorem actual_full_coefficient_fiber_le_geometric_radius
    (f : DerivationTree →₀ ℝ) (hf : Separated f)
    {γ A d h H E : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 f ≤ A)
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hH0 : 0 ≤ H) (hmetadata : (4*h)^100 ≤ d)
    {T Dv p u δ R : ℕ} (hT : 3*T ≤ Dv) (hR : R ≤ 28*T*δ)
    (hH : H * (R+1 : ℝ) ≤ h^δ)
    (hnoise : (3 : ℝ)^(3*Dv) / Real.sqrt d ≤ E/2) :
    (2 : ℝ)^(2*p+u) * ((H / d^δ) * (leadingVariance γ f ^ p *
      (∑ w ∈ CostConstrainedWords.supportedWordsWithinCost f u R, discountedWord γ f w))) ≤
      (1/4 : ℝ)^δ * (2 * Real.sqrt (leadingVariance γ f) + E*A)^(2*p+u) := by
  have hmass := supported_joint_paired_sum_le_cost_two_min f hf hγ0 hγ1 hA hL1 p u R
  have hcoef : 0 ≤ H / d^δ := div_nonneg hH0 (pow_nonneg (zero_le_one.trans hd) _)
  have hbound := K2UnitScalarEnvelope.full_leading_factor_geometric_bound hd hh hmetadata hT
    (by omega : u ≤ 2*p+u) hR hA (Real.sqrt_nonneg (leadingVariance γ f)) hH hnoise
  have hexp : 2*p+u-u = 2*p := by omega
  rw [hexp] at hbound
  calc
    _ ≤ (2 : ℝ)^(2*p+u) * ((H / d^δ) * ((R+1 : ℝ) *
        min (A^u * Real.sqrt (leadingVariance γ f)^(2*p))
          ((2 : ℝ)^R * Real.sqrt (leadingVariance γ f)^(2*p+u)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hcoef) (by positivity)
    _ = (2 : ℝ)^(2*p+u) * ((H*(R+1 : ℝ) / d^δ) *
        min (A^u * Real.sqrt (leadingVariance γ f)^(2*p))
          ((2 : ℝ)^R * Real.sqrt (leadingVariance γ f)^(2*p+u))) := by ring
    _ ≤ _ := hbound

end EllipsoidFitting.Graph.ProperOrbitCoefficientMass

end

/-! ## `correction` -/

section

/-!
# Exact correction identities for the proper horizontal/vertical operations

The evaluated proper step is the seed plus the vertical lift of the proper
horizontal polynomial (`evaluate_step_eq_lifted_polynomial`). Consequently the
primal and dual step errors are exactly combinations of the original seed and
vertical approximation errors. The latter are defined on arbitrary finite graph
combinations, independently of the hereditary cutoff. The identities below
neither assume nor assert their probabilistic bounds.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative VerticalRawEvaluation VerticalTailVariance

/-- The full nonlinear horizontal expression may be passed to the original
linear vertical operation before evaluation.

Paper: Quantitative-sharpening note §6 (iv): first-exit cancellation and witness split. -/
theorem evaluate_step_eq_lifted_polynomial {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b : ℕ → ℝ) (hb : b 1 = 0) (L D S : ℕ) :
    evaluate v (step b L D S) = b 0 • verticalSeed v L +
      properVerticalLift v L (properHorizontalPolynomial b D (retained b L D S)) := by
  have hstep : step b L D S =
      ∑ l ∈ Finset.range (L + 1), pathLevel b D (retained b L D S) l := by
    ext t
    exact (sum_pathLevel_apply b L D (retained b L D S) t).symm
  rw [hstep, map_sum, verticalSeed_eq_sum, properVerticalLift_eq_sum, LinearMap.sum_apply,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun l _ => evaluate_pathLevel v b hb D _ l)

/-- A constant adjustment and common positive-arity scaling leave the
horizontal polynomial unchanged apart from that common scalar. -/
theorem properHorizontalPolynomial_scale_nonconstant (b c : ℕ → ℝ) (ρ : ℝ) (D : ℕ)
    (f : DerivationTree →₀ ℝ) (hc : ∀ j, 2 ≤ j → c j = ρ * b j) :
    properHorizontalPolynomial c D f = ρ • properHorizontalPolynomial b D f := by
  simp only [properHorizontalPolynomial, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hc j.val (Finset.mem_filter.mp hj).2, mul_smul]

/-- The original proper MP seed minus the actual affine base matrix. -/
noncomputable def seedError {d m : ℕ} (v : Fin m → Fin d → ℝ) (L : ℕ) : Mat d :=
  verticalSeed v L - calR v

/-- The error of the proper vertical map on an arbitrary finite input.
The plus sign agrees with the corrected primal convention in `linalg/defs.lean`. -/
noncomputable def verticalError {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (H : FramedCombination) : Mat d :=
  properVerticalLift v L H + corrPrimal v γ (evaluateFramed v H)

/-- The primal step error is exactly the seed error and a single application
of the original vertical error.

Paper: Quantitative-sharpening note §6 (iv): first-exit cancellation and witness split. -/
theorem primalStepError_eq_seed_vertical {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (b : ℕ → ℝ) (hb : b 1 = 0) (L D S : ℕ) :
    let H := properHorizontalPolynomial b D (retained (fun j => -b j) L D S)
    primalStepError v γ (b 0) (evaluateFramed v H) (fun j => -b j) L D S =
      -(b 0 • seedError v L + verticalError v γ L H) := by
  dsimp only
  unfold primalStepError
  rw [evaluate_step_eq_lifted_polynomial v (fun j => -b j) (by simp [hb]),
    properHorizontalPolynomial_scale_nonconstant b (fun j => -b j) (-1) D _
      (fun j _ => (neg_one_mul (b j)).symm), map_smul, neg_one_smul, neg_smul]
  unfold seedError verticalError
  rw [smul_sub]
  abel

theorem primalStepError_bound {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (b : ℕ → ℝ) (hb : b 1 = 0) (L D S : ℕ) {eSeed eVertical : ℝ}
    (hseed : QFBound (seedError v L) eSeed)
    (hvertical : QFBound (verticalError v γ L
      (properHorizontalPolynomial b D (retained (fun j => -b j) L D S))) eVertical) :
    QFBound (primalStepError v γ (b 0)
      (evaluateFramed v (properHorizontalPolynomial b D (retained (fun j => -b j) L D S)))
      (fun j => -b j) L D S) (|b 0| * eSeed + eVertical) := by
  rw [primalStepError_eq_seed_vertical v γ b hb]
  exact ((hseed.smul (b 0)).add hvertical).neg

/-- The dual error follows from the same primitive vertical operation and
the exact bounded scalar relation between the two correction maps.

Paper: Quantitative-sharpening note §6 (iv): first-exit cancellation and witness split. -/
theorem dualStepError_eq_seed_vertical {d m : ℕ} (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (C c : ℝ)
    (b bDual : ℕ → ℝ) (hb : bDual 1 = 0) (hzero : bDual 0 = C * c)
    (hscale : ∀ j, 2 ≤ j → bDual j = dualRatio γ * b j) (L D S : ℕ) :
    let H := properHorizontalPolynomial b D (retained bDual L D S)
    dualStepError v γ C c (evaluateFramed v H) bDual L D S =
      (C * c) • seedError v L + dualRatio γ • verticalError v γ L H := by
  dsimp only
  unfold dualStepError
  rw [evaluate_step_eq_lifted_polynomial v bDual hb, hzero,
    properHorizontalPolynomial_scale_nonconstant b bDual (dualRatio γ) D _ hscale,
    map_smul, corrDual_eq_neg_dualRatio_smul_corrPrimal v hγ0 hγ1]
  unfold seedError verticalError
  rw [smul_sub, smul_add, neg_smul]
  abel

theorem dualStepError_bound {d m : ℕ} (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (C c : ℝ)
    (b bDual : ℕ → ℝ) (hb : bDual 1 = 0) (hzero : bDual 0 = C * c)
    (hscale : ∀ j, 2 ≤ j → bDual j = dualRatio γ * b j) (L D S : ℕ)
    {eSeed eVertical : ℝ} (hseed : QFBound (seedError v L) eSeed)
    (hvertical : QFBound (verticalError v γ L
      (properHorizontalPolynomial b D (retained bDual L D S))) eVertical) :
    QFBound (dualStepError v γ C c
      (evaluateFramed v (properHorizontalPolynomial b D (retained bDual L D S))) bDual L D S)
      (|C * c| * eSeed + |dualRatio γ| * eVertical) := by
  rw [dualStepError_eq_seed_vertical v hγ0 hγ1 C c b bDual hb hzero hscale]
  exact (hseed.smul (C * c)).add (hvertical.smul (dualRatio γ))

end EllipsoidFitting.Graph.ProperRecursion

end
