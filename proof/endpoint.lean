import proof.dual
import graph.fixed.cost
import proof.progress
import quantitative.endpoint
import random_matrix.hermite_contractions
import quantitative.quadratic_parameters

/-!
# Endpoint

This module collects the following parts, each in its own section:

- `dual`: The fixed quartic budget supplies the dual graph errors at the endpoint degree.
- `inputs`: Original graph estimates at the two endpoint sample sizes
- `threshold`: Transfer of the fixed-cost construction to all sample sequences
-/

/-! ## `dual` -/

section

/-! The fixed quartic budget supplies the dual graph errors at the endpoint degree. -/

open Filter Topology Asymptotics
open EllipsoidFitting.Quantitative

namespace EllipsoidFitting.Graph.RemainingScaffold
open ProperRecursion VerticalRawEvaluation OriginalEstimatesProof


end EllipsoidFitting.Graph.RemainingScaffold

end

/-! ## `inputs` -/

section

/-! # Original graph estimates at the two endpoint sample sizes -/

open Filter Topology
namespace EllipsoidFitting.Quantitative.CalibratedWitness
open Graph.OriginalEstimatesProof

/-- The fitting sample falls in the aspect-ratio window for the concrete graph estimates. -/
theorem endpointPrimalAdmissible {slack margin : ℕ → ℝ} (P : CalibratedWitness 0 slack margin) :
    AdmissibleFamily 0 1 P.sampleMinus P.aspectMinus := by
  refine ⟨le_rfl, by decide, Eventually.of_forall (fun _ => rfl), ?_⟩
  have hwindow : Tendsto (fun d => P.width * slack d) atTop (𝓝 0) := by
    simpa only [mul_zero] using P.slack_tendsto.const_mul P.width
  filter_upwards [P.parameters, P.eventually_scalar_parameters,
    hwindow.eventually_le_const (by norm_num : (0 : ℝ) < 1/2),
    eventually_gt_atTop (0 : ℕ)] with d hp hs hw hd
  have hminus : (1 - P.width * slack d) * (d : ℝ)^2 / 4 ≤ (P.sampleMinus d : ℝ) :=
    hp.2.2.1
  refine ⟨?_, hs.2.1.trans (by norm_num)⟩
  change 1 / 4 ≤ 2 * (P.sampleMinus d : ℝ) / (d : ℝ)^2
  apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hd : 0 < (d : ℝ)) 2)).mpr
  linarith only [hminus, mul_le_mul_of_nonneg_right hw (sq_nonneg (d : ℝ))]

/-- The refutation sample satisfies the aspect conditions for the same graph family. -/
theorem endpointDualAdmissible {slack margin : ℕ → ℝ} (P : CalibratedWitness 0 slack margin) :
    AdmissibleFamily 0 1 P.samplePlus P.aspectPlus := by
  refine ⟨le_rfl, by decide, Eventually.of_forall (fun _ => rfl), ?_⟩
  filter_upwards [P.eventually_scalar_parameters] with d hs
  exact ⟨by linarith [hs.2.2.1.1], hs.2.2.1.2⟩

end EllipsoidFitting.Quantitative.CalibratedWitness

end

/-! ## `threshold` -/

section

/-! # Transfer of the fixed-cost construction to all sample sequences -/

open Filter Topology Asymptotics
namespace EllipsoidFitting.Quantitative
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion
  EllipsoidFitting.Graph.VerticalTailVariance EllipsoidFitting.Graph.OriginalEstimatesProof
  EllipsoidFitting.Graph.RemainingScaffold

private theorem eventually_radius_budget {e slack : ℕ → ℝ} {c : ℝ}
    (hslack : ∀ᶠ d in atTop, 0 < slack d) (hc : 0 < c) (he : e =o[atTop] slack) :
    ∀ᶠ d in atTop, e d ≤ c * slack d := by
  filter_upwards [he.def hc, hslack] with d hd hε
  simp only [Real.norm_eq_abs, abs_of_pos hε] at hd
  exact (le_abs_self _).trans hd

/-- The actual primal witness gives the positive side of the sharpened threshold
once its approximation conclusions have been established. -/
theorem calibrated_primal_threshold {η : ℝ} {slack margin : ℕ → ℝ}
    (P : CalibratedWitness η slack margin)
    (CP : ConstructionControl η P.sampleMinus P.degree P.size P.aspectMinus P.primalCoefficients slack margin) :
    ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ (1 - P.width * slack d) * (d : ℝ) ^ 2 / 4) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  have hpcal : ∀ᶠ d in atTop,
      (1 - P.width * slack d) * (d : ℝ) ^ 2 / 4 ≤ P.sampleMinus d := by
    filter_upwards [P.parameters] with d hd
    exact hd.2.2.1
  have hpinv : Tendsto (fun d => gaussianSample d (P.sampleMinus d)
      {v | ¬ IsUnit (gramMatrix v).det}) atTop (𝓝 0) := by
    apply tendsto_gaussianSample_gram_singular_of_le (ε := fun _ => 0) tendsto_const_nhds
    filter_upwards [P.parameters] with d hd
    simpa only [add_zero, one_mul] using
      (show (P.sampleMinus d : ℝ) ≤ (d : ℝ) ^ 2 / 4 from hd.2.2.2.1)
  have hpsmall := primalStepRadius_isLittleO slack (b := P.coefficients)
    P.eventually_constant_abs CP.seed_small CP.vertical_small
  have hpbudget := eventually_radius_budget P.slack_pos P.floor_pos
    ((CP.horizon_small.add hpsmall).add CP.boundary_small)
  refine primal_size_threshold_of_errors (fun d => P.width * slack d)
    P.sampleMinus P.degree P.arity P.size P.coefficients P.polynomial
    (fun d => P.floor * slack d) (fun d => 2 + margin d)
    CP.horizonRadius CP.seedRadius CP.verticalRadius CP.boundaryRadius hpcal ?_ ?_
  · filter_upwards [P.parameters, P.eventually_scalar_parameters, hpbudget] with d hp hs hb
    refine ⟨by change P.aspectMinus d ≠ 1; linarith [hs.2.1],
      activationCoefficients_one _, ?_, ?_, hb⟩
    · change 0 < P.constant d
      linarith [hs.2.2.2.2.2.2.1]
    · exact hp.2.2.2.2.2.2.2.2
  · intro i
    fin_cases i
    · exact hpinv
    · exact CP.spectral
    · exact CP.horizon
    · exact CP.seed
    · exact CP.vertical
    · exact CP.boundary




end EllipsoidFitting.Quantitative

end
