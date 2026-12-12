import graph.size_threshold
import graph.construction.moments
import graph.original.rates

/-! # The complete hereditary construction from the original uniform inputs

`ConstructionControl` collects the approximation conclusions for the actual
retained coefficient vector that the final witnesses consume: negligible horizon,
seed, vertical, and boundary radii, and vanishing failure probabilities for the
retained spectral, horizon, seed, vertical, and first-exit estimates. It is an
intermediate result, not an original probability assumption.

`constructionControl_of_original` proves it. All retained, horizon, horizontal,
seed, vertical, and first-exit estimates are specializations of the original
uniform graph estimates and their original quantitative rates. The remaining
premises are proved scalar calibration and hereditary-truncation facts. No new
size-specific probabilistic estimate is an input to this assembly.
-/

open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative VerticalTailVariance

/-- Approximation conclusions for the actual retained coefficient vector `c d`
at degree `K d` and size cutoff `S d`, as consumed by the final primal and dual
witnesses.

Paper: Quantitative-sharpening note §8: application of the original estimates. -/
structure ConstructionControl (η : ℝ) (m K S : ℕ → ℕ) (γ : ℕ → ℝ)
    (c : ℕ → ℕ → ℝ) (slack : ℕ → ℝ := sharpenedSlack η)
    (margin : ℕ → ℝ := degreeAdjustedMargin η) where
  horizonRadius : ℕ → ℝ
  seedRadius : ℕ → ℝ
  verticalRadius : ℕ → ℝ
  boundaryRadius : ℕ → ℝ
  horizon_small : horizonRadius =o[atTop] slack
  seed_small : seedRadius =o[atTop] slack
  vertical_small : verticalRadius =o[atTop] slack
  boundary_small : boundaryRadius =o[atTop] slack
  spectral : Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
    (evaluate v (retained (c d) (K d) (12 * K d + 2) (S d)))
    (2 + margin d)}) atTop (𝓝 0)
  horizon : Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
    (horizonErr (activationCoefficients (K d) 0) (positiveLocalizedActivation (K d))
      (evaluate v (retained (c d) (K d) (12 * K d + 2) (S d)))
      (evaluateFramed v (properHorizontalPolynomial (activationCoefficients (K d))
        (12 * K d + 2) (retained (c d) (K d) (12 * K d + 2) (S d)))))
    (horizonRadius d)}) atTop (𝓝 0)
  seed : Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
    (seedError v (K d)) (seedRadius d)}) atTop (𝓝 0)
  vertical : Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
    (verticalError v (γ d) (K d)
      (properHorizontalPolynomial (activationCoefficients (K d)) (12 * K d + 2)
        (retained (c d) (K d) (12 * K d + 2) (S d)))) (verticalRadius d)}) atTop (𝓝 0)
  boundary : Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
    (evaluate v (residual (c d) (K d) (12 * K d + 2) (S d)))
    (boundaryRadius d)}) atTop (𝓝 0)


end EllipsoidFitting.Graph.ProperRecursion
