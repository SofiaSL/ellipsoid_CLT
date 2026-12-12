import Mathlib
import Ellipsoid.Library.quantitative.activation

/-! # Uniform contraction from coefficient convergence -/

open scoped BigOperators Topology
open Filter MeasureTheory Polynomial Real

namespace EllipsoidFitting.Quantitative

/-- The odd ReLU coefficients after the linear coefficient vanish. -/
theorem chebCoeff_outerF_odd (k : ℕ) : chebCoeff outerF (2 * k + 3) = 0 := by
  rw [chebCoeff_outerF_half_integral]
  have hpoint (θ : ℝ) :
      cos θ * sin θ * sin ((((2 * k + 3 : ℕ) : ℝ) + 1) * θ) =
      (cos ((2 * (k : ℝ) + 2) * θ) - cos ((2 * (k : ℝ) + 6) * θ)) / 4 := by
    push_cast
    have e₁ : (2 * (k : ℝ) + 2) * θ = ((2 * k + 3) + 1) * θ - 2 * θ := by ring
    have e₂ : (2 * (k : ℝ) + 6) * θ = ((2 * k + 3) + 1) * θ + 2 * θ := by ring
    rw [e₁, e₂, cos_sub, cos_add, sin_two_mul]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hc₁ : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  have hc₂ : 2 * (k : ℝ) + 6 ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun θ => cos θ) hc₁,
    intervalIntegral.integral_comp_mul_left (fun θ => cos θ) hc₂,
    integral_cos, integral_cos]
  have hs₁ : sin ((2 * (k : ℝ) + 2) * (π / 2)) = 0 := by
    rw [show (2 * (k : ℝ) + 2) * (π / 2) = (k + 1 : ℕ) * π by push_cast; ring,
      sin_nat_mul_pi]
  have hs₂ : sin ((2 * (k : ℝ) + 6) * (π / 2)) = 0 := by
    rw [show (2 * (k : ℝ) + 6) * (π / 2) = (k + 3 : ℕ) * π by push_cast; ring,
      sin_nat_mul_pi]
  simp [hs₁, hs₂]


end EllipsoidFitting.Quantitative
