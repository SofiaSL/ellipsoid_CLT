import definitions
import proof.polynomial.vertical.endpoint

/-!
# Consequences of the polynomial certificate estimates

These declarations retain the certificate API for modules that use the
primal and dual constructions directly.
-/

open Filter Topology

namespace EllipsoidFitting

/-- Below the lower edge of the polynomial window, including equality, independent Gaussian
points lie on a common centered ellipsoid with probability tending to one. -/
theorem sharpened_threshold_positive :
    ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop,
        m d ≤ d ^ 2 / 4 - (d : ℝ) ^ (2 - 1 / 67 : ℝ)) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) :=
  fun m hm =>
    Quantitative.polynomialWitness.positive_of_vertical_estimate
      Quantitative.polynomialWitness.primalVerticalComparison m
      (hm.mono fun _ h => by simpa [Quantitative.polynomialWindowConstant] using h)

/-- Above the upper edge of the polynomial window, including equality, independent Gaussian
points lie on a common centered ellipsoid with probability tending to zero. -/
theorem sharpened_threshold_negative :
    ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop,
        d ^ 2 / 4 + (d : ℝ) ^ (2 - 1 / 67 : ℝ) ≤ m d) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) :=
  fun m hm =>
    Quantitative.polynomialWitness.negative_of_vertical_estimate
      Quantitative.polynomialWitness.dualVerticalComparison m
      (hm.mono fun _ h => by simpa [Quantitative.polynomialWindowConstant] using h)

end EllipsoidFitting
