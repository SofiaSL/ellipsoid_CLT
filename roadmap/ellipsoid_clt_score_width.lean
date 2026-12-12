import roadmap.ellipsoid_clt_spectral_support
import roadmap.ellipsoid_clt_pilot

/-!
# Width hypothesis for testing a narrow translated section
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral

/-- Accuracy needed on the corrected Gaussian width, expressed on the
scale of the unnormalized Frobenius-standard Gaussian test. -/
def Width {d : ℕ} (T : Set (MatE d)) (W : ℝ) : Prop :=
  ∀ q p : ℝ, |q| ≤ (log d ^ 980)⁻¹ → 0 ≤ p → p ≤ (log d ^ 980)⁻¹ →
    |(∫ g, support T (correctedGOE q p g) ∂stdGaussian (MatE d)) - W| ≤ √d / log d ^ 501

end EllipsoidFitting.CriticalCLT.Offset.Score
