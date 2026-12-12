import Ellipsoid.CLT.fourier_correction
import Ellipsoid.CLT.row_truncated

/-! # The radial term in a refined row estimate -/

noncomputable section
open Real Set MeasureTheory ProbabilityTheory
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open TighterWindow RowVariation Spectral

variable {d : ℕ}

/-- Fluctuation of the squared norm in units of the projection energy. -/
def probeDeviation (K : SectionCone (MatE d)) (g : MatE d) :=
  varianceGap (symPart (toMat g))/(probeRadius K g)^2

/-- The contribution of the variance fluctuation after radial averaging. -/
def RadialAverage (K : SectionCone (MatE d)) (u : ℝ) : Prop :=
  ∀ E : Set (MatE d), MeasurableSet E → (stdGaussian (MatE d)).real Eᶜ ≤ 1/(d:ℝ)^12 →
    E ⊆ lengthWindow K →
    let F := fun g => Complex.exp (↑(u/d*K.energy g) * Complex.I) * (probeDeviation K g:ℂ)
    IntegrableOn F E (stdGaussian (MatE d)) ∧
    ‖(∫ g in E, F g ∂stdGaussian (MatE d)) -
      2*Complex.I*u/d*K.characteristic (u/d)‖ ≤ log d^10 / K.dimension

end EllipsoidFitting.CriticalCLT.PilotWidth
