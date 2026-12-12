import roadmap.ellipsoid_clt_row_truncated
import roadmap.ellipsoid_clt_fourier_correction

/-!
# The two scalar terms in a refined row estimate

The fluctuation of the squared Gaussian norm enters linearly after
integration along a ray. The error in the signed polynomial depends
only on finitely many mixed moments and can be estimated separately
in different ranges of the pilot.
-/

noncomputable section
open Real Set MeasureTheory ProbabilityTheory
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open TighterWindow RowVariation Spectral

variable {d : ℕ}

/-- The signed quartic correction after removal of the limiting
polynomial. Paper: Successive sections, Section 6, equation (15). -/
def polynomialGap (K : SectionCone (MatE d)) (g : MatE d) (t u : ℝ) :=
  let A := argument (endpointMatrix K g) (symPart (toMat g)) t (line u)
  ‖angularR A t + (angularP A t)^2/2 -
    signedPolynomial (2*√2/(3*π)) 4 (line u) ↑(t*probeRadius K g)‖

/-- Fluctuation of the squared norm in units of the projection energy. -/
def probeDeviation (K : SectionCone (MatE d)) (g : MatE d) :=
  varianceGap (symPart (toMat g))/(probeRadius K g)^2

/-- Central polynomial test for a single probe. -/
def GapBound (K : SectionCone (MatE d)) (g : MatE d) (B : ℝ) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) (cutoffTime K), ∀ u : ℝ, |u| ≤ log d → polynomialGap K g t u ≤ B

/-- Only a polynomial test remains after imposing the universal power
and projection length estimates on a probe. -/
def TypicalGap (K : SectionCone (MatE d)) (B : ℝ) : Prop :=
  ∃ D : Set (MatE d), MeasurableSet D ∧ (stdGaussian (MatE d)).real Dᶜ ≤ 1/(d:ℝ)^18 ∧
    ∀ g ∈ D, |‖K.proj g‖-√K.dimension| ≤ log d+10 → PurePowers g → DirectionalPowers K g →
      GapBound K g B

/-- The contribution of the variance fluctuation after radial averaging. -/
def RadialAverage (K : SectionCone (MatE d)) (u : ℝ) : Prop :=
  ∀ E : Set (MatE d), MeasurableSet E → (stdGaussian (MatE d)).real Eᶜ ≤ 1/(d:ℝ)^12 →
    E ⊆ lengthWindow K →
    let F := fun g => Complex.exp (↑(u/d*K.energy g) * Complex.I) * (probeDeviation K g:ℂ)
    IntegrableOn F E (stdGaussian (MatE d)) ∧
    ‖(∫ g in E, F g ∂stdGaussian (MatE d)) -
      2*Complex.I*u/d*K.characteristic (u/d)‖ ≤ log d^10 / K.dimension

end EllipsoidFitting.CriticalCLT.PilotWidth
