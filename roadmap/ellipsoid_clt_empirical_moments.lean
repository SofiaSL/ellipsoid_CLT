import roadmap.ellipsoid_clt_empirical

/-!
# The three moments needed for the polynomial edge comparison
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow

def goeMomentEstimate : Prop :=
  ∀ k : ℕ, ∀ᶠ d : ℕ in atTop,
    let η := (log d ^ k)⁻¹
    (stdGaussian (MatE d)).real {g |
      (∃ i, 2+η < |goeSpectrum g i|) ∨ η < |(∑ i, goeSpectrum g i) / d| ∨
      η < |(∑ i, goeSpectrum g i ^ 2) / d - 1| ∨ η < |(∑ i, goeSpectrum g i ^ 3) / d|} ≤
      1/(d:ℝ)^12
end EllipsoidFitting.CriticalCLT.Spectral
