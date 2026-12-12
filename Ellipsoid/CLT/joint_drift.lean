import Ellipsoid.CLT.level_free
import Ellipsoid.CLT.level_probe_average
import Ellipsoid.CLT.level_full_loss

/-! # One-sided increment estimates needed for removing the cap -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow
open PilotWidth (inverseWidth)
open PilotWidth.Shift (D)

def DriftEstimate (a : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ {m : ℕ} (l : ℕ) (v : Fin m → Fin d → ℝ),
    (d:ℝ)*log d^900 ≤ D d l → Band a v l →
    let K := free a v l
    let I := ∫ g, increment a K g ∂standardPointLaw d
    I ≤ 2*log d^60*d/K.dimension + 4/(d:ℝ)^6 ∧
    ∀ B : ℝ, 0 ≤ B → TypicalWindow a K B →
      I ≤ -2*Level.drift a/d +
        4*(log d^2*B/d + log d^60*(inverseWidth K)^3) + 4/(d:ℝ)^6

end EllipsoidFitting.CriticalCLT.Level.Free
