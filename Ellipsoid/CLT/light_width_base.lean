import Ellipsoid.CLT.offset_splitting

/-! # Symmetric test matrices after imposing the head equations -/

noncomputable section
open Real
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Separator.Light
open TighterWindow

variable {d m : ℕ}

/-- The unit tests are symmetric, have a small operator norm, and kill every
centered measurement on the head. Paper: Proposition 3.13 (related estimate). -/
def tests (v : Fin m → Fin d → ℝ) (H : Finset (Fin m)) : Set (MatE d) :=
  {B | ‖B‖ = 1 ∧ (toMat B).IsHermitian ∧ ‖toMat B‖ ≤ 10 / √d ∧
    ∀ i ∈ H, ⟪Offset.feature (v i), B⟫ = (0:ℝ)}

end EllipsoidFitting.CriticalCLT.Separator.Light
