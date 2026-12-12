import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Number of levels in the exterior spectral detector -/

namespace EllipsoidFitting.Quantitative

/-- The terminal degree of the detector outside the target spectral interval. -/
noncomputable def polynomialEscapeLength (K : ℕ → ℕ) (d : ℕ) : ℕ :=
  (12*K d+2) + ⌈8*(12*(K d:ℝ)+2)*Real.log ((d:ℝ)+1)⌉₊

theorem polynomialEscapeLength_ge (K : ℕ → ℕ) (d : ℕ) :
    12*K d+2 ≤ polynomialEscapeLength K d := Nat.le_add_right _ _

end EllipsoidFitting.Quantitative
