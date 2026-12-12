import Mathlib

/-! # Scalar parameters of the tighter window (worker A05) -/

open Real

namespace EllipsoidFitting.TighterWindow

/-- `L(d) = log (e · max 1 d)`. For `d ≥ 1` this is `log (e d) = 1 + log d`; the `max` only fixes
the convention at `d = 0`. -/
noncomputable def logScale (d : ℕ) : ℝ := Real.log (Real.exp 1 * max 1 (d : ℝ))

theorem logScale_eq_one_add {d : ℕ} (hd : 1 ≤ d) : logScale d = 1 + Real.log d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold logScale
  rw [max_eq_right hd', Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]

theorem logScale_eq_log {d : ℕ} (hd : 1 ≤ d) : logScale d = Real.log (Real.exp 1 * d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold logScale
  rw [max_eq_right hd']

section UpperAlgebra

variable {β d L : ℝ}

end UpperAlgebra

section LowerAlgebra

variable {β d L : ℝ}

end LowerAlgebra

section Rpow

variable {d L : ℝ}

end Rpow

end EllipsoidFitting.TighterWindow
