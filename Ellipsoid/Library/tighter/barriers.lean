import Mathlib

/-! # Log-determinant barriers on the trace-`d` slice (KS Lemma 2.8 and the consequence of 2.10) -/

open Matrix Finset

namespace EllipsoidFitting.TighterWindow

/-- Real `d × d` matrices (the parameter and feature space; symmetry is imposed by the domains). -/
abbrev SqMat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d : ℕ}

end EllipsoidFitting.TighterWindow
