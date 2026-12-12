import Mathlib

/-! # Scalar bookkeeping for the Gaussian gap (GAP_G) and the Gaussian fit (FIT_G) -/

namespace EllipsoidFitting.TighterWindow

open Real

/-- `μ_d = d(d+1)/4 = D_d/2`. -/
noncomputable def muD (d : ℝ) : ℝ := d * (d + 1) / 4

end EllipsoidFitting.TighterWindow
