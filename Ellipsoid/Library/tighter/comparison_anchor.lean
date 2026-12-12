import Mathlib
import Ellipsoid.Library.tighter.barriers
import Ellipsoid.Library.tighter.chi_square_norm
import Ellipsoid.Library.tighter.model_bridge

/-! # Discharging `KSAnchorMean` (actual features) and the integrability side conditions -/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

variable {d n : ℕ}

theorem integrable_chiSq_sub_pow (d k : ℕ) :
    Integrable (fun g => (chiSq d g - d) ^ k) (stdGaussianPi d) := by
  have : (fun g => (chiSq d g - d) ^ k) =
      fun g => ∑ j ∈ range (k + 1), chiSq d g ^ j * (-(d : ℝ)) ^ (k - j) * (k.choose j) := by
    funext g; rw [sub_eq_add_neg, add_pow]
  rw [this]
  exact integrable_finsetSum _ fun j _ =>
    ((integrable_chiSq_pow d j).mul_const _).mul_const _

instance secondCountable_sqMat : SecondCountableTopology (SqMat d) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

end EllipsoidFitting.TighterWindow
