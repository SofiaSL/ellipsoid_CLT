import Mathlib
import Ellipsoid.Library.tighter.comparison_anchor
import Ellipsoid.Library.tighter.efron_stein
import Ellipsoid.Library.tighter.features_regularity

/-! # KS (26), actual side: the variance of the barrier objective via Efron–Stein -/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

variable {d n : ℕ}

theorem integral_chiSq_sub_fourth (d : ℕ) :
    ∫ g, (chiSq d g - d) ^ 4 ∂stdGaussianPi d ≤ 60 * (d : ℝ) ^ 2 := by
  have h := weighted_chisq_fourth (d := d) (fun _ => 1)
  have e : ∀ g : Fin d → ℝ, ∑ k, (1 : ℝ) * (g k ^ 2 - 1) = chiSq d g - d := by
    intro g; simp [chiSq, sum_sub_distrib]
  simp only [e, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact h

end EllipsoidFitting.TighterWindow
