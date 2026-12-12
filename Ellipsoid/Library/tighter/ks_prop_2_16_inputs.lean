import Mathlib
import Ellipsoid.Library.tighter.features_regularity

/-! # Inputs of KS Proposition 2.16 (worker A02) -/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.KS216

open EllipsoidFitting.TighterWindow

variable {k N d : ℕ}

theorem memLp_coord_std (p : ℝ≥0∞) (hp : p ≠ ∞) (i : Fin k) :
    MemLp (fun x : Fin k → ℝ => x i) p (stdGaussianPi k) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) p hp).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) i)

theorem integrable_quadForm_std (S : Matrix (Fin k) (Fin k) ℝ) :
    Integrable (fun x : Fin k → ℝ => x ⬝ᵥ (S *ᵥ x)) (stdGaussianPi k) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have h := ((memLp_coord_std 2 (by simp) j).mul (memLp_coord_std 2 (by simp) i) (r := 1))
  have := (h.integrable le_rfl).const_mul (S i j)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply]; ring

theorem integral_quadForm_std {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsHermitian) :
    ∫ x, x ⬝ᵥ (S *ᵥ x) ∂stdGaussianPi k = S.trace := by
  obtain ⟨m1, -⟩ := quadForm_centered_moments (d := k) hS
  have := integral_sub (integrable_quadForm_std S) (integrable_const S.trace)
  rw [m1] at this
  simp at this
  linarith

end EllipsoidFitting.TighterWindow.KS216
