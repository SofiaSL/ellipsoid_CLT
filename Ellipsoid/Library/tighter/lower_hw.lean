import Mathlib
import Ellipsoid.Library.tighter.exactification
import Ellipsoid.Library.tighter.quadratic_form_matrix
import Ellipsoid.Library.tighter.rate_asymptotics

/-! # Discharging the leave-one-out Hanson–Wright hypothesis (worker A03) -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal BigOperators

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d n : ℕ}

theorem frobInner_vecMulVec_vecMulVec (g : Fin d → ℝ) :
    frobInner (vecMulVec g g) (vecMulVec g g) = (g ⬝ᵥ g) ^ 2 := by
  rw [frobInner_vecMulVec_self, vecMulVec_mulVec]
  simp [dotProduct_smul, sq]

section RowEvent

variable {m : ℕ} (k : Fin m) (D : Set (Mat d)) (β ε ρ T : ℝ) (t : Set (Mat d × ℝ))

end RowEvent

theorem norm_sq_event_subset {d : ℕ} :
    {x : Fin d → ℝ | ¬ x ⬝ᵥ x ≤ 2 * d} ⊆
      {x | 2 * Real.sqrt (frobInner (1 : Mat d) 1) * Real.sqrt (d / 8) + 2 * 1 * (d / 8) <
        |x ⬝ᵥ ((1 : Mat d) *ᵥ x) - (1 : Mat d).trace|} := by
  intro x hx
  simp only [Set.mem_ofPred_eq, not_le] at hx ⊢
  rw [frobInner_one_one, one_mulVec, trace_one, Fintype.card_fin]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : Real.sqrt d * Real.sqrt (d / 8) ≤ 3 / 8 * d := by
    rw [← Real.sqrt_mul hd0]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  rw [abs_of_pos (by linarith)]
  nlinarith

end EllipsoidFitting.TighterWindow
