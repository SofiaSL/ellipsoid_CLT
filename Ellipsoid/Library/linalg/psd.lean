import Mathlib
import Ellipsoid.Library.linalg.operators

/-! # Psd -/

section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ} (v : Fin m → Fin d → ℝ)

end EllipsoidFitting

end

section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Polynomial
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d : ℕ}

/-- `x ⬝ᵥ x ≥ 0` for real vectors. -/
lemma dot_self_nonneg (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simpa using dotProduct_star_self_nonneg x

theorem QFBound.zero {e : ℝ} (he : 0 ≤ e) : QFBound (0 : Mat d) e :=
  ⟨isSymm_zero, fun x => by simpa using mul_nonneg he (dot_self_nonneg x)⟩

theorem QFBound.add {E F : Mat d} {e f : ℝ} (hE : QFBound E e) (hF : QFBound F f) :
    QFBound (E + F) (e + f) := by
  refine ⟨hE.1.add hF.1, fun x => ?_⟩
  rw [add_mulVec, dotProduct_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hE.2 x) (hF.2 x))

theorem QFBound.neg {E : Mat d} {e : ℝ} (hE : QFBound E e) : QFBound (-E) e := by
  refine ⟨hE.1.neg, fun x => ?_⟩
  rw [neg_mulVec, dotProduct_neg, abs_neg]
  exact hE.2 x

theorem QFBound.sub {E F : Mat d} {e f : ℝ} (hE : QFBound E e) (hF : QFBound F f) :
    QFBound (E - F) (e + f) := by
  rw [sub_eq_add_neg]
  exact hE.add hF.neg

theorem QFBound.smul {E : Mat d} {e : ℝ} (hE : QFBound E e) (c : ℝ) :
    QFBound (c • E) (|c| * e) := by
  refine ⟨hE.1.smul c, fun x => ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hE.2 x) (abs_nonneg c)

theorem QFBound.mono {E : Mat d} {e f : ℝ} (hE : QFBound E e) (hef : e ≤ f) : QFBound E f :=
  ⟨hE.1, fun x => (hE.2 x).trans (mul_le_mul_of_nonneg_right hef (dot_self_nonneg x))⟩

end EllipsoidFitting

end
