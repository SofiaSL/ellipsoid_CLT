import Ellipsoid.CLT.last_block

/-! # Frobenius size of a trace-one witness -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

variable {d n : ℕ}

/-- Frobenius norm in the normalization where the trace-one identity has size one. -/
def sliceSize (X : Mat d) : ℝ := Real.sqrt ((d : ℝ) * frobInner X X)

theorem sliceSize_sq (X : Mat d) : sliceSize X ^ 2 = (d : ℝ) * frobInner X X :=
  Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (frobInner_self_nonneg X))

theorem one_le_sliceSize (X : Mat d) (ht : X.trace = 1) : 1 ≤ sliceSize X := by
  have h := frobInner_self_nonneg ((d : ℝ) • X - (1 : Mat d))
  rw [frobInner_sub_right, frobInner_comm, frobInner_sub_right,
    frobInner_comm (d := d) (_ - _) 1, frobInner_sub_right,
    frobInner_smul_left, frobInner_comm X, frobInner_smul_left,
    frobInner_smul_left, frobInner_one_right, frobInner_comm 1, frobInner_smul_left,
    frobInner_one_right, frobInner_one_one, ht] at h
  have hd : 0 < (d : ℝ) := by
    by_contra! hn
    have hz : d = 0 := by exact_mod_cast le_antisymm hn (Nat.cast_nonneg d)
    subst d
    simp [Matrix.trace] at ht
  have hl : 1 ≤ (d : ℝ) * frobInner X X := by
    apply le_of_mul_le_mul_left _ hd
    linarith
  exact Real.one_le_sqrt.mpr hl

end EllipsoidFitting.CriticalCLT
