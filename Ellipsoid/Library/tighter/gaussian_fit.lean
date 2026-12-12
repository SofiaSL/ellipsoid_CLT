import Mathlib
import Ellipsoid.Library.tighter.gaussian_scalars
import Ellipsoid.Library.tighter.gaussian_spectral

/-! # FIT_G: the well-conditioned Gaussian fit, deterministic part -/

open Matrix

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

/-- The positive part `Z₊`. -/
noncomputable def posPart {Z : Mat d} (hZ : Z.IsHermitian) : Mat d :=
  specMat hZ fun i => max (hZ.eigenvalues i) 0

/-- `frobInner (c • A) B = c * frobInner A B` and in the other slot. -/
theorem frobInner_smul_right (A B : Mat d) (c : ℝ) : frobInner A (c • B) = c * frobInner A B := by
  simp only [frobInner_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [Matrix.smul_apply, smul_eq_mul]; ring

theorem frobInner_smul_left (A B : Mat d) (c : ℝ) : frobInner (c • A) B = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_right, frobInner_comm]

end EllipsoidFitting.TighterWindow
