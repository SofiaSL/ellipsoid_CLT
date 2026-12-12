import Mathlib
import Ellipsoid.Library.tighter.gaussian_fit
import Ellipsoid.Library.tighter.gaussian_rotation

/-! # The Gaussian matrix design and Gaussian widths -/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- `d × d` matrices with the Frobenius inner product. -/
abbrev MatE (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

variable {d : ℕ}

/-- The matrix of a vector of `MatE d`. -/
def toMat (x : MatE d) : Mat d := Matrix.of fun i j => x (i, j)

/-- The vector of a matrix. -/
def ofMat (R : Mat d) : MatE d := toLp 2 fun p => R p.1 p.2

@[simp] theorem toMat_ofMat (R : Mat d) : toMat (ofMat R) = R := by
  ext i j; rfl

@[simp] theorem ofMat_toMat (x : MatE d) : ofMat (toMat x) = x := by
  ext p; rfl

theorem inner_ofMat (x : MatE d) (R : Mat d) : ⟪x, ofMat R⟫ = frobInner (toMat x) R := by
  rw [frobInner_eq_sum, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [toMat, ofMat, of_apply, RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  simp [mul_comm]

theorem norm_sq_ofMat (R : Mat d) : ‖ofMat R‖ ^ 2 = frobInner R R := by
  rw [← real_inner_self_eq_norm_sq, inner_ofMat, toMat_ofMat]

theorem continuous_toMat : Continuous (toMat (d := d)) := by
  unfold toMat
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (PiLp.continuous_apply 2 _ (i, j))

/-- The symmetric part `(A + Aᵀ)/2`. -/
noncomputable def symPart (A : Mat d) : Mat d := (1 / 2 : ℝ) • (A + Aᵀ)

theorem frobInner_symPart (A : Mat d) {R : Mat d} (hR : R.IsSymm) :
    frobInner (symPart A) R = frobInner A R := by
  simp only [frobInner_eq_sum, symPart, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  have hRt : ∀ i j, R i j = R j i := fun i j => by
    have := congrFun (congrFun hR j) i; simpa [transpose_apply] using this
  have : ∑ i, ∑ j, A j i * R i j = ∑ i, ∑ j, A i j * R i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [hRt]
  rw [show (∑ i, ∑ j, 1 / 2 * (A i j + A j i) * R i j) =
      1 / 2 * (∑ i, ∑ j, A i j * R i j) + 1 / 2 * (∑ i, ∑ j, A j i * R i j) by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring, this]
  ring

/-- The Gaussian width `w(T) = E sup_{v ∈ T} ⟨g, v⟩`. -/
noncomputable def gaussWidth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (T : Set E) : ℝ :=
  ∫ g, sSup ((fun v => ⟪g, v⟫) '' T) ∂(stdGaussian E)

theorem posSemidef_iff_loewnerLB_zero {R : Mat d} : R.PosSemidef ↔ LoewnerLB R 0 := by
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  simp [LoewnerLB]

end EllipsoidFitting.TighterWindow
