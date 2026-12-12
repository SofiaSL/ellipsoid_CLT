import graph.vertical.fresh.row_lift
import graph.fresh_boundary_pair_contractions
import graph.wrap

/-!
# A finite MP recurrence for actual vertical graphs

The previous root contraction and the two boundary matchings are extracted
from the literal injective-label sum.  Every deeper repeated row, every higher
Hermite factor, and every other coordinate collision remains explicit.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalRepeatedRowSplit

open WrapProductBridge WrapTelescope SeedFirstWrapContractions
  FreshBoundaryPairContractions

noncomputable def boundaryPairCoefficient (τ : FramedShape) (d : ℕ) (γ : ℝ) : ℝ :=
  γ - (2 * τ.squares : ℝ) / (d : ℝ) ^ 2

noncomputable def verticalContractionRemainder (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d :=
  rootPairRemainder τ v + nonrootRepeatedSampleCollision τ v +
    rootPairCoefficient τ d •
      (boundaryPairRemainder τ v + otherFreshCoordinateCollision τ v) +
    boundaryPairRemainder τ.wrap v + otherFreshCoordinateCollision τ.wrap v

/-- Before imposing symmetry on the initial horizontal input, retain both
actual boundary orientations of that input. -/
theorem actual_wrap_mp_recurrence_general (τ : FramedShape)
    {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hm : τ.squares + 1 ≤ m) (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    τ.wrap.wrap.toShape.matrix v =
      offdiagLiftConstraint v (τ.wrap.toShape.matrix v) -
        (rootPairCoefficient τ d + boundaryPairCoefficient τ.wrap d γ) •
          τ.wrap.toShape.matrix v -
        (rootPairCoefficient τ d * (γ / 2 - (τ.squares : ℝ) / (d : ℝ) ^ 2)) •
          (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) -
        verticalContractionRemainder τ v := by
  have hp := boundaryPairCollision_eq_calibrated τ v γ
    (by omega : τ.squares ≤ m) hratio
  have hw := boundaryPairCollision_eq_calibrated_symmetric τ.wrap
    (FramedShape.wrap_boundarySymmetric τ) v γ
    (show τ.wrap.squares ≤ m from hm) hratio
  change boundaryPairCollision τ.wrap v =
    boundaryPairCoefficient τ.wrap d γ • τ.wrap.toShape.matrix v +
      boundaryPairRemainder τ.wrap v at hw
  rw [wrap_matrix_eq_offdiag_lift_constraint_sub,
    wrapCollision_eq_repeated_add_fresh, repeated_wrap_eq_root_add_nonroot,
    rootRepeatedSampleCollision_eq_wrap_add_fresh,
    freshCoordinateCollision_eq_pair_add_other τ,
    freshCoordinateCollision_eq_pair_add_other τ.wrap, hp, hw]
  change SeedAlgebra.seedOffDiag (liftMap v (constraintMap v (τ.wrap.toShape.matrix v))) -
    ((rootPairCoefficient τ d •
      (τ.wrap.toShape.matrix v +
        ((γ / 2 - (τ.squares : ℝ) / (d : ℝ) ^ 2) •
          (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) + boundaryPairRemainder τ v +
          otherFreshCoordinateCollision τ v)) + rootPairRemainder τ v +
        nonrootRepeatedSampleCollision τ v) +
      (boundaryPairCoefficient τ.wrap d γ • τ.wrap.toShape.matrix v +
        boundaryPairRemainder τ.wrap v + otherFreshCoordinateCollision τ.wrap v)) = _
  simp only [verticalContractionRemainder, smul_add, add_smul, mul_smul]
  change offdiagLiftConstraint v (τ.wrap.toShape.matrix v) - _ = _
  abel

/-- This is an identity of the actual matrices, with exact finite-label
coefficients.  It is not a norm assumption on the remaining collisions. -/
theorem actual_wrap_mp_recurrence (τ : FramedShape) (hτ : τ.BoundarySymmetric)
    {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hm : τ.squares + 1 ≤ m) (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    τ.wrap.wrap.toShape.matrix v =
      offdiagLiftConstraint v (τ.wrap.toShape.matrix v) -
        (rootPairCoefficient τ d + boundaryPairCoefficient τ.wrap d γ) •
          τ.wrap.toShape.matrix v -
        (rootPairCoefficient τ d * boundaryPairCoefficient τ d γ) •
          τ.toShape.matrix v - verticalContractionRemainder τ v := by
  have hp := boundaryPairCollision_eq_calibrated_symmetric τ hτ v γ
    (by omega : τ.squares ≤ m) hratio
  have hw := boundaryPairCollision_eq_calibrated_symmetric τ.wrap
    (FramedShape.wrap_boundarySymmetric τ) v γ
    (show τ.wrap.squares ≤ m from hm) hratio
  change boundaryPairCollision τ v =
    boundaryPairCoefficient τ d γ • τ.toShape.matrix v + boundaryPairRemainder τ v at hp
  change boundaryPairCollision τ.wrap v =
    boundaryPairCoefficient τ.wrap d γ • τ.wrap.toShape.matrix v +
      boundaryPairRemainder τ.wrap v at hw
  rw [wrap_matrix_eq_offdiag_lift_constraint_sub,
    wrapCollision_eq_repeated_add_fresh, repeated_wrap_eq_root_add_nonroot,
    rootRepeatedSampleCollision_eq_wrap_add_fresh,
    freshCoordinateCollision_eq_pair_add_other τ,
    freshCoordinateCollision_eq_pair_add_other τ.wrap, hp, hw]
  change SeedAlgebra.seedOffDiag (liftMap v (constraintMap v (τ.wrap.toShape.matrix v))) -
    ((rootPairCoefficient τ d •
      (τ.wrap.toShape.matrix v +
        (boundaryPairCoefficient τ d γ • τ.toShape.matrix v + boundaryPairRemainder τ v +
          otherFreshCoordinateCollision τ v)) + rootPairRemainder τ v +
        nonrootRepeatedSampleCollision τ v) +
      (boundaryPairCoefficient τ.wrap d γ • τ.wrap.toShape.matrix v +
        boundaryPairRemainder τ.wrap v + otherFreshCoordinateCollision τ.wrap v)) = _
  simp only [verticalContractionRemainder, smul_add, add_smul, mul_smul]
  change offdiagLiftConstraint v (τ.wrap.toShape.matrix v) - _ = _
  abel

/-- Finite-label corrections relative to the dimension-free MP recurrence. -/
noncomputable def verticalMPError (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ) : Mat d :=
  (1 + γ - (rootPairCoefficient τ d + boundaryPairCoefficient τ.wrap d γ)) •
      τ.wrap.toShape.matrix v +
    (γ - rootPairCoefficient τ d * boundaryPairCoefficient τ d γ) •
      τ.toShape.matrix v - verticalContractionRemainder τ v

/-- The usual MP recurrence plus the explicit actual finite-label error. -/
theorem actual_wrap_mp_recurrence_with_error (τ : FramedShape)
    (hτ : τ.BoundarySymmetric) {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hm : τ.squares + 1 ≤ m) (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    τ.wrap.wrap.toShape.matrix v =
      offdiagLiftConstraint v (τ.wrap.toShape.matrix v) -
        (1 + γ) • τ.wrap.toShape.matrix v - γ • τ.toShape.matrix v +
        verticalMPError τ v γ := by
  rw [actual_wrap_mp_recurrence τ hτ v γ hm hratio]
  simp only [verticalMPError, sub_smul, add_smul]
  abel

end EllipsoidFitting.Graph.VerticalRepeatedRowSplit
