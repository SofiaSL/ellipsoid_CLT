import graph.fresh_boundary_pair_contractions
import graph.wrap

/-!
# An exact first-level MP identity for the actual seed graph

The first wrapped leaf equals its actual off-diagonal lifted constraint
product, minus the leading coefficient `1 + γ - 3/d` and four explicit
collision contributions. All boundary coincidences and higher Hermite
factors remain in those contributions. This is a finite algebraic identity,
not a bound on the remaining collisions or a full inverse comparison.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.SeedFirstMPIdentity

open WrapProductBridge WrapTelescope SeedFirstWrapContractions
  FreshBoundaryPairContractions

/-- The leading repeated-row and two boundary-pair contractions extracted
from the actual first seed wrap, with their finite-label correction. -/
theorem first_seed_wrap_identity {d m : ℕ} (hd : d ≠ 0) (hm : 1 ≤ m)
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    FramedShape.leaf.wrap.toShape.matrix v =
      offdiagLiftConstraint v (FramedShape.leaf.toShape.matrix v) -
        (1 + γ - 3 / (d : ℝ)) • FramedShape.leaf.toShape.matrix v -
        (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) •
          SeedAlgebra.leafBoundaryCollision v -
        leafRepeatedRemainder v - boundaryPairRemainder FramedShape.leaf v -
        otherFreshCoordinateCollision FramedShape.leaf v := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hwrap : FramedShape.leaf.wrap.toShape.matrix v =
      offdiagLiftConstraint v (FramedShape.leaf.toShape.matrix v) -
        wrapCollision FramedShape.leaf v :=
    wrap_matrix_eq_offdiag_lift_constraint_sub FramedShape.leaf v
  have hlift : SeedAlgebra.seedOffDiag (liftMap v (eta v)) =
      FramedShape.leaf.toShape.matrix v + SeedAlgebra.leafBoundaryCollision v := by
    rw [SeedAlgebra.leaf_matrix_eq_offdiag_lift_eta_sub hd v]
    abel
  have hpair : boundaryPairCollision FramedShape.leaf v =
      (γ - 2 / (d : ℝ) ^ 2) • FramedShape.leaf.toShape.matrix v +
        boundaryPairRemainder FramedShape.leaf v := by
    have hs : FramedShape.leaf.squares = 1 := rfl
    simpa only [hs, Nat.cast_one, mul_one] using
      boundaryPairCollision_eq_calibrated_symmetric FramedShape.leaf
        FramedShape.leaf_boundarySymmetric v γ
        (show FramedShape.leaf.squares ≤ m from hm) hratio
  have hcoef :
      ((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2 +
          (γ - 2 / (d : ℝ) ^ 2) = 1 + γ - 3 / (d : ℝ) := by
    field_simp [hdR]
    ring
  rw [hwrap, wrapCollision_eq_repeated_add_fresh,
    freshCoordinateCollision_eq_pair_add_other, repeatedSampleCollision_leaf_eq hd v,
    hpair, hlift, ← hcoef]
  simp only [smul_add, add_smul]
  abel

end EllipsoidFitting.Graph.SeedFirstMPIdentity
