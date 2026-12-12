import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Aligning a Gaussian intercept and a contrast

Two reflections put the intercept on the last coordinate and its orthogonal
residual on the first. The second reflection fixes the aligned intercept.
-/

open scoped InnerProductSpace
open Submodule

namespace EllipsoidFitting.CriticalCLT

theorem align_two_vectors {m : ℕ} (hm : 2 ≤ m) (p q : EuclideanSpace ℝ (Fin m))
    (_hp : p ≠ 0) (ho : ⟪p, q⟫_ℝ = 0) :
    ∃ U : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m),
      U p = EuclideanSpace.single ⟨m-1, by omega⟩ ‖p‖ ∧
      U q = EuclideanSpace.single ⟨0, by omega⟩ ‖q‖ := by
  let i : Fin m := ⟨m-1, by omega⟩
  let j : Fin m := ⟨0, by omega⟩
  let x : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i ‖p‖
  let y : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j ‖q‖
  let R := reflection (ℝ ∙ (p - x))ᗮ
  have hr : R p = x := reflection_sub (by simp [x])
  let S := reflection (ℝ ∙ (R q - y))ᗮ
  have hs : S (R q) = y := reflection_sub (by simp [y])
  have hji : j ≠ i := by unfold j i; intro h; have := congrArg Fin.val h; simp at this; omega
  have hy : ⟪y, x⟫_ℝ = 0 := by
    simp [y, x, EuclideanSpace.inner_single_left, hji]
  have hx : S x = x := by
    apply reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, hy, ← hr,
      R.inner_map_map, real_inner_comm, ho, sub_zero]
  exact ⟨R.trans S, by change S (R p) = x; rw [hr, hx], hs⟩

end EllipsoidFitting.CriticalCLT
