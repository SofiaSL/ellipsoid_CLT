import graph.vertical.mp_collision_recurrence

/-!
# Removing the previous root row after its pair contraction

The root of a wrapped labeling is a genuinely fresh sample label.  Summing
its two contracted coordinate labels leaves the fresh-sample part of the
actual lifted constraint product, including every coordinate coincidence.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalRepeatedRowSplit

open WrapProductBridge SeedFirstWrapContractions

private def headTailEquiv (n : ℕ) (α : Type*) :
    (Fin (n + 1) ↪ α) ≃ Σ a : α, {s : Fin n ↪ α // a ∉ Set.range s} where
  toFun S := ⟨S 0, Fin.Embedding.tail S, by
    rintro ⟨b, hb⟩
    have hh := congrArg Fin.val (S.injective hb)
    change (b : ℕ) + 1 = 0 at hh
    omega⟩
  invFun p := Fin.Embedding.cons p.2.val p.2.property
  left_inv S := by
    apply Function.Embedding.ext
    intro b
    refine Fin.cases ?_ (fun r => ?_) b <;> rfl
  right_inv p := by
    rcases p with ⟨a, s, hs⟩
    rfl

private theorem sum_head_tail {n : ℕ} {α : Type*} [Fintype α]
    (F : α → (Fin n ↪ α) → ℝ) :
    (∑ S : Fin (n + 1) ↪ α, F (S 0) (Fin.Embedding.tail S)) =
      ∑ a : α, ∑ s : Fin n ↪ α,
        if a ∉ Set.range s then F a s else 0 := by
  calc
    _ = ∑ p : Σ a : α, {s : Fin n ↪ α // a ∉ Set.range s}, F p.1 p.2.val := by
      apply Fintype.sum_equiv (headTailEquiv n α)
      intro S
      rfl
    _ = ∑ a : α, ∑ s : {s : Fin n ↪ α // a ∉ Set.range s}, F a s.val := by
      rw [Fintype.sum_sigma]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _ = ∑ s ∈ Finset.univ.filter (fun s : Fin n ↪ α => a ∉ Set.range s),
            F a s := by
          exact (Finset.sum_subtype _ (by intro s; simp) _).symm
        _ = _ := by rw [Finset.sum_filter]

/-- The exact fresh-sample part of the lifted constraint product. -/
theorem freshRowLift_add_repeated (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    freshRowLift τ v + repeatedSampleCollision τ v =
      SeedAlgebra.seedOffDiag (liftMap v (constraintMap v (τ.toShape.matrix v))) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [freshRowLift, repeatedSampleCollision, SeedAlgebra.seedOffDiag,
      Matrix.add_apply, ite_true, add_zero]
  · simp only [freshRowLift, repeatedSampleCollision, SeedAlgebra.seedOffDiag,
      Matrix.add_apply, ite_eq_right hij]
    rw [lift_constraint_graph_apply]
    rw [sum_head_tail (fun (a : Fin m) (s : Fin τ.squares ↪ Fin m) =>
      ∑ c : Fin (τ.interior + 2) ↪ Fin d, interaction τ v a s c i j)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases ha : a ∈ Set.range s <;> simp [ha]

/-- Eliminating the previous root preserves all older coordinate collisions. -/
theorem freshRowLift_eq_wrap_add_fresh (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    freshRowLift τ v =
      τ.wrap.toShape.matrix v + freshSampleCoordinateCollision τ v := by
  have hf := freshRowLift_add_repeated τ v
  rw [wrap_matrix_eq_offdiag_lift_constraint_sub,
    wrapCollision_eq_repeated_add_fresh]
  rw [← hf]
  abel

/-- The actual previous-root contraction at arbitrary stem length. -/
theorem rootRepeatedSampleCollision_eq_wrap_add_fresh (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    rootRepeatedSampleCollision τ v =
      rootPairCoefficient τ d •
        (τ.wrap.toShape.matrix v + freshSampleCoordinateCollision τ v) +
      rootPairRemainder τ v := by
  rw [rootRepeatedSampleCollision_eq, freshRowLift_eq_wrap_add_fresh]

end EllipsoidFitting.Graph.VerticalRepeatedRowSplit
