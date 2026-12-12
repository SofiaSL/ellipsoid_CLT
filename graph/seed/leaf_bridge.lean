import graph.product_gaussian_polynomial_ibp
import graph.vertical.raw_evaluation
import linalg.operators

/-!
# The actual seed graph and its first lifted term

Every framed matrix has zero diagonal. At level zero, the actual leaf equals
the off-diagonal lift of η minus explicit boundary-label collisions. Thus this
bridge retains precisely the labels excluded by the graph definition, rather
than identifying an injective graph matrix with an unrestricted product.
It gives no norm bound for the collision term or higher wrap levels.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

theorem FramedShape.matrix_diag_eq_zero (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (i : Fin d) : τ.toShape.matrix v i i = 0 := by
  unfold BipartiteShape.matrix
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro c _
  apply ite_eq_right
  intro h
  have hh := congrArg Fin.val (c.injective (h.1.trans h.2.symm))
  change 0 = 1 at hh
  omega

namespace SeedAlgebra

private noncomputable def leafSquareEquiv (m : ℕ) : (Fin 1 ↪ Fin m) ≃ Fin m where
  toFun s := s 0
  invFun a := ⟨fun _ => a, by
    intro i j _
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega⟩
  left_inv s := by
    apply Function.Embedding.ext
    intro i
    have hi : i = 0 := by apply Fin.ext; have := i.isLt; omega
    rw [hi]
    rfl
  right_inv _ := rfl

private def leafCircleEmbedding {d : ℕ} (i j z : Fin d)
    (hij : i ≠ j) (hzi : z ≠ i) (hzj : z ≠ j) : Fin 3 ↪ Fin d where
  toFun := ![i, j, z]
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

private noncomputable def leafCircleEquiv {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    {c : Fin 3 ↪ Fin d // c 0 = i ∧ c 1 = j} ≃ {z : Fin d // z ≠ i ∧ z ≠ j} where
  toFun c := ⟨c.val 2, by
    constructor
    · intro h
      have hh := c.val.injective (h.trans c.property.1.symm)
      norm_num at hh
    · intro h
      have hh := c.val.injective (h.trans c.property.2.symm)
      norm_num at hh⟩
  invFun z := ⟨leafCircleEmbedding i j z.val hij z.property.1 z.property.2,
    by constructor <;> rfl⟩
  left_inv c := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro a
    fin_cases a
    · change i = c.val 0
      exact c.property.1.symm
    · change j = c.val 1
      exact c.property.2.symm
    · rfl
  right_inv z := by apply Subtype.ext; rfl

private theorem leaf_labelingWeight {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (s : Fin 1 ↪ Fin m) (c : Fin 3 ↪ Fin d) :
    FramedShape.leaf.toShape.labelingWeight v s c =
      v (s 0) (c 0) * v (s 0) (c 1) * (sampleHermite d 2).eval (v (s 0) (c 2)) := by
  change (∏ a : Fin 1, ∏ b : Fin 3,
    (sampleHermite d (if (a : ℕ) = 0 then
      if (b : ℕ) < 2 then 1 else if (b : ℕ) = 2 then 2 else 0 else 0)).eval
        (v (s a) (c b))) = _
  rw [Fin.prod_univ_one, Fin.prod_univ_three]
  norm_num [sampleHermite]
  exact Or.inl (pow_two _)

private theorem sum_leaf_circle {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (a : Fin m) (i j : Fin d) (hij : i ≠ j) :
    (∑ c : Fin 3 ↪ Fin d, if c 0 = i ∧ c 1 = j then
      v a (c 0) * v a (c 1) * (sampleHermite d 2).eval (v a (c 2)) else 0) =
      v a i * v a j * ∑ z ∈ Finset.univ.filter (fun z => z ≠ i ∧ z ≠ j),
        (sampleHermite d 2).eval (v a z) := by
  classical
  calc
    _ = ∑ c : {c : Fin 3 ↪ Fin d // c 0 = i ∧ c 1 = j},
        v a (c.val 0) * v a (c.val 1) * (sampleHermite d 2).eval (v a (c.val 2)) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by intro c; simp) _
    _ = ∑ c : {c : Fin 3 ↪ Fin d // c 0 = i ∧ c 1 = j},
        v a i * v a j * (sampleHermite d 2).eval (v a (c.val 2)) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [c.property.1, c.property.2]
    _ = ∑ z : {z : Fin d // z ≠ i ∧ z ≠ j},
        v a i * v a j * (sampleHermite d 2).eval (v a z.val) := by
      apply Fintype.sum_equiv (leafCircleEquiv i j hij)
      intro c
      rfl
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact (Finset.sum_subtype _ (by intro z; simp)
        (fun z => (sampleHermite d 2).eval (v a z))).symm

/-- An explicit finite fresh-label formula for the actual zero-stem seed. -/
theorem leaf_matrix_apply_of_ne {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (i j : Fin d) (hij : i ≠ j) :
    FramedShape.leaf.toShape.matrix v i j =
      ∑ a : Fin m, v a i * v a j *
        ∑ z ∈ Finset.univ.filter (fun z => z ≠ i ∧ z ≠ j),
          (sampleHermite d 2).eval (v a z) := by
  change (∑ s : Fin 1 ↪ Fin m, ∑ c : Fin 3 ↪ Fin d,
    if c 0 = i ∧ c 1 = j then FramedShape.leaf.toShape.labelingWeight v s c else 0) = _
  simp_rw [leaf_labelingWeight]
  apply Fintype.sum_equiv (leafSquareEquiv m)
  intro s
  exact sum_leaf_circle v (s 0) i j hij

private theorem sum_except_two {d : ℕ} (f : Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    (∑ z ∈ Finset.univ.filter (fun z => z ≠ i ∧ z ≠ j), f z) =
      (∑ z, f z) - f i - f j := by
  classical
  have hfilter : Finset.univ.filter (fun z => z ≠ i ∧ z ≠ j) =
      (Finset.univ.erase i).erase j := by ext z; simp [and_comm]
  rw [hfilter]
  have hi := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ i)
  have hj := Finset.sum_erase_add (s := Finset.univ.erase i) f
    (show j ∈ Finset.univ.erase i by simp [Ne.symm hij])
  linarith

theorem sum_h2_eq_eta {d m : ℕ} (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (a : Fin m) :
    (∑ z : Fin d, (sampleHermite d 2).eval (v a z)) = eta v a := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp only [sampleHermite_two, eval_sub, eval_mul, eval_X, eval_C,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, eta, Pi.sub_apply, Pi.one_apply, constraintMap_apply,
    one_mulVec, dotProduct, pow_two]
  field_simp [hdR]

noncomputable def seedOffDiag {d : ℕ} (X : Mat d) : Mat d :=
  fun i j => if i = j then 0 else X i j

noncomputable def leafBoundaryCollision {d m : ℕ} (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else ∑ a : Fin m, v a i * v a j *
    ((sampleHermite d 2).eval (v a i) + (sampleHermite d 2).eval (v a j))

/-- The excluded boundary labels are a concrete collision correction to L*η. -/
theorem leaf_matrix_eq_offdiag_lift_eta_sub {d m : ℕ} (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) :
    FramedShape.leaf.toShape.matrix v =
      seedOffDiag (liftMap v (eta v)) - leafBoundaryCollision v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [FramedShape.matrix_diag_eq_zero, seedOffDiag, leafBoundaryCollision,
      Matrix.sub_apply, ite_true, sub_self]
  · rw [leaf_matrix_apply_of_ne v i j hij]
    have hlift : (liftMap v (eta v)) i j =
        ∑ a : Fin m, eta v a * (v a i * v a j) := by
      rw [liftMap_apply, Matrix.sum_apply]
      simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    simp only [Matrix.sub_apply, seedOffDiag, leafBoundaryCollision, ite_eq_right hij]
    rw [hlift]
    simp_rw [sum_except_two _ i j hij, sum_h2_eq_eta hd v]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring

/-- This is the actual proper seed truncation at L=0. -/
theorem verticalSeed_zero_eq_offdiag_lift_eta_sub {d m : ℕ} (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) :
    ProperRecursion.verticalSeed v 0 =
      seedOffDiag (liftMap v (eta v)) - leafBoundaryCollision v := by
  unfold ProperRecursion.verticalSeed
  rw [Fin.sum_univ_one]
  simpa only [Fin.val_zero,
    pow_zero, FramedShape.stem, one_smul] using leaf_matrix_eq_offdiag_lift_eta_sub hd v

theorem seedLevel_diag_eq_zero {d m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ) (i : Fin d) :
    VerticalRawEvaluation.seedLevel v l i i = 0 := by
  simp only [VerticalRawEvaluation.seedLevel, Matrix.smul_apply, smul_eq_mul,
    FramedShape.matrix_diag_eq_zero, mul_zero]

theorem verticalSeed_trace_eq_zero {d m : ℕ} (v : Fin m → Fin d → ℝ) (L : ℕ) :
    (ProperRecursion.verticalSeed v L).trace = 0 := by
  rw [VerticalRawEvaluation.verticalSeed_eq_sum, Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro l _
  exact Finset.sum_eq_zero (fun i _ => seedLevel_diag_eq_zero v l i)

theorem rawSeedLeading_trace_eq_zero {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (N : ℕ) :
    (VerticalRawEvaluation.rawSeedLeading v γ N).trace = 0 := by
  unfold VerticalRawEvaluation.rawSeedLeading
  rw [Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro l _
  rw [Matrix.trace_smul]
  have htrace : (VerticalRawEvaluation.seedLevel v l).trace = 0 :=
    Finset.sum_eq_zero (fun i _ => seedLevel_diag_eq_zero v l i)
  rw [htrace, smul_zero]

end SeedAlgebra
end EllipsoidFitting.Graph
