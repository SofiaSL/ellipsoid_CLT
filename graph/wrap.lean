import graph.seed.leaf_bridge
import graph.trace.overlap
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Wrap

This module collects the following parts, each in its own section:

- `wrap_product_bridge`: One wrap as an actual lifted graph product
- `wrap_telescope`: Exact finite residuals of the actual vertical graph sums
-/

/-! ## `wrap_product_bridge` -/

section

/-!
# One wrap as an actual lifted graph product

Splitting an injective wrapped labeling into its new sample label, old sample
labels, and old circle labels gives exactly the fresh-label part of
`liftMap v (constraintMap v (τ.toShape.matrix v))`. The complementary sum is
kept explicitly, with a single indicator for the union of label collisions.
All factors are the original coordinate products and Hermite polynomials.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.WrapProductBridge

private theorem sum_subtype_eq_dite {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p]
    (F : ∀ a, p a → ℝ) :
    (∑ a : {a // p a}, F a.val a.property) =
      ∑ a, if h : p a then F a h else 0 := by
  calc
    _ = ∑ a : {a // p a}, if h : p a.val then F a.val h else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact (dite_eq_left a.property).symm
    _ = ∑ a ∈ Finset.univ.filter p, if h : p a then F a h else 0 := by
      exact (Finset.sum_subtype (Finset.univ.filter p) (by
        intro a
        constructor
        · exact fun h => (Finset.mem_filter.mp h).2
        · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
          (fun a => if h : p a then F a h else 0)).symm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : p a <;> simp [h]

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
    refine Fin.cases ?_ (fun r => ?_) b
    · rfl
    · rfl
  right_inv p := by
    rcases p with ⟨a, s, hs⟩
    rfl

private theorem sum_embedding_cons {n : ℕ} {α : Type*} [Fintype α]
    (F : (Fin (n + 1) ↪ α) → ℝ) :
    (∑ S, F S) = ∑ a : α, ∑ s : Fin n ↪ α,
      if hs : a ∉ Set.range s then F (Fin.Embedding.cons s hs) else 0 := by
  classical
  calc
    _ = ∑ p : Σ a : α, {s : Fin n ↪ α // a ∉ Set.range s},
        F ((headTailEquiv n α).symm p) := by
      apply Fintype.sum_equiv (headTailEquiv n α)
      intro S
      exact congrArg F ((headTailEquiv n α).symm_apply_apply S).symm
    _ = ∑ a : α, ∑ s : {s : Fin n ↪ α // a ∉ Set.range s},
        F (Fin.Embedding.cons s.val s.property) := by
      rw [Fintype.sum_sigma]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact sum_subtype_eq_dite (fun s : Fin n ↪ α => a ∉ Set.range s)
        (fun s hs => F (Fin.Embedding.cons s hs))

private def prependTwo {n : ℕ} {α : Type*} (c : Fin n ↪ α) (i j : α)
    (hij : i ≠ j) (hi : i ∉ Set.range c) (hj : j ∉ Set.range c) :
    Fin (n + 2) ↪ α :=
  Fin.Embedding.cons (Fin.Embedding.cons c hj) (by
    change i ∉ Set.range (Fin.cons j c)
    rw [Fin.range_cons]
    exact fun h => h.elim hij hi)

/-- Remove the two prescribed outer labels, retaining their exact freshness
conditions on the remaining injective labeling. -/
private def boundaryEmbeddingEquiv (n : ℕ) (α : Type*) (i j : α) (hij : i ≠ j) :
    {C : Fin (n + 2) ↪ α // C 0 = i ∧ C 1 = j} ≃
      {c : Fin n ↪ α // i ∉ Set.range c ∧ j ∉ Set.range c} where
  toFun C := ⟨Fin.Embedding.tail (Fin.Embedding.tail C.val), by
    constructor
    · rintro ⟨b, hb⟩
      have hh := congrArg Fin.val (C.val.injective (hb.trans C.property.1.symm))
      change (b : ℕ) + 1 + 1 = 0 at hh
      omega
    · rintro ⟨b, hb⟩
      have hh := congrArg Fin.val (C.val.injective (hb.trans C.property.2.symm))
      change (b : ℕ) + 1 + 1 = 1 at hh
      omega⟩
  invFun c := ⟨prependTwo c.val i j hij c.property.1 c.property.2,
    by constructor <;> rfl⟩
  left_inv C := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro b
    refine Fin.cases ?_ (fun r => ?_) b
    · change i = C.val 0
      exact C.property.1.symm
    · refine Fin.cases ?_ (fun r => ?_) r
      · change j = C.val 1
        exact C.property.2.symm
      · rfl
  right_inv c := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro b
    rfl

private theorem sum_two_boundary {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (i j : α) (hij : i ≠ j) (F : (Fin (n + 2) ↪ α) → ℝ) :
    (∑ C, if C 0 = i ∧ C 1 = j then F C else 0) =
      ∑ c : Fin n ↪ α, if hc : i ∉ Set.range c ∧ j ∉ Set.range c then
        F (prependTwo c i j hij hc.1 hc.2) else 0 := by
  classical
  calc
    _ = ∑ C : {C : Fin (n + 2) ↪ α // C 0 = i ∧ C 1 = j}, F C.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by intro C; simp) _
    _ = ∑ c : {c : Fin n ↪ α // i ∉ Set.range c ∧ j ∉ Set.range c},
        F (prependTwo c.val i j hij c.property.1 c.property.2) := by
      apply Fintype.sum_equiv (boundaryEmbeddingEquiv n α i j hij)
      intro C
      exact congrArg
        (fun C : {C : Fin (n + 2) ↪ α // C 0 = i ∧ C 1 = j} => F C.val)
        ((boundaryEmbeddingEquiv n α i j hij).symm_apply_apply C).symm
    _ = _ := by
      exact sum_subtype_eq_dite
        (fun c : Fin n ↪ α => i ∉ Set.range c ∧ j ∉ Set.range c)
        (fun c hc => F (prependTwo c i j hij hc.1 hc.2))

private theorem wrap_index_old (τ : FramedShape) (b : Fin τ.squares)
    (u : Fin (τ.interior + 2)) :
    τ.wrap.edge ((b : ℕ) + 1) ((u : ℕ) + 1 + 1) = τ.edge b u := by
  have hb : (b : ℕ) + 1 ≠ 0 := by omega
  have hu : 2 ≤ (u : ℕ) + 1 + 1 := by omega
  have husub : (u : ℕ) + 1 + 1 - 2 = u := by omega
  change (if (b : ℕ) + 1 = 0 then
      if (u : ℕ) + 1 + 1 < 4 then 1 else 0
    else if 2 ≤ (u : ℕ) + 1 + 1 then
      τ.value ((b : ℕ) + 1 - 1) ((u : ℕ) + 1 + 1 - 2) else 0) = τ.edge b u
  simp only [hb, hu, husub, ite_false, ite_true, Nat.add_sub_cancel]
  change (if (b : ℕ) < τ.squares ∧ (u : ℕ) < τ.interior + 2 then
    τ.edge b u else 0) = τ.edge b u
  exact ite_eq_left ⟨b.isLt, u.isLt⟩

private theorem wrap_root_product (τ : FramedShape) {d : ℕ} (x : Fin d → ℝ)
    (C : Fin (τ.interior + 4) ↪ Fin d) :
    (∏ u : Fin (τ.interior + 4),
      (sampleHermite d (τ.wrap.edge 0 u)).eval (x (C u))) =
      x (C 0) * x (C 1) * x (C 2) * x (C 3) := by
  change (∏ u : Fin (τ.interior + 4),
    (sampleHermite d (if (u : ℕ) < 4 then 1 else 0)).eval (x (C u))) = _
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hrest : (∏ u : Fin τ.interior,
      (sampleHermite d
        (if (u.succ.succ.succ.succ : Fin (τ.interior + 4)).val < 4 then 1 else 0)).eval
          (x (C u.succ.succ.succ.succ))) = 1 := by
    apply Finset.prod_eq_one
    intro u _
    have hu : ¬(u.succ.succ.succ.succ : Fin (τ.interior + 4)).val < 4 := by
      change ¬(u : ℕ) + 1 + 1 + 1 + 1 < 4
      omega
    simp only [hu, ite_false, sampleHermite_zero, eval_one]
  rw [hrest]
  norm_num only [sampleHermite, eval_X, Fin.val_zero, Fin.val_succ, mul_one]
  simp only [ite_true, sampleHermite_one, eval_X]
  change x (C 0) * (x (C 1) * (x (C 2) * x (C 3))) =
    x (C 0) * x (C 1) * x (C 2) * x (C 3)
  ring

private theorem wrap_old_row_product (τ : FramedShape) {d : ℕ} (x : Fin d → ℝ)
    (C : Fin (τ.interior + 4) ↪ Fin d) (b : Fin τ.squares) :
    (∏ u : Fin (τ.interior + 4),
      (sampleHermite d (τ.wrap.edge ((b : ℕ) + 1) u)).eval (x (C u))) =
      ∏ u : Fin (τ.interior + 2),
        (sampleHermite d (τ.edge b u)).eval (x (C u.succ.succ)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hzero : τ.wrap.edge ((b : ℕ) + 1) 0 = 0 := by
    simp [FramedShape.wrap]
  have hone : τ.wrap.edge ((b : ℕ) + 1) 1 = 0 := by
    simp [FramedShape.wrap]
  change (sampleHermite d (τ.wrap.edge ((b : ℕ) + 1) 0)).eval (x (C 0)) *
      ((sampleHermite d (τ.wrap.edge ((b : ℕ) + 1) 1)).eval (x (C 1)) *
        ∏ u : Fin (τ.interior + 2),
          (sampleHermite d (τ.wrap.edge ((b : ℕ) + 1) ((u : ℕ) + 1 + 1))).eval
            (x (C u.succ.succ))) = _
  simp only [hzero, hone, sampleHermite_zero, eval_one, one_mul]
  apply Finset.prod_congr rfl
  intro u _
  rw [wrap_index_old]

private noncomputable def oldWeight (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior + 2) ↪ Fin d) : ℝ :=
  ∏ b : Fin τ.squares, ∏ u : Fin (τ.interior + 2),
    (sampleHermite d (τ.edge b u)).eval (v (s b) (c u))

private noncomputable def wrapWeight (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares + 1) ↪ Fin m)
    (C : Fin (τ.interior + 4) ↪ Fin d) : ℝ :=
  ∏ b : Fin (τ.squares + 1), ∏ u : Fin (τ.interior + 4),
    (sampleHermite d (τ.wrap.edge b u)).eval (v (S b) (C u))

private theorem wrapWeight_factorization (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares + 1) ↪ Fin m)
    (C : Fin (τ.interior + 4) ↪ Fin d) :
    wrapWeight τ v S C =
      v (S 0) (C 0) * v (S 0) (C 1) * v (S 0) (C 2) * v (S 0) (C 3) *
        oldWeight τ v (Fin.Embedding.tail S)
          (Fin.Embedding.tail (Fin.Embedding.tail C)) := by
  change (∏ b : Fin (τ.squares + 1), ∏ u : Fin (τ.interior + 4),
    (sampleHermite d (τ.wrap.edge b u)).eval (v (S b) (C u))) = _
  rw [Fin.prod_univ_succ]
  change (∏ u : Fin (τ.interior + 4),
      (sampleHermite d (τ.wrap.edge 0 u)).eval (v (S 0) (C u))) *
    (∏ b : Fin τ.squares, ∏ u : Fin (τ.interior + 4),
      (sampleHermite d (τ.wrap.edge ((b : ℕ) + 1) u)).eval (v (S b.succ) (C u))) = _
  rw [wrap_root_product]
  congr 1
  change (∏ b : Fin τ.squares, ∏ u : Fin (τ.interior + 4),
    (sampleHermite d (τ.wrap.edge ((b : ℕ) + 1) u)).eval (v (S b.succ) (C u))) =
      ∏ b : Fin τ.squares, ∏ u : Fin (τ.interior + 2),
        (sampleHermite d (τ.edge b u)).eval (v (S b.succ) (C u.succ.succ))
  apply Finset.prod_congr rfl
  intro b _
  exact wrap_old_row_product τ (v (S b.succ)) C b

/-- Exact weight factorization of a wrapped injective labeling. -/
theorem wrap_labelingWeight (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares + 1) ↪ Fin m)
    (C : Fin (τ.interior + 4) ↪ Fin d) :
    τ.wrap.toShape.labelingWeight v S C =
      v (S 0) (C 0) * v (S 0) (C 1) * v (S 0) (C 2) * v (S 0) (C 3) *
        τ.toShape.labelingWeight v (Fin.Embedding.tail S)
          (Fin.Embedding.tail (Fin.Embedding.tail C)) :=
  wrapWeight_factorization τ v S C

/-- Freshness is the conjunction of the new sample label and both new
coordinate labels being absent from the old injective labelings. -/
def wrapFresh (τ : FramedShape) {d m : ℕ} (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) : Prop :=
  a ∉ Set.range s ∧ i ∉ Set.range c ∧ j ∉ Set.range c

theorem not_wrapFresh_iff (τ : FramedShape) {d m : ℕ} (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) :
    ¬wrapFresh τ a s c i j ↔
      a ∈ Set.range s ∨ i ∈ Set.range c ∨ j ∈ Set.range c := by
  simp only [wrapFresh, not_and_or, not_not]

noncomputable def interaction (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (a : Fin m) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior + 2) ↪ Fin d) (i j : Fin d) : ℝ :=
  v a i * v a j * v a (c τ.toShape.left) * v a (c τ.toShape.right) *
    τ.toShape.labelingWeight v s c

/-- Actual graph evaluation is exactly the fresh part of the product sum. -/
theorem wrap_matrix_apply_of_ne (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    τ.wrap.toShape.matrix v i j =
      ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
        ∑ c : Fin (τ.interior + 2) ↪ Fin d,
          if wrapFresh τ a s c i j then interaction τ v a s c i j else 0 := by
  change (∑ S : Fin (τ.squares + 1) ↪ Fin m,
    ∑ C : Fin (τ.interior + 4) ↪ Fin d,
      if C 0 = i ∧ C 1 = j then wrapWeight τ v S C else 0) = _
  rw [sum_embedding_cons]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : a ∉ Set.range s
  · rw [dite_eq_left hs]
    change (∑ C : Fin ((τ.interior + 2) + 2) ↪ Fin d,
      if C 0 = i ∧ C 1 = j then wrapWeight τ v (Fin.Embedding.cons s hs) C else 0) = _
    calc
      _ = ∑ c : Fin (τ.interior + 2) ↪ Fin d,
          if hc : i ∉ Set.range c ∧ j ∉ Set.range c then
            wrapWeight τ v (Fin.Embedding.cons s hs)
              (prependTwo c i j hij hc.1 hc.2) else 0 :=
        sum_two_boundary (n := τ.interior + 2) i j hij
          (fun C => wrapWeight τ v (Fin.Embedding.cons s hs) C)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : i ∉ Set.range c ∧ j ∉ Set.range c
        · rw [dite_eq_left hc, ite_eq_left (show wrapFresh τ a s c i j from ⟨hs, hc⟩)]
          rw [wrapWeight_factorization]
          rfl
        · rw [dite_eq_right hc, ite_eq_right (show ¬wrapFresh τ a s c i j from fun h => hc h.2)]
  · rw [dite_eq_right hs]
    symm
    apply Finset.sum_eq_zero
    intro c _
    exact ite_eq_right (fun h => hs h.1)

private theorem constraint_single {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (a : Fin m) (i j : Fin d) :
    constraintMap v (Matrix.single i j 1) a = v a i * v a j := by
  simp only [constraintMap_apply, Matrix.single_mulVec_eq, one_mul,
    dotProduct_smul, dotProduct_single_one, smul_eq_mul]
  ring

/-- Constraint evaluation with the two boundary indicators summed out. -/
theorem constraint_graph_labeling_sum (τ : BipartiteShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (a : Fin m) :
    constraintMap v (τ.matrix v) a =
      ∑ s : Fin τ.squares ↪ Fin m, ∑ c : Fin τ.circles ↪ Fin d,
        v a (c τ.left) * v a (c τ.right) * τ.labelingWeight v s c := by
  rw [OriginalEstimatesProof.graph_matrix_eq_sum_units]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  simp_rw [constraint_single]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The unrestricted sum is the actual lifted constraint product. -/
theorem lift_constraint_graph_apply (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    (liftMap v (constraintMap v (τ.toShape.matrix v))) i j =
      ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
        ∑ c : Fin (τ.interior + 2) ↪ Fin d, interaction τ v a s c i j := by
  rw [liftMap_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  simp_rw [constraint_graph_labeling_sum]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  unfold interaction
  let s' : Fin τ.squares ↪ Fin m := s
  let c' : Fin (τ.interior + 2) ↪ Fin d := c
  change v a (c' τ.toShape.left) * v a (c' τ.toShape.right) *
      τ.toShape.labelingWeight v s' c' * (v a i * v a j) =
    v a i * v a j * v a (c' τ.toShape.left) * v a (c' τ.toShape.right) *
      τ.toShape.labelingWeight v s' c'
  ring

/-- One indicator for the union of the repeated sample-label and coordinate-
label cases. Simultaneous repetitions contribute once. -/
noncomputable def wrapCollision (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if ¬wrapFresh τ a s c i j then interaction τ v a s c i j else 0

theorem wrapCollision_apply_of_ne (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    wrapCollision τ v i j =
      ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
        ∑ c : Fin (τ.interior + 2) ↪ Fin d,
          if a ∈ Set.range s ∨ i ∈ Set.range c ∨ j ∈ Set.range c then
            interaction τ v a s c i j else 0 := by
  simp only [wrapCollision, ite_eq_right hij]
  simp_rw [not_wrapFresh_iff]

/-- The exact one-wrap product bridge, retaining all forbidden labels. -/
theorem wrap_matrix_eq_offdiag_lift_constraint_sub (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    τ.wrap.toShape.matrix v =
      SeedAlgebra.seedOffDiag (liftMap v (constraintMap v (τ.toShape.matrix v))) -
        wrapCollision τ v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [FramedShape.matrix_diag_eq_zero, Matrix.sub_apply,
      SeedAlgebra.seedOffDiag, wrapCollision, ite_true, sub_self]
  · rw [wrap_matrix_apply_of_ne τ v i j hij]
    simp only [Matrix.sub_apply, SeedAlgebra.seedOffDiag, wrapCollision, ite_eq_right hij]
    rw [lift_constraint_graph_apply]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hf : wrapFresh τ a s c i j <;> simp [hf]

end EllipsoidFitting.Graph.WrapProductBridge

end

/-! ## `wrap_telescope` -/

section

/-!
# Exact finite residuals of the actual vertical graph sums

The one-wrap identity telescopes along the actual signed stem matrices.
The collision sum is retained in full: it includes leading contractions as
well as higher Hermite terms. The padded raw-cut identities retain both
endpoint levels, with their distinct existing multipliers. These statements
make no smallness assertion about any collision or terminal term.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.WrapTelescope

open ProperRecursion VerticalRawEvaluation WrapProductBridge

private noncomputable def offDiagonalLinearMap (d : ℕ) : Mat d →ₗ[ℝ] Mat d where
  toFun := SeedAlgebra.seedOffDiag
  map_add' X Y := by
    ext i j
    by_cases hij : i = j <;>
      simp [SeedAlgebra.seedOffDiag, hij, Matrix.add_apply]
  map_smul' c X := by
    ext i j
    by_cases hij : i = j <;>
      simp [SeedAlgebra.seedOffDiag, hij, Matrix.smul_apply]

/-- The actual lifted constraint product, with its diagonal removed. -/
noncomputable def offdiagLiftConstraint {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    Mat d →ₗ[ℝ] Mat d :=
  (offDiagonalLinearMap d).comp ((liftMap v).comp (constraintMap v))

theorem offdiagLiftConstraint_apply {d m : ℕ} (v : Fin m → Fin d → ℝ) (X : Mat d) :
    offdiagLiftConstraint v X = SeedAlgebra.seedOffDiag (liftMap v (constraintMap v X)) :=
  rfl

theorem offdiagLiftConstraint_graph (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    offdiagLiftConstraint v (τ.toShape.matrix v) =
      τ.wrap.toShape.matrix v + wrapCollision τ v := by
  change SeedAlgebra.seedOffDiag (liftMap v (constraintMap v (τ.toShape.matrix v))) = _
  rw [wrap_matrix_eq_offdiag_lift_constraint_sub]
  abel

noncomputable def signedStem {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (τ : FramedShape) (l : ℕ) : Mat d :=
  (-1 : ℝ) ^ l • (FramedShape.stem l τ).toShape.matrix v

noncomputable def signedStemCollision {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (τ : FramedShape) (l : ℕ) : Mat d :=
  (-1 : ℝ) ^ l • wrapCollision (FramedShape.stem l τ) v

/-- One actual signed level produces the next level and its exact collisions. -/
theorem signedStem_next (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (l : ℕ) :
    offdiagLiftConstraint v (signedStem v τ l) =
      -signedStem v τ (l + 1) + signedStemCollision v τ l := by
  unfold signedStem signedStemCollision
  rw [map_smul, offdiagLiftConstraint_graph, smul_add]
  change (-1 : ℝ) ^ l • (FramedShape.wrap (FramedShape.stem l τ)).toShape.matrix v +
      (-1 : ℝ) ^ l • wrapCollision (FramedShape.stem l τ) v =
    -((-1 : ℝ) ^ (l + 1) •
      (FramedShape.wrap (FramedShape.stem l τ)).toShape.matrix v) +
      (-1 : ℝ) ^ l • wrapCollision (FramedShape.stem l τ) v
  rw [pow_succ, mul_smul, neg_one_smul, smul_neg, neg_neg]

private theorem sum_linear_residual {M : Type*} [AddCommGroup M] [Module ℝ M]
    (P : M →ₗ[ℝ] M) (E C : ℕ → M)
    (hrec : ∀ l, P (E l) = -E (l + 1) + C l) (L : ℕ) :
    (∑ l ∈ Finset.range (L + 1), E l) + P (∑ l ∈ Finset.range (L + 1), E l) =
      E 0 - E (L + 1) + ∑ l ∈ Finset.range (L + 1), C l := by
  rw [map_sum, ← Finset.sum_add_distrib]
  calc
    _ = (∑ l ∈ Finset.range (L + 1), (E l - E (l + 1))) +
        ∑ l ∈ Finset.range (L + 1), C l := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [hrec]
      abel
    _ = _ := by rw [Finset.sum_range_sub']

/-- A finite actual stem sum leaves its first omitted level and every
collision term, with no infinite-series or inverse assumption. -/
theorem stem_sum_residual (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (L : ℕ) :
    (∑ l ∈ Finset.range (L + 1), signedStem v τ l) +
        offdiagLiftConstraint v (∑ l ∈ Finset.range (L + 1), signedStem v τ l) =
      τ.toShape.matrix v - signedStem v τ (L + 1) +
        ∑ l ∈ Finset.range (L + 1), signedStemCollision v τ l := by
  have hzero : signedStem v τ 0 = τ.toShape.matrix v := by
    simp only [signedStem, pow_zero, FramedShape.stem, one_smul]
  simpa only [hzero] using sum_linear_residual (offdiagLiftConstraint v)
    (signedStem v τ) (signedStemCollision v τ) (signedStem_next τ v) L

theorem verticalSeed_residual {d m : ℕ} (v : Fin m → Fin d → ℝ) (L : ℕ) :
    verticalSeed v L + offdiagLiftConstraint v (verticalSeed v L) =
      FramedShape.leaf.toShape.matrix v - seedLevel v (L + 1) +
        ∑ l ∈ Finset.range (L + 1), signedStemCollision v FramedShape.leaf l := by
  have hsum : verticalSeed v L =
      ∑ l ∈ Finset.range (L + 1), signedStem v FramedShape.leaf l := by
    rw [verticalSeed_eq_sum]
    rfl
  rw [hsum]
  exact stem_sum_residual FramedShape.leaf v L

/-- The exact collision functional at a vertical level of an arbitrary
finite framed combination. It is not asserted to be a proper graph expansion. -/
noncomputable def verticalCollisionLevel {d m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ) :
    FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun τ => signedStemCollision v τ.wrap l)

theorem verticalLevel_next {d m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ) :
    (offdiagLiftConstraint v).comp (verticalLevel v l) =
      -verticalLevel v (l + 1) + verticalCollisionLevel v l := by
  apply Finsupp.lhom_ext
  intro τ c
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
    verticalLevel, verticalCollisionLevel, Finsupp.linearCombination_single]
  change offdiagLiftConstraint v (c • signedStem v τ.wrap l) =
    -(c • signedStem v τ.wrap (l + 1)) + c • signedStemCollision v τ.wrap l
  rw [map_smul, signedStem_next, smul_add, smul_neg]

theorem properVerticalLift_residual {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) (L : ℕ) :
    properVerticalLift v L H + offdiagLiftConstraint v (properVerticalLift v L H) =
      verticalLevel v 0 H - verticalLevel v (L + 1) H +
        ∑ l ∈ Finset.range (L + 1), verticalCollisionLevel v l H := by
  have hrec (l : ℕ) : offdiagLiftConstraint v (verticalLevel v l H) =
      -verticalLevel v (l + 1) H + verticalCollisionLevel v l H :=
    congrArg (fun K : FramedCombination →ₗ[ℝ] Mat d => K H) (verticalLevel_next v l)
  have hsum : properVerticalLift v L H =
      ∑ l ∈ Finset.range (L + 1), verticalLevel v l H := by
    rw [properVerticalLift_eq_sum, LinearMap.sum_apply]
  rw [hsum]
  exact sum_linear_residual (offdiagLiftConstraint v)
    (fun l => verticalLevel v l H) (fun l => verticalCollisionLevel v l H) hrec L

private theorem residual_add_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (P : M →ₗ[ℝ] M) (X Y Z : M) (a b : ℝ) :
    (X + a • Y + b • Z) + P (X + a • Y + b • Z) =
      (X + P X) + a • (Y + P Y) + b • (Z + P Z) := by
  simp only [map_add, map_smul, smul_add]
  abel

/-- Both padded raw seed endpoints retain their original multipliers and
their full lifted residuals. -/
theorem rawSeedLeading_residual {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (hγ : γ ≠ 1) (L : ℕ) :
    rawSeedLeading v γ (L + 2) +
        offdiagLiftConstraint v (rawSeedLeading v γ (L + 2)) =
      (FramedShape.leaf.toShape.matrix v - seedLevel v (L + 1) +
        ∑ l ∈ Finset.range (L + 1), signedStemCollision v FramedShape.leaf l) +
      firstTailMultiplier γ •
        (seedLevel v (L + 1) + offdiagLiftConstraint v (seedLevel v (L + 1))) +
      secondTailMultiplier γ •
        (seedLevel v (L + 2) + offdiagLiftConstraint v (seedLevel v (L + 2))) := by
  rw [rawSeedLeading_eq v γ hγ L, residual_add_smul, verticalSeed_residual]

/-- The same two explicit raw endpoints for every actual finite horizontal
graph combination. -/
theorem rawVerticalLeading_residual {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (hγ : γ ≠ 1) (H : FramedCombination) (L : ℕ) :
    rawVerticalLeading v γ (L + 2) H +
        offdiagLiftConstraint v (rawVerticalLeading v γ (L + 2) H) =
      (verticalLevel v 0 H - verticalLevel v (L + 1) H +
        ∑ l ∈ Finset.range (L + 1), verticalCollisionLevel v l H) +
      firstTailMultiplier γ •
        (verticalLevel v (L + 1) H +
          offdiagLiftConstraint v (verticalLevel v (L + 1) H)) +
      secondTailMultiplier γ •
        (verticalLevel v (L + 2) H +
          offdiagLiftConstraint v (verticalLevel v (L + 2) H)) := by
  rw [rawVerticalLeading_eq v γ hγ L]
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [residual_add_smul, properVerticalLift_residual]

end EllipsoidFitting.Graph.WrapTelescope

end
