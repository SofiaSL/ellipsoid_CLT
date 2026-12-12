import graph.horizontal.backtrack
import graph.exact_horizontal_chain_labels
import graph.pointed_label_gluing

/-!
# Terminal norm

This module collects the following parts, each in its own section:

- `compensated_collision`: The literal three-part compensated horizontal collision
- `norm_extension`: Exact finite norm coefficient of a compensated backtrack with a tail
- `terminal_norm`: Exact terminal backtrack norm
-/

/-! ## `compensated_collision` -/

section

/-!
# The literal three-part compensated horizontal collision

Keep all nonbacktracking label products, center exactly the matched Hermite
square in a full backtrack, and retain its exact norm contribution. These
are finite sums over the original glued labels, including diagonal entries.
The terminal two-factor case is separate and has no empty injective tail.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape

noncomputable def PairLabeling.entryOf {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) (x : ℝ) (i j : Fin d) : ℝ :=
  if L.leftCircle τ.toShape.left=i ∧ L.rightCircle σ.toShape.right=j then x else 0

theorem PairLabeling.entryOf_add {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) (x y : ℝ) (i j : Fin d) :
    L.entryOf (x+y) i j = L.entryOf x i j+L.entryOf y i j := by
  unfold PairLabeling.entryOf
  split_ifs <;> simp

noncomputable def nonbacktrackFirstCollisionMatrix (τ μ ν : FramedShape)
    {d m : ℕ} (v : Fin m → Fin d → ℝ) : Mat d := fun i j =>
  ∑ L : PairLabeling τ (join μ ν) d m,
    if ¬L.Fresh ∧ ¬L.BacktracksFirst then L.entryWeight v i j else 0

noncomputable def centeredBacktrackFirstMatrix (τ μ ν : FramedShape)
    {d m : ℕ} (v : Fin m → Fin d → ℝ) : Mat d := fun i j =>
  ∑ L : PairLabeling τ (join μ ν) d m,
    if L.BacktracksFirst then L.entryOf (L.backtrackFirstCentered v) i j else 0

noncomputable def normBacktrackFirstMatrix (τ μ ν : FramedShape)
    {d m : ℕ} (v : Fin m → Fin d → ℝ) : Mat d := fun i j =>
  ∑ L : PairLabeling τ (join μ ν) d m,
    if L.BacktracksFirst then L.entryOf
      (μ.toShape.hermiteNorm d * ν.toShape.labelingWeight v
        ((joinRightEmbedding μ ν).square.trans L.rightSquare)
        ((joinRightEmbedding μ ν).circle.trans L.rightCircle)) i j else 0

theorem PairLabeling.backtracksFirst_entry_split {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) (h : L.BacktracksFirst)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    L.entryWeight v i j = L.entryOf (L.backtrackFirstCentered v) i j+
      L.entryOf (μ.toShape.hermiteNorm d * ν.toShape.labelingWeight v
        ((joinRightEmbedding μ ν).square.trans L.rightSquare)
        ((joinRightEmbedding μ ν).circle.trans L.rightCircle)) i j := by
  change L.entryOf (L.weight v) i j = _
  rw [L.backtracksFirst_compensated_split h v,L.entryOf_add]

/-- Exact cancellation/compensation at the actual glued-label level. -/
theorem collisionMatrix_eq_compensated_first (τ μ ν : FramedShape)
    (hτ : 0<τ.squares) {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    collisionMatrix τ (join μ ν) v =
      nonbacktrackFirstCollisionMatrix τ μ ν v+
        centeredBacktrackFirstMatrix τ μ ν v+normBacktrackFirstMatrix τ μ ν v := by
  ext i j
  simp only [collisionMatrix,nonbacktrackFirstCollisionMatrix,
    centeredBacktrackFirstMatrix,normBacktrackFirstMatrix,Matrix.add_apply]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L _
  by_cases hB : L.BacktracksFirst
  · have hF := L.backtracksFirst_not_fresh hτ hB
    simp only [hB,hF,not_true_eq_false,not_false_eq_true,and_false,ite_false,ite_true,zero_add]
    exact L.backtracksFirst_entry_split hB v i j
  · by_cases hF : L.Fresh <;> simp [hB,hF]

noncomputable def nonbacktrackCollisionMatrix (τ μ : FramedShape)
    {d m : ℕ} (v : Fin m → Fin d → ℝ) : Mat d := fun i j =>
  ∑ L : PairLabeling τ μ d m,
    if ¬L.Fresh ∧ ¬L.Backtracks then L.entryWeight v i j else 0

noncomputable def centeredBacktrackMatrix (τ μ : FramedShape)
    {d m : ℕ} (v : Fin m → Fin d → ℝ) : Mat d := fun i j =>
  ∑ L : PairLabeling τ μ d m,
    if L.Backtracks then L.entryOf (L.backtrackCentered v) i j else 0

noncomputable def normBacktrackMatrix (τ μ : FramedShape)
    {d m : ℕ} : Mat d := fun i j =>
  ∑ L : PairLabeling τ μ d m,
    if L.Backtracks then L.entryOf (μ.toShape.hermiteNorm d) i j else 0

theorem PairLabeling.backtracks_entry_split {τ μ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ μ d m) (h : L.Backtracks)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    L.entryWeight v i j = L.entryOf (L.backtrackCentered v) i j+
      L.entryOf (μ.toShape.hermiteNorm d) i j := by
  change L.entryOf (L.weight v) i j = _
  rw [L.backtracks_compensated_split h v,L.entryOf_add]

/-- The terminal split keeps the exact scalar norm part on its actual
diagonal support; the subsequent recurrence subtracts the identity. -/
theorem collisionMatrix_eq_compensated_terminal (τ μ : FramedShape)
    (hτ : 0<τ.squares) {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    collisionMatrix τ μ v = nonbacktrackCollisionMatrix τ μ v+
      centeredBacktrackMatrix τ μ v+normBacktrackMatrix τ μ (d := d) (m := m) := by
  ext i j
  simp only [collisionMatrix,nonbacktrackCollisionMatrix,
    centeredBacktrackMatrix,normBacktrackMatrix,Matrix.add_apply]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L _
  by_cases hB : L.Backtracks
  · have hF := L.backtracks_not_fresh hτ hB
    simp only [hB,hF,not_true_eq_false,not_false_eq_true,and_false,ite_false,ite_true,zero_add]
    exact L.backtracks_entry_split hB v i j
  · by_cases hF : L.Fresh <;> simp [hB,hF]

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `norm_extension` -/

section

/-!
# Exact finite norm coefficient of a compensated backtrack with a tail

The labels on the first matched piece extend the actual tail label. Their
number is a falling factorial on the unused sample and coordinate labels.
The reversed-isomorphism multiplicity is counted exactly once.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape

noncomputable def backtrackExtensionFactor (μ ν : FramedShape) (d m : ℕ) : ℝ :=
  ((m-ν.toShape.squares).descFactorial μ.toShape.squares : ℝ) *
    ((d-ν.toShape.circles).descFactorial (μ.toShape.circles-1) : ℝ)

/-- Exact joint finite label extension count, for any scalar tail weight. -/
theorem sum_joinRight_restriction (μ ν : FramedShape) (d m : ℕ)
    (F : (Fin ν.toShape.squares ↪ Fin m) →
      (Fin ν.toShape.circles ↪ Fin d) → ℝ) :
    (∑ s : Fin (join μ ν).toShape.squares ↪ Fin m,
      ∑ c : Fin (join μ ν).toShape.circles ↪ Fin d,
        F ((joinRightEmbedding μ ν).square.trans s)
          ((joinRightEmbedding μ ν).circle.trans c)) =
      backtrackExtensionFactor μ ν d m * ∑ s, ∑ c, F s c := by
  rw [sum_two_embeddings_restrict]
  simp only [Fintype.card_fin,backtrackExtensionFactor]
  have hs : (join μ ν).toShape.squares-ν.toShape.squares=μ.toShape.squares := by
    change μ.squares+ν.squares-ν.squares=μ.squares
    omega
  have hc : (join μ ν).toShape.circles-ν.toShape.circles=μ.toShape.circles-1 := by
    change μ.interior+ν.interior+1+2-(ν.interior+2)=μ.interior+2-1
    omega
  rw [hs,hc]

/-- The norm sector is exactly a scalar multiple of the untouched tail
matrix, including the finite depletion of both labeling pools. -/
theorem normBacktrackFirstMatrix_eq (τ μ ν : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    normBacktrackFirstMatrix τ μ ν v =
      ((Fintype.card (Iso τ.toShape.transpose μ.toShape) : ℝ) *
        μ.toShape.hermiteNorm d * backtrackExtensionFactor μ ν d m) •
        ν.toShape.matrix v := by
  ext i j
  change (∑ L : PairLabeling τ (join μ ν) d m,
    if L.BacktracksFirst then L.entryOf
      (μ.toShape.hermiteNorm d * ν.toShape.labelingWeight v
        ((joinRightEmbedding μ ν).square.trans L.rightSquare)
        ((joinRightEmbedding μ ν).circle.trans L.rightCircle)) i j else 0) = _
  rw [← sum_subtype_indicator]
  calc
    _ = (Fintype.card (Iso τ.toShape.transpose μ.toShape) : ℝ) *
        ∑ s : Fin (join μ ν).toShape.squares ↪ Fin m,
        ∑ c : Fin (join μ ν).toShape.circles ↪ Fin d,
          μ.toShape.hermiteNorm d *
            (if c ((joinRightEmbedding μ ν).circle ν.toShape.left)=i ∧
                c ((joinRightEmbedding μ ν).circle ν.toShape.right)=j then
              ν.toShape.labelingWeight v ((joinRightEmbedding μ ν).square.trans s)
                ((joinRightEmbedding μ ν).circle.trans c) else 0) := by
      rw [← sum_backtracksFirst_right]
      apply Finset.sum_congr rfl
      intro L _
      unfold PairLabeling.entryOf
      rw [L.val.backtracksFirst_outer_eq_tail_left L.property]
      have hr : (joinRightEmbedding μ ν).circle ν.toShape.right =
          (join μ ν).toShape.right := rfl
      simp only [hr]
      split_ifs <;> simp
    _ = (Fintype.card (Iso τ.toShape.transpose μ.toShape) : ℝ) *
        (μ.toShape.hermiteNorm d * (backtrackExtensionFactor μ ν d m *
          ν.toShape.matrix v i j)) := by
      simp_rw [← Finset.mul_sum]
      congr 2
      exact sum_joinRight_restriction μ ν d m (fun s c =>
        if c ν.toShape.left=i ∧ c ν.toShape.right=j then
          ν.toShape.labelingWeight v s c else 0)
    _ = _ := by simp only [Matrix.smul_apply,smul_eq_mul]; ring

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `terminal_norm` -/

section

/-!
# Exact terminal backtrack norm

The terminal full backtrack returns to its original outer coordinate.
Its exact norm contribution is a scalar multiple of the identity, with
one coordinate fixed and all remaining labels sampled without replacement.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape

def backtrackOfRight {τ μ : FramedShape} {d m : ℕ}
    (e : Iso τ.toShape.transpose μ.toShape)
    (s : Fin μ.toShape.squares ↪ Fin m)
    (c : Fin μ.toShape.circles ↪ Fin d) : PairLabeling τ μ d m where
  leftSquare := e.square.toEmbedding.trans s
  rightSquare := s
  leftCircle := e.circle.toEmbedding.trans c
  rightCircle := c
  glue := by
    change c (e.circle τ.toShape.transpose.left) = c μ.toShape.left
    rw [e.left]

theorem backtrackOfRight_backtracks {τ μ : FramedShape} {d m : ℕ}
    (e : Iso τ.toShape.transpose μ.toShape)
    (s : Fin μ.toShape.squares ↪ Fin m)
    (c : Fin μ.toShape.circles ↪ Fin d) :
    (backtrackOfRight e s c).Backtracks := ⟨e,fun _ => rfl,fun _ => rfl⟩

theorem PairLabeling.backtracks_iso_unique {τ μ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ μ d m) (e f : Iso τ.toShape.transpose μ.toShape)
    (hes : ∀ a, L.leftSquare a=L.rightSquare (e.square a))
    (hec : ∀ b, L.leftCircle b=L.rightCircle (e.circle b))
    (hfs : ∀ a, L.leftSquare a=L.rightSquare (f.square a))
    (hfc : ∀ b, L.leftCircle b=L.rightCircle (f.circle b)) : e=f := by
  apply Iso.ext
  · apply Equiv.ext
    intro a
    exact L.rightSquare.injective ((hes a).symm.trans (hfs a))
  · apply Equiv.ext
    intro b
    exact L.rightCircle.injective ((hec b).symm.trans (hfc b))

noncomputable def backtrackLabelingEquiv (τ μ : FramedShape) (d m : ℕ) :
    {L : PairLabeling τ μ d m // L.Backtracks} ≃
      (Iso τ.toShape.transpose μ.toShape) ×
        ((Fin μ.toShape.squares ↪ Fin m) × (Fin μ.toShape.circles ↪ Fin d)) where
  toFun z := (Classical.choose z.property,(z.val.rightSquare,z.val.rightCircle))
  invFun z := ⟨backtrackOfRight z.1 z.2.1 z.2.2,
    backtrackOfRight_backtracks z.1 z.2.1 z.2.2⟩
  left_inv z := by
    apply Subtype.ext
    apply PairLabeling.ext
    · apply Function.Embedding.ext
      intro a
      exact ((Classical.choose_spec z.property).1 a).symm
    · rfl
    · apply Function.Embedding.ext
      intro b
      exact ((Classical.choose_spec z.property).2 b).symm
    · rfl
  right_inv z := by
    apply Prod.ext
    · exact PairLabeling.backtracks_iso_unique
        (backtrackOfRight z.1 z.2.1 z.2.2) _ z.1
        (Classical.choose_spec (backtrackOfRight_backtracks z.1 z.2.1 z.2.2)).1
        (Classical.choose_spec (backtrackOfRight_backtracks z.1 z.2.1 z.2.2)).2
        (fun _ => rfl) (fun _ => rfl)
    · rfl

theorem sum_backtracks_right (τ μ : FramedShape) (d m : ℕ)
    (F : (Fin μ.toShape.squares ↪ Fin m) → (Fin μ.toShape.circles ↪ Fin d) → ℝ) :
    (∑ L : {L : PairLabeling τ μ d m // L.Backtracks},
      F L.val.rightSquare L.val.rightCircle) =
        (Fintype.card (Iso τ.toShape.transpose μ.toShape) : ℝ) * ∑ s, ∑ c, F s c := by
  calc
    _ = ∑ z : (Iso τ.toShape.transpose μ.toShape) ×
        ((Fin μ.toShape.squares ↪ Fin m) × (Fin μ.toShape.circles ↪ Fin d)),
          F z.2.1 z.2.2 := by
      apply Fintype.sum_equiv (backtrackLabelingEquiv τ μ d m)
      intro L
      rfl
    _ = _ := by simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul]

noncomputable def terminalBacktrackFactor (τ μ : FramedShape) (d m : ℕ) : ℝ :=
  (Fintype.card (Iso τ.toShape.transpose μ.toShape) : ℝ) * μ.toShape.hermiteNorm d *
    (m.descFactorial μ.toShape.squares : ℝ) *
    ((d-1).descFactorial (μ.toShape.circles-1) : ℝ)

/-- Exact finite terminal norm matrix. -/
theorem normBacktrackMatrix_eq (τ μ : FramedShape) {d m : ℕ} :
    normBacktrackMatrix τ μ (d:=d) (m:=m) = terminalBacktrackFactor τ μ d m • (1 : Mat d) := by
  ext i j
  change (∑ L : PairLabeling τ μ d m,
    if L.Backtracks then L.entryOf (μ.toShape.hermiteNorm d) i j else 0) = _
  rw [← sum_subtype_indicator]
  calc
    _ = (Fintype.card (Iso τ.toShape.transpose μ.toShape) : ℝ) *
        ∑ s : Fin μ.toShape.squares ↪ Fin m,
        ∑ c : Fin μ.toShape.circles ↪ Fin d,
          if c μ.toShape.right=i ∧ c μ.toShape.right=j then μ.toShape.hermiteNorm d else 0 := by
      rw [← sum_backtracks_right]
      apply Finset.sum_congr rfl
      intro L _
      unfold PairLabeling.entryOf
      rw [L.val.backtracks_outer_eq L.property]
    _ = _ := by
      by_cases hij : i=j
      · subst j
        simp only [and_self]
        have h : (∑ c : Fin μ.toShape.circles ↪ Fin d,
            if c μ.toShape.right=i then μ.toShape.hermiteNorm d else 0) =
              μ.toShape.hermiteNorm d * ((d-1).descFactorial (μ.toShape.circles-1) : ℝ) := by
          calc
            _ = μ.toShape.hermiteNorm d * ∑ c : Fin μ.toShape.circles ↪ Fin d,
                if c μ.toShape.right=i then (1:ℝ) else 0 := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro c _
              split_ifs <;> simp
            _ = _ := by
              congr 1
              calc
                _ = ∑ c : Fin μ.toShape.circles ↪ Fin d,
                    @ite ℝ (c μ.toShape.right=i) (Classical.propDecidable _) 1 0 := by
                  apply Finset.sum_congr rfl
                  intro c _
                  by_cases hc : c μ.toShape.right=i <;> simp only [hc,ite_true,ite_false]
                _ = _ := by
                  simpa only [Fintype.card_fin] using
                    sum_embeddings_fixed_value (V:=Fin μ.toShape.circles) (C:=Fin d) μ.toShape.right i
        rw [h]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,
          Fintype.card_fin,nsmul_eq_mul,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
          terminalBacktrackFactor]
        ring
      · have h (c : Fin μ.toShape.circles ↪ Fin d) :
            ¬(c μ.toShape.right=i ∧ c μ.toShape.right=j) := by
          rintro ⟨hi,hj⟩
          exact hij (hi.symm.trans hj)
        simp only [h,ite_false,Finset.sum_const_zero, mul_zero,Matrix.smul_apply,
          Matrix.one_apply_ne hij,smul_eq_mul]

end EllipsoidFitting.Graph.HorizontalJoin

end
