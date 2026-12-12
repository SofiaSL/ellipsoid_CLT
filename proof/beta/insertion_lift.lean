import proof.beta.insertion
import proof.lift.pattern_order
import graph.offdiag.schur.retained.insertion_lift_transfer

/-!
# Insertion lift

This module collects the following parts, each in its own section:

- `insertion_lift`: The Hermite patterns of the trace-free diagonal lift
- `insertion_lift_expansion`: The exact expansion of `A(Tz)` into diagonal-lift patterns
-/

/-! ## `insertion_lift` -/

section

/-!
# The Hermite patterns of the trace-free diagonal lift

The sample and output circles are chosen by the existing `Pattern` type. The final
choice records the circle carrying the second Hermite polynomial; it may be any
existing circle, including either new output, or one additional fresh circle.
The coefficient at the source's distinguished circle is `1 - 1/d`; at every
other circle it is `-1/d`. Thus the trace correction is part of the same finite
expansion, with its extra inverse power of `d` retained explicitly.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion

variable {d m : ℕ}

/-- The ordinary lift pattern, followed by the target of the `h₂` factor. -/
abbrev ATPattern (σ : BipartiteShape) :=
  Σ π : Pattern σ, Option (Fin (decorated σ π).shape.circles)

/-- A decorated shape with a sample and one second-Hermite target. The two
degree-one decorations are its output boundaries. -/
structure ATDecorated where
  shape : BipartiteShape
  sq : Fin shape.squares
  target : Fin shape.circles

/-- Add an isolated circle exactly when the `h₂` target is fresh. -/
def atDecorated (σ : BipartiteShape) (π : ATPattern σ) : ATDecorated :=
  match π.2 with
  | none => ⟨(decorated σ π.1).shape.addCircle, (decorated σ π.1).sq,
      (0 : Fin ((decorated σ π.1).shape.circles + 1))⟩
  | some c => ⟨(decorated σ π.1).shape, (decorated σ π.1).sq, c⟩

/-- The two degree-one factors are the output coordinates. -/
def atDec (σ : BipartiteShape) (π : ATPattern σ) :
    Fin 2 → Fin (atDecorated σ π).shape.circles :=
  ![(atDecorated σ π).shape.left, (atDecorated σ π).shape.right]

/-- The source's distinguished circle in the ordinary decorated shape. -/
def atSourceCircle (σ : BipartiteShape) (π : Pattern σ) :
    Fin (decorated σ π).shape.circles := (decorated σ π).dec 2

/-- The coefficient from the coordinate projector `I - d⁻¹ 11ᵀ`. -/
noncomputable def atTraceCoeff (σ : BipartiteShape) (d : ℕ) (π : ATPattern σ) : ℝ :=
  if π.2 = some (atSourceCircle σ π.1) then 1 - 1 / (d : ℝ) else -1 / (d : ℝ)

/-- The trace branch has one additional lowering in the power of `d`. -/
def atTraceLoss (σ : BipartiteShape) (π : ATPattern σ) : ℕ :=
  if π.2 = some (atSourceCircle σ π.1) then 0 else 1

/-- The pattern's unlinearized contribution. Equal output circles are killed
by the off-diagonal projection. -/
noncomputable def atMatrix (σ : BipartiteShape) (π : ATPattern σ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  atTraceCoeff σ d π • SeedAlgebra.seedOffDiag
    ((atDecorated σ π).shape.h2dmatrix (atDecorated σ π).sq
      (atDecorated σ π).target (atDec σ π) v)

/-- First absorb `h₂`, then the two output factors. -/
def atRow (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    Fin (atDecorated σ π).shape.circles → ℕ :=
  linIndex 2 (h2Row ((atDecorated σ π).shape.index (atDecorated σ π).sq)
    (atDecorated σ π).target β) (atDec σ π) b

def atRaw (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    BipartiteShape :=
  (atDecorated σ π).shape.setRow (atDecorated σ π).sq (atRow σ π β b)

noncomputable def atShape (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : BipartiteShape := (atRaw σ π β b).prune

/-- The exact coefficient, including the projector, Hermite linearization,
off-diagonal projection and falling-factorial pruning factors. -/
noncomputable def atCoeff (σ : BipartiteShape) (d m : ℕ) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : ℝ :=
  if (atDecorated σ π).shape.left = (atDecorated σ π).shape.right then 0 else
    atTraceCoeff σ d π *
      h2Coeff d ((atDecorated σ π).shape.index (atDecorated σ π).sq
        (atDecorated σ π).target) β *
      linCoeff d 2 (h2Row ((atDecorated σ π).shape.index (atDecorated σ π).sq)
        (atDecorated σ π).target β) (atDec σ π) b *
      ((atRaw σ π β b).pruneFactor d m : ℝ)

theorem atRaw_index_self (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (w : Fin (atRaw σ π β b).circles) :
    (atRaw σ π β b).index (atDecorated σ π).sq w = atRow σ π β b w :=
  ite_eq_left rfl

theorem atRaw_index_of_ne (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (u : Fin (atRaw σ π β b).squares)
    (w : Fin (atRaw σ π β b).circles) (hu : u ≠ (atDecorated σ π).sq) :
    (atRaw σ π β b).index u w = (atDecorated σ π).shape.index u w :=
  ite_eq_right hu

theorem atRow_of_ne (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (w : Fin (atDecorated σ π).shape.circles)
    (hc : w ≠ (atDecorated σ π).target)
    (hL : w ≠ (atDecorated σ π).shape.left)
    (hR : w ≠ (atDecorated σ π).shape.right) :
    atRow σ π β b w = (atDecorated σ π).shape.index (atDecorated σ π).sq w := by
  rw [atRow, linIndex_of_forall_ne 2 _ _ b w
    (Fin.forall_fin_two.mpr ⟨hL.symm, hR.symm⟩), h2Row, Function.update_of_ne hc]

theorem seedOffDiag_h2dmatrix_of_left_eq (ρ : BipartiteShape) (u : Fin ρ.squares)
    (a : Fin ρ.circles) {k : ℕ} (D : Fin k → Fin ρ.circles)
    (h : ρ.left = ρ.right) (v : Fin m → Fin d → ℝ) :
    SeedAlgebra.seedOffDiag (ρ.h2dmatrix u a D v) = 0 := by
  ext i j
  simp only [SeedAlgebra.seedOffDiag, Matrix.zero_apply]
  split_ifs with hij
  · rfl
  · refine Finset.sum_eq_zero (fun s _ => Finset.sum_eq_zero (fun c _ => ?_))
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hij (h1.symm.trans ((congrArg c h).trans h2))

theorem seedOffDiag_h2dmatrix_of_left_ne (ρ : BipartiteShape) (u : Fin ρ.squares)
    (a : Fin ρ.circles) {k : ℕ} (D : Fin k → Fin ρ.circles)
    (h : ρ.left ≠ ρ.right) (v : Fin m → Fin d → ℝ) :
    SeedAlgebra.seedOffDiag (ρ.h2dmatrix u a D v) = ρ.h2dmatrix u a D v := by
  ext i j
  simp only [SeedAlgebra.seedOffDiag]
  split_ifs with hij
  · subst hij
    symm
    refine Finset.sum_eq_zero (fun s _ => Finset.sum_eq_zero (fun c _ => ?_))
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact h (c.injective (h1.trans h2.symm))
  · rfl

/-- Each pattern expands exactly into twelve pruned Hermite shapes. -/
theorem atMatrix_eq_terms (σ : BipartiteShape) (π : ATPattern σ)
    (v : Fin m → Fin d → ℝ) :
    atMatrix σ π v = ∑ β : Fin 3, ∑ b : Fin 2 → Bool,
      atCoeff σ d m π β b • (atShape σ π β b).matrix v := by
  by_cases h : (atDecorated σ π).shape.left = (atDecorated σ π).shape.right
  · rw [atMatrix, seedOffDiag_h2dmatrix_of_left_eq _ _ _ _ h, smul_zero]
    simp [atCoeff, h]
  · rw [atMatrix, seedOffDiag_h2dmatrix_of_left_ne _ _ _ _ h, h2dmatrix_eq_terms,
      Finset.smul_sum]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    change atTraceCoeff σ d π • ((_ : ℝ) • (atRaw σ π β b).matrix v) = _
    rw [matrix_eq_prune (atRaw σ π β b) v, smul_smul, smul_smul]
    simp only [atCoeff, ite_eq_right h, atShape]
    congr 1
    ring

/-- Nonzero terms have distinct boundaries and valid Hermite choices. -/
theorem at_valid_of_coeff_ne_zero (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (hc : atCoeff σ d m π β b ≠ 0) :
    (atDecorated σ π).shape.left ≠ (atDecorated σ π).shape.right ∧
      β.val ≤ (atDecorated σ π).shape.index (atDecorated σ π).sq
        (atDecorated σ π).target ∧
      LinValid 2 (h2Row ((atDecorated σ π).shape.index (atDecorated σ π).sq)
        (atDecorated σ π).target β) (atDec σ π) b := by
  have hLR : (atDecorated σ π).shape.left ≠ (atDecorated σ π).shape.right := by
    intro h
    exact hc (by simp [atCoeff, h])
  simp only [atCoeff, ite_eq_right hLR] at hc
  refine ⟨hLR, ?_, ?_⟩
  · by_contra h
    exact hc (by rw [h2Coeff_eq_zero_of_lt (not_le.mp h), mul_zero, zero_mul, zero_mul])
  · by_contra h
    exact hc (by rw [linCoeff_eq_zero_of_not_valid d _ _ _ h, mul_zero, zero_mul])

theorem atShape_left_ne_right (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (hc : atCoeff σ d m π β b ≠ 0) :
    (atShape σ π β b).left ≠ (atShape σ π β b).right := by
  have hLR := (at_valid_of_coeff_ne_zero σ π β b hc).1
  intro h
  have hh := congrArg ((atRaw σ π β b).keptCircles.orderEmbOfFin rfl) h
  dsimp only [atShape] at hh
  rw [orderEmbOfFin_keptCircles_prune_left, orderEmbOfFin_keptCircles_prune_right] at hh
  exact hLR hh

/-- The distinguished pattern has a fresh sample, fresh outputs and the `h₂`
factor at the old diagonal circle. -/
def betaPattern (σ : BipartiteShape) : ATPattern σ :=
  ⟨(none, none, none), some (atSourceCircle σ (none, none, none))⟩

/-- The concrete beta gadget, before the harmless renumbering from pruning. -/
def betaRaw (σ : BipartiteShape) : BipartiteShape :=
  atRaw σ (betaPattern σ) 0 (fun _ => true)

noncomputable def betaShape (σ : BipartiteShape) : BipartiteShape :=
  (betaRaw σ).prune

theorem atTraceCoeff_betaPattern (σ : BipartiteShape) (d : ℕ) :
    atTraceCoeff σ d (betaPattern σ) = 1 - 1 / (d : ℝ) := by
  simp [atTraceCoeff, betaPattern]

theorem atTraceLoss_betaPattern (σ : BipartiteShape) :
    atTraceLoss σ (betaPattern σ) = 0 := by
  simp [atTraceLoss, betaPattern]

theorem atShape_betaPattern (σ : BipartiteShape) :
    atShape σ (betaPattern σ) 0 (fun _ => true) = betaShape σ := rfl

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `insertion_lift_expansion` -/

section

/-! # The exact expansion of `A(Tz)` into diagonal-lift patterns -/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion CompressedLiftGram GramRankOne

variable {d m : ℕ}

/-- The coordinate vector represented by a diagonal shape. -/
noncomputable def shapeDiagonal (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) : Fin d → ℝ :=
  fun i => σ.matrix v i i

noncomputable def diagonalLift (v : Fin m → Fin d → ℝ) (z : Fin d → ℝ) : Mat d :=
  offdiagLift v (traceFreeDiagonalCoordinates v *ᵥ z)

theorem traceFreeDiagonalCoordinates_apply_eq_h2_sub (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) (s : Fin m) (a : Fin d) :
    traceFreeDiagonalCoordinates v s a = (sampleHermite d 2).eval (v s a) -
      (1 / (d : ℝ)) * ∑ c : Fin d, (sampleHermite d 2).eval (v s c) := by
  change traceFreeDiagonalCoordinate v s a = _
  rw [traceFreeDiagonalCoordinate_eq_centered_square_sub_mean hd]
  simp only [RetainedLift.centeredSquareCoordinate_eq_hermite_two, one_div]

/-- The sample/output pattern before the centered-square target is split. -/
noncomputable def atOutputMatrix (σ : BipartiteShape) (π : Pattern σ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑ s : Fin (decorated σ π).shape.squares ↪ Fin m,
    ∑ c : Fin (decorated σ π).shape.circles ↪ Fin d,
      if c (decorated σ π).shape.left = i ∧ c (decorated σ π).shape.right = j then
        v (s (decorated σ π).sq) (c (decorated σ π).shape.left) *
          v (s (decorated σ π).sq) (c (decorated σ π).shape.right) *
          traceFreeDiagonalCoordinates v (s (decorated σ π).sq) (c (atSourceCircle σ π)) *
          (decorated σ π).shape.labelingWeight v s c else 0

private noncomputable def atTargetMatrix (ρ : BipartiteShape) (u : Fin ρ.squares)
    (D : Fin 2 → Fin ρ.circles) : Option (Fin ρ.circles) →
      (Fin m → Fin d → ℝ) → Mat d
  | none, v => ρ.addCircle.h2dmatrix u (0 : Fin (ρ.circles + 1)) (fun t => (D t).succ) v
  | some a, v => ρ.h2dmatrix u a D v

/-- Splitting the free coordinate carrying `h₂` adds one fresh circle or uses
one of the existing circles, with no discarded coincidences. -/
private theorem sum_atTargetMatrix (ρ : BipartiteShape) (u : Fin ρ.squares)
    (D : Fin 2 → Fin ρ.circles) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    (∑ a : Option (Fin ρ.circles), atTargetMatrix ρ u D a v i j) =
      ∑ s : Fin ρ.squares ↪ Fin m, ∑ a : Fin d, ∑ c : Fin ρ.circles ↪ Fin d,
        if c ρ.left = i ∧ c ρ.right = j then
          (sampleHermite d 2).eval (v (s u) a) *
            ((∏ t, v (s u) (c (D t))) * ρ.labelingWeight v s c) else 0 := by
  have hsplit (s : Fin ρ.squares ↪ Fin m) :=
    sum_sample_split (fun a (c : Fin ρ.circles ↪ Fin d) =>
    if c ρ.left = i ∧ c ρ.right = j then
      (sampleHermite d 2).eval (v (s u) a) *
        ((∏ t, v (s u) (c (D t))) * ρ.labelingWeight v s c) else 0)
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Fintype.sum_option]
  congr 1
  · change (∑ s : Fin ρ.squares ↪ Fin m, ∑ C : Fin (ρ.circles + 1) ↪ Fin d,
      if C ρ.left.succ = i ∧ C ρ.right.succ = j then
        (sampleHermite d 2).eval (v (s u) (C 0)) *
          ((∏ t, v (s u) (C (D t).succ)) * ρ.addCircle.labelingWeight v s C) else 0) = _
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun C _ => ?_))
    rw [labelingWeight_addCircle]
    rfl
  · rw [Finset.sum_comm]
    rfl

private theorem atTargetMatrix_eq (σ : BipartiteShape) (π : Pattern σ)
    (a : Option (Fin (decorated σ π).shape.circles)) (v : Fin m → Fin d → ℝ) :
    atTargetMatrix (decorated σ π).shape (decorated σ π).sq
      ![(decorated σ π).shape.left, (decorated σ π).shape.right] a v =
      (atDecorated σ ⟨π, a⟩).shape.h2dmatrix (atDecorated σ ⟨π, a⟩).sq
        (atDecorated σ ⟨π, a⟩).target (atDec σ ⟨π, a⟩) v := by
  cases a with
  | none =>
    change (decorated σ π).shape.addCircle.h2dmatrix (decorated σ π).sq
      (0 : Fin ((decorated σ π).shape.circles + 1))
      (fun t => (![(decorated σ π).shape.left, (decorated σ π).shape.right] t).succ) v =
        (decorated σ π).shape.addCircle.h2dmatrix (decorated σ π).sq
          (0 : Fin ((decorated σ π).shape.circles + 1))
          ![(decorated σ π).shape.left.succ, (decorated σ π).shape.right.succ] v
    congr 1
    funext t
    fin_cases t <;> rfl
  | some a => rfl

/-- The projector weights collapse the target-pattern sum to the literal
trace-free diagonal coordinate. -/
theorem atOutputMatrix_eq_sum_targets (σ : BipartiteShape) (π : Pattern σ)
    (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    SeedAlgebra.seedOffDiag (atOutputMatrix σ π v) =
      ∑ a : Option (Fin (decorated σ π).shape.circles), atMatrix σ ⟨π, a⟩ v := by
  have hweight (a : Option (Fin (decorated σ π).shape.circles)) :
      atTraceCoeff σ d ⟨π, a⟩ =
        (if a = some (atSourceCircle σ π) then (1 : ℝ) else 0) - 1 / (d : ℝ) := by
    by_cases ha : a = some (atSourceCircle σ π) <;> simp [atTraceCoeff, ha, div_eq_mul_inv]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [SeedAlgebra.seedOffDiag, atMatrix, Matrix.sum_apply]
  simp only [Matrix.sum_apply, atMatrix, Matrix.smul_apply, smul_eq_mul,
    SeedAlgebra.seedOffDiag, ite_eq_right hij, hweight, ← atTargetMatrix_eq,
    sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum]
  have hone : (∑ a : Option (Fin (decorated σ π).shape.circles),
      (if a = some (atSourceCircle σ π) then (1 : ℝ) else 0) *
        atTargetMatrix (decorated σ π).shape (decorated σ π).sq
          ![(decorated σ π).shape.left, (decorated σ π).shape.right] a v i j) =
      (decorated σ π).shape.h2dmatrix (decorated σ π).sq (atSourceCircle σ π)
        ![(decorated σ π).shape.left, (decorated σ π).shape.right] v i j := by
    simp [atTargetMatrix]
  rw [hone, sum_atTargetMatrix]
  simp only [atOutputMatrix, h2dmatrix, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases hb : c (decorated σ π).shape.left = i ∧ c (decorated σ π).shape.right = j
  · simp only [ite_eq_left hb, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [traceFreeDiagonalCoordinates_apply_eq_h2_sub hd]
    simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  · simp [hb]

private noncomputable def AT1 {n : ℕ} (i j : Fin d) (W : (Fin n ↪ Fin d) → ℝ) : ℝ :=
  ∑ C : Fin (n + 1 + 1) ↪ Fin d, if C 0 = i ∧ C 1 = j then
    W (Fin.Embedding.tail (Fin.Embedding.tail C)) else 0

private noncomputable def AT2 {n : ℕ} (i j : Fin d) (W : (Fin n ↪ Fin d) → ℝ) : ℝ :=
  ∑ y : Fin n, ∑ C : Fin (n + 1) ↪ Fin d, if C 0 = i ∧ C y.succ = j then
    W (Fin.Embedding.tail C) else 0

private noncomputable def AT3 {n : ℕ} (i j : Fin d) (W : (Fin n ↪ Fin d) → ℝ) : ℝ :=
  ∑ x : Fin n, ∑ C : Fin (n + 1) ↪ Fin d, if C x.succ = i ∧ C 0 = j then
    W (Fin.Embedding.tail C) else 0

private noncomputable def AT4 {n : ℕ} (i j : Fin d) (W : (Fin n ↪ Fin d) → ℝ) : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n, ∑ c : Fin n ↪ Fin d, if c x = i ∧ c y = j then W c else 0

private theorem sum_circle_stage_plain {n : ℕ} (i j : Fin d) (hij : i ≠ j) (a : Fin n)
    (W : (Fin n ↪ Fin d) → ℝ) :
    (∑ c : Fin n ↪ Fin d, W c) = AT1 i j W + AT2 i j W + AT3 i j W + AT4 i j W := by
  simpa only [T1, T2, T3, T4, AT1, AT2, AT3, AT4, one_mul] using
    sum_circle_stage i j hij a a (fun _ => 1) W

theorem sum_shapeDiagonal_mul (σ : BipartiteShape) (hdiag : σ.left = σ.right)
    (v : Fin m → Fin d → ℝ) (f : Fin d → ℝ) :
    (∑ a : Fin d, f a * shapeDiagonal σ v a) =
      ∑ s : Fin σ.squares ↪ Fin m, ∑ c : Fin σ.circles ↪ Fin d,
        f (c σ.left) * σ.labelingWeight v s c := by
  simp only [shapeDiagonal, BipartiteShape.matrix, ← hdiag, and_self, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp only [mul_ite, mul_zero]
  simp

theorem diagonalLift_shape_apply (σ : BipartiteShape) (hdiag : σ.left = σ.right)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    diagonalLift v (shapeDiagonal σ v) i j =
      ∑ r : Fin m, ∑ s : Fin σ.squares ↪ Fin m, ∑ c : Fin σ.circles ↪ Fin d,
        v r i * v r j * traceFreeDiagonalCoordinates v r (c σ.left) *
          σ.labelingWeight v s c := by
  have hcoord (r : Fin m) :
      (traceFreeDiagonalCoordinates v *ᵥ shapeDiagonal σ v) r =
        ∑ s : Fin σ.squares ↪ Fin m, ∑ c : Fin σ.circles ↪ Fin d,
          traceFreeDiagonalCoordinates v r (c σ.left) * σ.labelingWeight v s c :=
    sum_shapeDiagonal_mul σ hdiag v (traceFreeDiagonalCoordinates v r)
  rw [diagonalLift, offdiagLift_apply]
  simp only [SeedAlgebra.seedOffDiag, ite_eq_right hij, liftMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hcoord, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ =>
    Finset.sum_congr rfl (fun c _ => by ring)))

private theorem atOutputMatrix_nnn (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    atOutputMatrix σ (none, none, none) v i j =
      ∑ S : Fin (σ.squares + 1) ↪ Fin m, AT1 i j
        (fun c => v (S 0) i * v (S 0) j * traceFreeDiagonalCoordinates v (S 0) (c σ.left) *
          σ.labelingWeight v (Fin.Embedding.tail S) c) := by
  show (∑ S : Fin (σ.squares + 1) ↪ Fin m, ∑ C : Fin (σ.circles + 1 + 1) ↪ Fin d,
    if C (0 : Fin (σ.circles + 1 + 1)) = i ∧ C (1 : Fin (σ.circles + 1 + 1)) = j then
      v (S 0) (C (0 : Fin (σ.circles + 1 + 1))) * v (S 0) (C (1 : Fin (σ.circles + 1 + 1))) *
        traceFreeDiagonalCoordinates v (S 0) (C σ.left.succ.succ) *
        σ.addSquare.addCircle.addCircle.labelingWeight v S C else 0) = _
  refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun C _ => ?_))
  erw [labelingWeight_addCircle, labelingWeight_addCircle, labelingWeight_addSquare]
  by_cases hb : C (0 : Fin (σ.circles + 1 + 1)) = i ∧ C (1 : Fin (σ.circles + 1 + 1)) = j
  · simp only [ite_eq_left hb]
    rw [hb.1, hb.2]
    rfl
  · simp only [ite_eq_right hb]

private theorem atOutputMatrix_nsn (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    ∑ x : Fin σ.circles, atOutputMatrix σ (none, some x, none) v i j =
      ∑ S : Fin (σ.squares + 1) ↪ Fin m, AT3 i j
        (fun c => v (S 0) i * v (S 0) j * traceFreeDiagonalCoordinates v (S 0) (c σ.left) *
          σ.labelingWeight v (Fin.Embedding.tail S) c) := by
  unfold AT3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  show (∑ S : Fin (σ.squares + 1) ↪ Fin m, ∑ C : Fin (σ.circles + 1) ↪ Fin d,
    if C x.succ = i ∧ C (0 : Fin (σ.circles + 1)) = j then
      v (S 0) (C x.succ) * v (S 0) (C (0 : Fin (σ.circles + 1))) *
        traceFreeDiagonalCoordinates v (S 0) (C σ.left.succ) *
        σ.addSquare.addCircle.labelingWeight v S C else 0) = _
  refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun C _ => ?_))
  erw [labelingWeight_addCircle, labelingWeight_addSquare]
  by_cases hb : C x.succ = i ∧ C (0 : Fin (σ.circles + 1)) = j
  · simp only [ite_eq_left hb]
    rw [hb.1, hb.2]
    rfl
  · simp only [ite_eq_right hb]

private theorem atOutputMatrix_nns (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    ∑ y : Fin σ.circles, atOutputMatrix σ (none, none, some y) v i j =
      ∑ S : Fin (σ.squares + 1) ↪ Fin m, AT2 i j
        (fun c => v (S 0) i * v (S 0) j * traceFreeDiagonalCoordinates v (S 0) (c σ.left) *
          σ.labelingWeight v (Fin.Embedding.tail S) c) := by
  unfold AT2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  show (∑ S : Fin (σ.squares + 1) ↪ Fin m, ∑ C : Fin (σ.circles + 1) ↪ Fin d,
    if C (0 : Fin (σ.circles + 1)) = i ∧ C y.succ = j then
      v (S 0) (C (0 : Fin (σ.circles + 1))) * v (S 0) (C y.succ) *
        traceFreeDiagonalCoordinates v (S 0) (C σ.left.succ) *
        σ.addSquare.addCircle.labelingWeight v S C else 0) = _
  refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun C _ => ?_))
  erw [labelingWeight_addCircle, labelingWeight_addSquare]
  by_cases hb : C (0 : Fin (σ.circles + 1)) = i ∧ C y.succ = j
  · simp only [ite_eq_left hb]
    rw [hb.1, hb.2]
    rfl
  · simp only [ite_eq_right hb]

private theorem atOutputMatrix_nss (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    ∑ x : Fin σ.circles, ∑ y : Fin σ.circles, atOutputMatrix σ (none, some x, some y) v i j =
      ∑ S : Fin (σ.squares + 1) ↪ Fin m, AT4 i j
        (fun c => v (S 0) i * v (S 0) j * traceFreeDiagonalCoordinates v (S 0) (c σ.left) *
          σ.labelingWeight v (Fin.Embedding.tail S) c) := by
  unfold AT4
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext x; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  show (∑ S : Fin (σ.squares + 1) ↪ Fin m, ∑ C : Fin (σ.circles) ↪ Fin d,
    if C x = i ∧ C y = j then
      v (S 0) (C x) * v (S 0) (C y) *
        traceFreeDiagonalCoordinates v (S 0) (C σ.left) *
        σ.addSquare.labelingWeight v S C else 0) = _
  refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun C _ => ?_))
  erw [labelingWeight_addSquare]
  by_cases hb : C x = i ∧ C y = j
  · simp only [ite_eq_left hb]
    rw [hb.1, hb.2]
  · simp only [ite_eq_right hb]

private theorem atOutputMatrix_snn (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d)
    (t : Fin σ.squares) :
    atOutputMatrix σ (some t, none, none) v i j =
      ∑ s : Fin (σ.squares) ↪ Fin m, AT1 i j
        (fun c => v (s t) i * v (s t) j * traceFreeDiagonalCoordinates v (s t) (c σ.left) *
          σ.labelingWeight v s c) := by
  show (∑ s : Fin (σ.squares) ↪ Fin m, ∑ C : Fin (σ.circles + 1 + 1) ↪ Fin d,
    if C (0 : Fin (σ.circles + 1 + 1)) = i ∧ C (1 : Fin (σ.circles + 1 + 1)) = j then
      v (s t) (C (0 : Fin (σ.circles + 1 + 1))) * v (s t) (C (1 : Fin (σ.circles + 1 + 1))) *
        traceFreeDiagonalCoordinates v (s t) (C σ.left.succ.succ) *
        σ.addCircle.addCircle.labelingWeight v s C else 0) = _
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun C _ => ?_))
  erw [labelingWeight_addCircle, labelingWeight_addCircle]
  by_cases hb : C (0 : Fin (σ.circles + 1 + 1)) = i ∧ C (1 : Fin (σ.circles + 1 + 1)) = j
  · simp only [ite_eq_left hb]
    rw [hb.1, hb.2]
    rfl
  · simp only [ite_eq_right hb]

private theorem atOutputMatrix_ssn (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d)
    (t : Fin σ.squares) :
    ∑ x : Fin σ.circles, atOutputMatrix σ (some t, some x, none) v i j =
      ∑ s : Fin (σ.squares) ↪ Fin m, AT3 i j
        (fun c => v (s t) i * v (s t) j * traceFreeDiagonalCoordinates v (s t) (c σ.left) *
          σ.labelingWeight v s c) := by
  unfold AT3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  show (∑ s : Fin (σ.squares) ↪ Fin m, ∑ C : Fin (σ.circles + 1) ↪ Fin d,
    if C x.succ = i ∧ C (0 : Fin (σ.circles + 1)) = j then
      v (s t) (C x.succ) * v (s t) (C (0 : Fin (σ.circles + 1))) *
        traceFreeDiagonalCoordinates v (s t) (C σ.left.succ) *
        σ.addCircle.labelingWeight v s C else 0) = _
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun C _ => ?_))
  erw [labelingWeight_addCircle]
  by_cases hb : C x.succ = i ∧ C (0 : Fin (σ.circles + 1)) = j
  · simp only [ite_eq_left hb]
    rw [hb.1, hb.2]
    rfl
  · simp only [ite_eq_right hb]

private theorem atOutputMatrix_sns (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d)
    (t : Fin σ.squares) :
    ∑ y : Fin σ.circles, atOutputMatrix σ (some t, none, some y) v i j =
      ∑ s : Fin (σ.squares) ↪ Fin m, AT2 i j
        (fun c => v (s t) i * v (s t) j * traceFreeDiagonalCoordinates v (s t) (c σ.left) *
          σ.labelingWeight v s c) := by
  unfold AT2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  show (∑ s : Fin (σ.squares) ↪ Fin m, ∑ C : Fin (σ.circles + 1) ↪ Fin d,
    if C (0 : Fin (σ.circles + 1)) = i ∧ C y.succ = j then
      v (s t) (C (0 : Fin (σ.circles + 1))) * v (s t) (C y.succ) *
        traceFreeDiagonalCoordinates v (s t) (C σ.left.succ) *
        σ.addCircle.labelingWeight v s C else 0) = _
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun C _ => ?_))
  erw [labelingWeight_addCircle]
  by_cases hb : C (0 : Fin (σ.circles + 1)) = i ∧ C y.succ = j
  · simp only [ite_eq_left hb]
    rw [hb.1, hb.2]
    rfl
  · simp only [ite_eq_right hb]

private theorem atOutputMatrix_sss (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d)
    (t : Fin σ.squares) :
    ∑ x : Fin σ.circles, ∑ y : Fin σ.circles, atOutputMatrix σ (some t, some x, some y) v i j =
      ∑ s : Fin (σ.squares) ↪ Fin m, AT4 i j
        (fun c => v (s t) i * v (s t) j * traceFreeDiagonalCoordinates v (s t) (c σ.left) *
          σ.labelingWeight v s c) := by
  unfold AT4
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext x; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  show (∑ s : Fin (σ.squares) ↪ Fin m, ∑ C : Fin (σ.circles) ↪ Fin d,
    if C x = i ∧ C y = j then
      v (s t) (C x) * v (s t) (C y) *
        traceFreeDiagonalCoordinates v (s t) (C σ.left) *
        σ.labelingWeight v s C else 0) = _
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun C _ => ?_))
  by_cases hb : C x = i ∧ C y = j
  · simp only [ite_eq_left hb]
    rw [hb.1, hb.2]
  · simp only [ite_eq_right hb]

/-- First split the lift sample and the two output coordinates. -/
theorem diagonalLift_shape_eq_outputPatterns (σ : BipartiteShape) (hdiag : σ.left = σ.right)
    (v : Fin m → Fin d → ℝ) :
    diagonalLift v (shapeDiagonal σ v) =
      SeedAlgebra.seedOffDiag (∑ π : Pattern σ, atOutputMatrix σ π v) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [diagonalLift, offdiagLift_apply, SeedAlgebra.seedOffDiag]
  rw [diagonalLift_shape_apply σ hdiag v i j hij]
  simp only [SeedAlgebra.seedOffDiag, ite_eq_right hij, Matrix.sum_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_option,
    Fintype.sum_option]
  simp only [Fintype.sum_prod_type, Fintype.sum_option, Finset.sum_add_distrib]
  rw [sum_sample_split (fun r s => ∑ c : Fin σ.circles ↪ Fin d,
    v r i * v r j * traceFreeDiagonalCoordinates v r (c σ.left) * σ.labelingWeight v s c)]
  simp only [sum_circle_stage_plain i j hij σ.left, Finset.sum_add_distrib]
  rw [atOutputMatrix_nnn, atOutputMatrix_nsn, atOutputMatrix_nns, atOutputMatrix_nss]
  simp only [atOutputMatrix_snn, atOutputMatrix_ssn, atOutputMatrix_sns, atOutputMatrix_sss]
  ring

/-- **Exact pattern expansion of `A(Tz)`.** The source vector is the diagonal
of a diagonal graph matrix; every trace correction has its own target pattern. -/
theorem diagonalLift_eq_patterns (σ : BipartiteShape) (hdiag : σ.left = σ.right)
    (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    diagonalLift v (shapeDiagonal σ v) = ∑ π : ATPattern σ, atMatrix σ π v := by
  rw [diagonalLift_shape_eq_outputPatterns σ hdiag v, Fintype.sum_sigma]
  have hsum : SeedAlgebra.seedOffDiag (∑ π : Pattern σ, atOutputMatrix σ π v) =
      ∑ π : Pattern σ, SeedAlgebra.seedOffDiag (atOutputMatrix σ π v) := by
    ext i j
    simp only [SeedAlgebra.seedOffDiag, Matrix.sum_apply]
    split_ifs <;> simp
  rw [hsum]
  exact Finset.sum_congr rfl (fun π _ => atOutputMatrix_eq_sum_targets σ π hd v)

/-- **Exact pruned Hermite expansion of `A(Tz)`.** The coefficient includes all
trace factors and every removed-label falling factorial. -/
theorem diagonalLift_eq_terms (σ : BipartiteShape) (hdiag : σ.left = σ.right)
    (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    diagonalLift v (shapeDiagonal σ v) =
      ∑ π : ATPattern σ, ∑ β : Fin 3, ∑ b : Fin 2 → Bool,
        atCoeff σ d m π β b • (atShape σ π β b).matrix v := by
  rw [diagonalLift_eq_patterns σ hdiag hd v]
  exact Finset.sum_congr rfl (fun π _ => atMatrix_eq_terms σ π v)

end EllipsoidFitting.Graph.BetaInsertion

end
