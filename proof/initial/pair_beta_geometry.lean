import proof.beta.insertion_leading_polynomial
import proof.beta.insertion_lift_parity
import proof.horizontal_source

/-!
# Pair beta geometry

This module collects the following parts, each in its own section:

- `pair_beta_geometry`: Geometry of the beta static in the initial Pair
- `pair_beta_geometry_bounds`: The weighted degree and horizontal-source interfaces for the concrete initial beta static.
-/

/-! ## `pair_beta_geometry` -/

section

/-!
# Geometry of the beta static in the initial Pair

The actual input of the second insertion stage is diagonal: `zLead σ`.
The beta static is `betaRaw (zLead σ)`, with two new squares, three new
circles and two index-two edges relative to `σ`. Its outer root has row
sum four and an index-two neighbor; no no-zeroable-row hypothesis is used.
The two source orientations remain distinct throughout these identities.
-/

open Matrix Polynomial
open scoped BigOperators Classical
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

variable {d m : ℕ}

@[simp] theorem betaRaw_squares (σ : BipartiteShape) :
    (betaRaw σ).squares = σ.squares + 1 := rfl
@[simp] theorem betaRaw_circles (σ : BipartiteShape) :
    (betaRaw σ).circles = σ.circles + 1 + 1 := rfl
@[simp] theorem betaRaw_left (σ : BipartiteShape) : (betaRaw σ).left = (0 : Fin (σ.circles + 1 + 1)) := rfl
@[simp] theorem betaRaw_right (σ : BipartiteShape) : (betaRaw σ).right = (1 : Fin (σ.circles + 1 + 1)) := rfl

theorem betaRaw_left_ne_right (σ : BipartiteShape) :
    (betaRaw σ).left ≠ (betaRaw σ).right := by
  change (0 : Fin (σ.circles + 1 + 1)) ≠ 1
  norm_num

@[simp] theorem betaRaw_index_zero_zero (σ : BipartiteShape) :
    (betaRaw σ).index (0 : Fin (σ.squares + 1)) (0 : Fin (σ.circles + 1 + 1)) = 1 := by
  simp [betaRaw, atRaw, atRow, atDec, atDecorated, betaPattern, atSourceCircle,
    decorated, h2Row, h2Index, linIndex, setRow, withBoundary, addSquare, addCircle,
    Function.update_apply, Fin.tail, (Fin.succ_ne_zero σ.left.succ).symm]

@[simp] theorem betaRaw_index_zero_one (σ : BipartiteShape) :
    (betaRaw σ).index (0 : Fin (σ.squares + 1)) (1 : Fin (σ.circles + 1 + 1)) = 1 := by
  have h1 : (1 : Fin (σ.circles + 1 + 1)) ≠ σ.left.succ.succ := by
    intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_one, Fin.val_succ] at h'
    omega
  simp [betaRaw, atRaw, atRow, atDec, atDecorated, betaPattern, atSourceCircle,
    decorated, h2Row, h2Index, linIndex, setRow, withBoundary, addSquare, addCircle,
    Function.update_apply, Fin.tail, h1]; rfl

@[simp] theorem betaRaw_index_zero_succ_succ (σ : BipartiteShape) (w : Fin σ.circles) :
    (betaRaw σ).index (0 : Fin (σ.squares + 1)) w.succ.succ = if w = σ.left then 2 else 0 := by
  have hw0 : w.succ.succ ≠ (0 : Fin (σ.circles + 1 + 1)) := Fin.succ_ne_zero _
  have hw1 : w.succ.succ ≠ (1 : Fin (σ.circles + 1 + 1)) := by
    intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_one] at h'
    omega
  simp [betaRaw, atRaw, atRow, atDec, atDecorated, betaPattern, atSourceCircle,
    decorated, h2Row, h2Index, linIndex, setRow, withBoundary, addSquare, addCircle,
    Function.update_apply, Fin.tail, hw0, hw1]

@[simp] theorem betaRaw_index_succ_zero (σ : BipartiteShape) (u : Fin σ.squares) :
    (betaRaw σ).index u.succ (0 : Fin (σ.circles + 1 + 1)) = 0 := by
  rfl

@[simp] theorem betaRaw_index_succ_one (σ : BipartiteShape) (u : Fin σ.squares) :
    (betaRaw σ).index u.succ (1 : Fin (σ.circles + 1 + 1)) = 0 := by
  rfl

@[simp] theorem betaRaw_index_succ_succ_succ (σ : BipartiteShape)
    (u : Fin σ.squares) (w : Fin σ.circles) :
    (betaRaw σ).index u.succ w.succ.succ = σ.index u w := by
  rfl

theorem betaRaw_row_sum_zero (σ : BipartiteShape) :
    ∑ w, (betaRaw σ).index (0 : Fin (σ.squares + 1)) w = 4 := by
  erw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp

theorem betaRaw_row_sum_succ (σ : BipartiteShape) (u : Fin σ.squares) :
    ∑ w, (betaRaw σ).index u.succ w = ∑ w, σ.index u w := by
  erw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [show (Fin.succ 0 : Fin (σ.circles + 1 + 1)) = 1 from rfl,
    betaRaw_index_succ_zero, betaRaw_index_succ_one, betaRaw_index_succ_succ_succ, zero_add]
  rfl

theorem betaRaw_column_sum_zero (σ : BipartiteShape) :
    ∑ u, (betaRaw σ).index u (0 : Fin (σ.circles + 1 + 1)) = 1 := by erw [Fin.sum_univ_succ]; simp

theorem betaRaw_column_sum_one (σ : BipartiteShape) :
    ∑ u, (betaRaw σ).index u (1 : Fin (σ.circles + 1 + 1)) = 1 := by erw [Fin.sum_univ_succ]; simp

theorem betaRaw_column_sum_succ_succ (σ : BipartiteShape) (w : Fin σ.circles) :
    ∑ u, (betaRaw σ).index u w.succ.succ =
      (if w = σ.left then 2 else 0) + ∑ u, σ.index u w := by
  erw [Fin.sum_univ_succ]
  simp only [betaRaw_index_zero_succ_succ, betaRaw_index_succ_succ_succ]

/-- The outer root has two index-one output leaves and an index-two inner neighbor. -/
theorem betaRaw_root_data (σ : BipartiteShape) :
    (betaRaw σ).index (0 : Fin (σ.squares + 1)) (betaRaw σ).left = 1 ∧
    (betaRaw σ).index (0 : Fin (σ.squares + 1)) (betaRaw σ).right = 1 ∧
    (∀ u, u ≠ (0 : Fin (σ.squares + 1)) → (betaRaw σ).index u (betaRaw σ).left = 0 ∧
      (betaRaw σ).index u (betaRaw σ).right = 0) ∧
    (∑ w, (betaRaw σ).index (0 : Fin (σ.squares + 1)) w) = 4 ∧
    ∃ w, 1 < (betaRaw σ).index (0 : Fin (σ.squares + 1)) w := by
  refine ⟨by simp, by simp, ?_, betaRaw_row_sum_zero σ, ?_⟩
  · intro u hu
    obtain ⟨u, rfl⟩ := (Fin.exists_succ_eq (n := σ.squares)).mpr hu
    simp
  · exact ⟨σ.left.succ.succ, by simp⟩

theorem betaRaw_admissible (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) :
    GeometricWord.Admissible (betaRaw σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    refine Fin.cases ⟨(0 : Fin (σ.circles + 1 + 1)), by simp⟩ (fun u => ?_) u
    obtain ⟨w, hw⟩ := hσ.square_active u
    exact ⟨w.succ.succ, by simpa using hw⟩
  · intro w
    refine Fin.cases ⟨(0 : Fin (σ.squares + 1)), by simp⟩ (fun w => Fin.cases ?_ (fun w => ?_) w) w
    · exact ⟨(0 : Fin (σ.squares + 1)), by simpa using (show (betaRaw σ).index (0 : Fin (σ.squares + 1)) (1 : Fin (σ.circles + 1 + 1)) ≠ 0 by simp)⟩
    · obtain ⟨u, hu⟩ := hσ.circle_active w
      exact ⟨u.succ, by simpa using hu⟩
  · exact Reach.step (0 : Fin (σ.squares + 1)) Reach.base (by simp) (by simp)

theorem betaRaw_keptSquares (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) :
    (betaRaw σ).keptSquares = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro u
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (betaRaw_admissible σ hσ).square_active u⟩

theorem betaRaw_keptCircles (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) :
    (betaRaw σ).keptCircles = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro w
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Or.inl ((betaRaw_admissible σ hσ).circle_active w)⟩

theorem betaRaw_pruneFactor (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) (d m : ℕ) :
    (betaRaw σ).pruneFactor d m = 1 := by
  simp [pruneFactor, betaRaw_keptSquares σ hσ, betaRaw_keptCircles σ hσ]

/-- No hidden falling-factorial coefficient changes the beta leading term. -/
theorem atCoeff_betaPattern (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) (d m : ℕ) :
    atCoeff σ d m (betaPattern σ) 0 (fun _ => true) = 1 - 1 / (d : ℝ) := by
  have hLR : (atDecorated σ (betaPattern σ)).shape.left ≠
      (atDecorated σ (betaPattern σ)).shape.right := betaRaw_left_ne_right σ
  rw [atCoeff, ite_eq_right hLR, atTraceCoeff_betaPattern]
  change (1 - 1 / (d : ℝ)) * h2Coeff d 0 0 * _ * ((betaRaw σ).pruneFactor d m : ℝ) = _
  rw [betaRaw_pruneFactor σ hσ]
  simp [h2Coeff, linCoeff, Fin.tail]

/-- The distinguished pattern has exactly its literal projector coefficient and beta shape. -/
theorem at_beta (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) (β : Fin 3) (b : Fin 2 → Bool)
    (hc : atCoeff σ d m (betaPattern σ) β b ≠ 0) :
    β = 0 ∧ b = (fun _ => true) ∧
      atCoeff σ d m (betaPattern σ) β b = 1 - 1 / (d : ℝ) ∧
      atShape σ (betaPattern σ) β b = betaShape σ := by
  obtain ⟨rfl, rfl⟩ := at_beta_choices σ β b hc
  exact ⟨rfl, rfl, atCoeff_betaPattern σ hσ d m, rfl⟩

theorem betaRaw_matrix_eq_betaShape (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (v : Fin m → Fin d → ℝ) : (betaRaw σ).matrix v = (betaShape σ).matrix v := by
  rw [matrix_eq_prune, betaRaw_pruneFactor σ hσ]
  simp only [Nat.cast_one, one_smul, betaShape]

/-- The two new output leaves can be exchanged without reversing the source. -/
theorem betaRaw_matrix_isSymm (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) :
    ((betaRaw σ).matrix v).IsSymm := by
  apply matrix_isSymm_of_index_left_eq
  intro u
  refine Fin.cases (by simp) (fun u => by simp) u

theorem betaRaw_index_le (σ : BipartiteShape) {I : ℕ}
    (hI : ∀ u w, σ.index u w ≤ I) :
    ∀ u w, (betaRaw σ).index u w ≤ max I 2 := by
  intro u w
  refine Fin.cases ?_ (fun u => ?_) u
  · refine Fin.cases (by simp) (fun w => Fin.cases ?_ (fun w => ?_) w) w
    · simp
    · rw [betaRaw_index_zero_succ_succ]
      split_ifs <;> omega
  · refine Fin.cases (by simp) (fun w => Fin.cases ?_ (fun w => ?_) w) w
    · simp
    · exact (hI u w).trans (le_max_left _ _)

theorem betaRaw_totalIndex (σ : BipartiteShape) :
    totalIndex (betaRaw σ) = totalIndex σ + 4 := by
  unfold totalIndex
  erw [Fin.sum_univ_succ, betaRaw_row_sum_zero]
  simp_rw [betaRaw_row_sum_succ]
  omega

theorem betaRaw_twiceExponent (σ : BipartiteShape) :
    twiceExponent (betaRaw σ) = twiceExponent σ := by
  simp only [twiceExponent, betaRaw_squares, betaRaw_circles, betaRaw_totalIndex]
  push_cast
  ring

theorem betaShape_squares (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) :
    (betaShape σ).squares = (betaRaw σ).squares := by
  change (betaRaw σ).keptSquares.card = _
  rw [betaRaw_keptSquares σ hσ]
  simp

theorem betaShape_circles (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) :
    (betaShape σ).circles = (betaRaw σ).circles := by
  change (betaRaw σ).keptCircles.card = _
  rw [betaRaw_keptCircles σ hσ]
  simp

theorem betaShape_twiceExponent (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) :
    twiceExponent (betaShape σ) = twiceExponent σ := by
  rw [betaShape, twiceExponent_prune, betaRaw_keptSquares σ hσ, betaRaw_keptCircles σ hσ]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.cast_zero,
    mul_zero, sub_zero, betaRaw_twiceExponent]

theorem betaShape_shapeWeight (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) (d : ℕ) (γ : ℝ) :
    shapeWeight d γ (betaShape σ) = shapeWeight d γ (betaRaw σ) := by
  unfold shapeWeight
  rw [betaShape_squares σ hσ, betaShape_twiceExponent σ hσ, betaRaw_twiceExponent]
  change _ * (_ * Real.sqrt (hermiteFactorialWeight (betaRaw σ).prune)) = _
  rw [hermiteFactorialWeight_prune]

theorem betaRaw_hermiteFactorialWeight (σ : BipartiteShape) :
    hermiteFactorialWeight (betaRaw σ) = 2 * hermiteFactorialWeight σ := by
  have hnew : (∏ w, ((betaRaw σ).index (0 : Fin (σ.squares + 1)) w).factorial) = 2 := by
    erw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [apply_ite]
  have hold (u : Fin σ.squares) :
      (∏ w, ((betaRaw σ).index u.succ w).factorial) = ∏ w, (σ.index u w).factorial := by
    erw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp
    rfl
  unfold hermiteFactorialWeight
  erw [Fin.prod_univ_succ, hnew]
  simp_rw [hold]

/-- The beta parity statement is independent of dimensions and of whether its coefficient vanishes. -/
theorem betaRaw_boundaryParity (σ : BipartiteShape) (hrow : EvenRows σ)
    (hcol : ∀ c, ∑ u, (σ.index u c : ZMod 2) = 0) :
    EvenRows (betaRaw σ) ∧
    BoundaryColumns (betaRaw σ) (betaRaw σ).left (betaRaw σ).right := by
  exact boundaryParity_setRow_h2_two (atDecorated σ (betaPattern σ)).shape
    (atDecorated σ (betaPattern σ)).sq (atDecorated σ (betaPattern σ)).target
    (atDec σ (betaPattern σ)) 0 (fun _ => true)
    (atDecorated_evenRows σ hrow (betaPattern σ))
    (atDecorated_evenColumns σ hcol (betaPattern σ)) (Nat.zero_le _)
    (by simp [LinValid, Fin.tail])

/-- The concrete two-square beta gadget on a source, before canonical framing. -/
def initialBetaShape (σ : BipartiteShape) : BipartiteShape := betaRaw (zLead σ)

theorem initialBeta_squares (σ : BipartiteShape) :
    (initialBetaShape σ).squares = σ.squares + 2 := by
  simp only [initialBetaShape, betaRaw_squares]

theorem initialBeta_circles (σ : BipartiteShape) :
    (initialBetaShape σ).circles = σ.circles + 3 := by
  simp only [initialBetaShape, betaRaw_circles]

theorem initialBeta_vertexCount (σ : BipartiteShape) :
    (initialBetaShape σ).vertexCount = σ.vertexCount + 5 := by
  rw [vertexCount, initialBeta_squares, initialBeta_circles, vertexCount]
  omega

theorem initialBeta_admissible (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) :
    GeometricWord.Admissible (initialBetaShape σ) := betaRaw_admissible _ (zLead_admissible σ hσ)

theorem initialBeta_boundaryParity (σ : BipartiteShape) (hrow : EvenRows σ)
    (hcol : BoundaryColumns σ σ.left σ.right) :
    EvenRows (initialBetaShape σ) ∧ BoundaryColumns (initialBetaShape σ)
      (initialBetaShape σ).left (initialBetaShape σ).right :=
  betaRaw_boundaryParity _ (zLead_evenRows σ hrow) (zLead_columnParity σ hcol)

theorem initialBeta_twiceExponent (σ : BipartiteShape) :
    twiceExponent (initialBetaShape σ) = twiceExponent σ - 1 := by
  rw [initialBetaShape, betaRaw_twiceExponent, zLead_twiceExponent]

theorem zLead_hermiteFactorialWeight (σ : BipartiteShape) (hLR : σ.left ≠ σ.right) :
    hermiteFactorialWeight (zLead σ) = 2 * hermiteFactorialWeight σ := by
  have hf (w : Fin σ.circles) : ((zLead σ).index 0 w.succ).factorial = 1 := by
    rw [zLead_index_zero_succ]
    by_cases hL : w = σ.left <;> by_cases hR : w = σ.right <;> simp_all
  have hf' (w : Fin σ.circles) :
      ((if w = σ.left then 1 else 0) + (if w = σ.right then 1 else 0)).factorial = 1 := hf w
  have hnew : (∏ w, ((zLead σ).index 0 w).factorial) = 2 := by
    erw [Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, hf', Finset.prod_const_one, mul_one]
    norm_num
  have hold (u : Fin σ.squares) :
      (∏ w, ((zLead σ).index u.succ w).factorial) = ∏ w, (σ.index u w).factorial := by
    erw [Fin.prod_univ_succ]
    simp
  unfold hermiteFactorialWeight
  erw [Fin.prod_univ_succ, hnew]
  simp_rw [hold]

theorem initialBeta_hermiteFactorialWeight (σ : BipartiteShape) (hLR : σ.left ≠ σ.right) :
    hermiteFactorialWeight (initialBetaShape σ) = 4 * hermiteFactorialWeight σ := by
  rw [initialBetaShape, betaRaw_hermiteFactorialWeight, zLead_hermiteFactorialWeight σ hLR]
  ring

/-- Exact static weight; the beta gadget is half an order below the original source. -/
theorem initialBeta_shapeWeight (σ : BipartiteShape) (hLR : σ.left ≠ σ.right)
    {γ : ℝ} (hd : 0 < (d : ℝ)) (hγ : 0 < γ) :
    shapeWeight d γ (initialBetaShape σ) =
      2 * γ * shapeWeight d γ σ * (d : ℝ)^(-(1 / 2 : ℝ)) := by
  unfold shapeWeight
  rw [initialBeta_twiceExponent, initialBeta_squares, initialBeta_hermiteFactorialWeight σ hLR]
  have he : ((twiceExponent σ - 1 : ℤ) : ℝ) / 2 =
      (twiceExponent σ : ℝ) / 2 + (-(1 / 2 : ℝ)) := by push_cast; ring
  have hs : ((σ.squares + 2 : ℕ) : ℝ) / 2 = (σ.squares : ℝ) / 2 + 1 := by push_cast; ring
  have hw : Real.sqrt ((4 * hermiteFactorialWeight σ : ℕ) : ℝ) =
      2 * Real.sqrt (hermiteFactorialWeight σ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg (4 : ℕ))]
    norm_num
  rw [he, hs, hw, Real.rpow_add hd, Real.rpow_add hγ, Real.rpow_one]
  ring

theorem zLead_index_le (σ : BipartiteShape) {I : ℕ}
    (hI : ∀ u w, σ.index u w ≤ I) : ∀ u w, (zLead σ).index u w ≤ max I 2 := by
  intro u w
  refine Fin.cases ?_ (fun u => ?_) u
  · refine Fin.cases (by simp) (fun w => ?_) w
    rw [zLead_index_zero_succ]
    split_ifs <;> omega
  · refine Fin.cases (by simp) (fun w => (hI u w).trans (le_max_left _ _)) w

theorem initialBeta_index_le (σ : BipartiteShape) {I : ℕ}
    (hI : ∀ u w, σ.index u w ≤ I) :
    ∀ u w, (initialBetaShape σ).index u w ≤ max I 2 := by
  simpa only [initialBetaShape, max_assoc, max_self] using
    betaRaw_index_le (zLead σ) (zLead_index_le σ hI)

theorem zLead_column_sum_zero (σ : BipartiteShape) :
    ∑ u, (zLead σ).index u 0 = 2 := by erw [Fin.sum_univ_succ]; simp

theorem zLead_column_sum_succ (σ : BipartiteShape) (w : Fin σ.circles) :
    ∑ u, (zLead σ).index u w.succ =
      (if w = σ.left then 1 else 0) + (if w = σ.right then 1 else 0) + ∑ u, σ.index u w := by
  erw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]

/-- The static attached to a literal horizontal stem, without symmetrizing its source. -/
def initialBetaStem (τ : FramedShape) (j : ℕ) : BipartiteShape :=
  initialBetaShape (FramedShape.stem j τ).toShape

theorem initialBetaStem_admissible (τ : FramedShape) (hτ : GeometricWord.Admissible τ.toShape)
    (j : ℕ) : GeometricWord.Admissible (initialBetaStem τ j) :=
  initialBeta_admissible _ (FramedShape.admissible_stem j hτ)

theorem initialBetaStem_boundaryParity (τ : FramedShape)
    (hrow : EvenRows τ.toShape) (hcol : BoundaryColumns τ.toShape τ.toShape.left τ.toShape.right)
    (j : ℕ) : EvenRows (initialBetaStem τ j) ∧ BoundaryColumns (initialBetaStem τ j)
      (initialBetaStem τ j).left (initialBetaStem τ j).right := by
  obtain ⟨hr, hc⟩ := boundaryParity_stem τ hrow hcol j
  exact initialBeta_boundaryParity _ hr hc

theorem initialBetaStem_squares (τ : FramedShape) (j : ℕ) :
    (initialBetaStem τ j).squares = τ.squares + j + 2 := by
  rw [initialBetaStem, initialBeta_squares, FramedShape.toShape_squares, FramedShape.stem_squares]
  omega

theorem initialBetaStem_circles (τ : FramedShape) (j : ℕ) :
    (initialBetaStem τ j).circles = τ.interior + 2 * j + 5 := by
  rw [initialBetaStem, initialBeta_circles, FramedShape.toShape_circles, FramedShape.stem_interior]

theorem initialBetaStem_twiceExponent (τ : FramedShape) (j : ℕ) :
    twiceExponent (initialBetaStem τ j) = twiceExponent τ.toShape - 1 := by
  rw [initialBetaStem, initialBeta_twiceExponent, FramedShape.twiceExponent_stem]

theorem initialBetaStem_shapeWeight (τ : FramedShape) (j : ℕ)
    {γ : ℝ} (hd : 0 < (d : ℝ)) (hγ : 0 < γ) :
    shapeWeight d γ (initialBetaStem τ j) =
      2 * γ * γ^((j : ℝ) / 2) * shapeWeight d γ τ.toShape * (d : ℝ)^(-(1 / 2 : ℝ)) := by
  have hLR : (FramedShape.stem j τ).toShape.left ≠ (FramedShape.stem j τ).toShape.right := by
    change (0 : Fin ((FramedShape.stem j τ).interior + 2)) ≠ 1
    norm_num
  rw [initialBetaStem, initialBeta_shapeWeight _ hLR hd hγ, FramedShape.shapeWeight_stem d j hγ]
  ring

/-- The projector coefficient is retained literally at every source stem. -/
theorem initialBetaStem_leadingCoefficient (τ : FramedShape) (hτ : GeometricWord.Admissible τ.toShape)
    (j d m : ℕ) :
    atCoeff (zLead (FramedShape.stem j τ).toShape) d m
      (betaPattern (zLead (FramedShape.stem j τ).toShape)) 0 (fun _ => true) =
      1 - 1 / (d : ℝ) :=
  atCoeff_betaPattern _ (zLead_admissible _ (FramedShape.admissible_stem j hτ)) d m

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_beta_geometry_bounds` -/

section

/-! The weighted degree and horizontal-source interfaces for the concrete initial beta static. -/

open scoped BigOperators Classical
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

/-- Weighted row and column degree bounds give a constant active-degree bound;
the root's row is four, so this does not assert (H*). -/
theorem initialBeta_activeDegree_le (σ : BipartiteShape)
    (hrow : ∀ u, ∑ w, σ.index u w ≤ 4) (hcol : ∀ w, ∑ u, σ.index u w ≤ 2) :
    ∀ x, activeDegree (initialBetaShape σ) x ≤ 4 := by
  unfold initialBetaShape
  have hr : ∀ u, ∑ w, (betaRaw (zLead σ)).index u w ≤ 4 := by
    intro u
    refine Fin.cases ?_ (fun u => ?_) u
    · exact (betaRaw_row_sum_zero (zLead σ)).le
    · rw [betaRaw_row_sum_succ]
      refine Fin.cases (zLead_row_sum_zero σ).le (fun u => ?_) u
      rw [zLead_row_sum_succ]
      exact hrow u
  have hc : ∀ w, ∑ u, (betaRaw (zLead σ)).index u w ≤ 4 := by
    intro w
    refine Fin.cases ?_ (fun w => Fin.cases ?_ (fun w => ?_) w) w
    · rw [betaRaw_column_sum_zero]; norm_num
    · change (∑ u, (betaRaw (zLead σ)).index u (1 : Fin (σ.circles + 1 + 1 + 1))) ≤ 4
      rw [betaRaw_column_sum_one]; norm_num
    · rw [betaRaw_column_sum_succ_succ]
      refine Fin.cases ?_ (fun w => ?_) w
      · rw [zLead_left, ite_eq_left rfl, zLead_column_sum_zero]
      · rw [zLead_left, ite_eq_right (Fin.succ_ne_zero w), zero_add, zLead_column_sum_succ]
        have hh := hcol w
        split_ifs <;> omega
  rintro (u | w)
  · exact (activeDegree_inl_le _ u).trans (hr u)
  · exact (activeDegree_inr_le _ w).trans (hc w)

theorem initialBetaStem_index_le (τ : FramedShape) (hτ : τ.BoundedIndex) (j : ℕ) :
    ∀ u w, (initialBetaStem τ j).index u w ≤ 2 := by
  have hI : ∀ u w, (FramedShape.stem j τ).toShape.index u w ≤ 2 :=
    fun u w => FramedShape.stem_boundedIndex j hτ u.val w.val
  simpa only [initialBetaStem, max_self] using
    initialBeta_index_le (FramedShape.stem j τ).toShape hI

theorem initialBetaStem_activeDegree_le (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (j : ℕ) : ∀ x, activeDegree (initialBetaStem τ j) x ≤ 4 := by
  have hr := FramedShape.stem_degreeFourRows j hrow
  have hc := FramedShape.stem_regularColumns j hcol
  apply initialBeta_activeDegree_le
  · intro u
    exact (hr u.val u.isLt).le
  · intro w
    have he : (∑ u, (FramedShape.stem j τ).toShape.index u w) =
        (FramedShape.stem j τ).column w.val := by
      apply Finset.sum_congr rfl
      intro u _
      exact (ite_eq_left
        (show u.val < (FramedShape.stem j τ).squares ∧
          w.val < (FramedShape.stem j τ).interior + 2 from ⟨u.isLt, w.isLt⟩)).symm
    rw [he, hc w.val]
    split_ifs <;> omega

/-- Uniform local metadata for the actual static on every horizontal stem. -/
theorem initialBetaStem_horizontal_metadata {τ : FramedShape}
    (hτ : HorizontalSpaceSupport.ProperHorizontalShape τ) (j : ℕ) :
    GeometricWord.Admissible (initialBetaStem τ j) ∧
      (∀ x, activeDegree (initialBetaStem τ j) x ≤ 4) ∧
      (∀ u w, (initialBetaStem τ j).index u w ≤ 2) ∧
      (initialBetaStem τ j).vertexCount = τ.toShape.vertexCount + 3 * j + 5 := by
  refine ⟨initialBetaStem_admissible τ hτ.admissible j,
    initialBetaStem_activeDegree_le τ (InitialWrapHermite.degreeFourRows_of_horizontalShape hτ)
      (InitialRootedWick.horizontal_source_regularColumns hτ) j,
    initialBetaStem_index_le τ hτ.boundedIndex j, ?_⟩
  simp only [BipartiteShape.vertexCount, initialBetaStem_squares, initialBetaStem_circles,
    FramedShape.toShape_squares, FramedShape.toShape_circles]
  omega

end EllipsoidFitting.Graph.BetaInsertion

end
