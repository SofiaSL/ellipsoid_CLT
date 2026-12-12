import proof.beta.insertion_lift_transfer
import proof.shape.iso
import proof.boundary_parity

/-!
# Insertion lift parity

This module collects the following parts, each in its own section:

- `insertion_lift_mass`: Weighted coefficient mass of the trace-free diagonal lift
- `insertion_lift_family_mass`: Polynomial family costs for the non-beta diagonal-lift terms
- `insertion_lift_parity`: Parity and admissibility of the diagonal-lift terms
-/

/-! ## `insertion_lift_mass` -/

section

/-! # Weighted coefficient mass of the trace-free diagonal lift

The trace factor is charged to the dimension exponent. Local Hermite changes
cost a fixed factorial depending on the index bound, never a per-source-vertex
factor. Thus the original source exponential budget is preserved.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

variable {d m : ℕ}

private theorem h2Row_bound {n I : ℕ} (r : Fin n → ℕ) (a : Fin n) (β : Fin 3)
    (hr : ∀ w, r w ≤ I) (w : Fin n) : h2Row r a β w ≤ I + 2 := by
  unfold h2Row
  by_cases hw : w = a
  · subst w
    rw [Function.update_self]
    have := hr a
    unfold h2Index
    omega
  · rw [Function.update_of_ne hw]
    exact (hr w).trans (Nat.le_add_right I 2)

theorem atRow_index_le (σ : BipartiteShape) {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I)
    (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (w : Fin (atDecorated σ π).shape.circles) : atRow σ π β b w ≤ I + 4 := by
  have h1 := linIndex_le_add_card 2
    (h2Row ((atDecorated σ π).shape.index (atDecorated σ π).sq) (atDecorated σ π).target β)
    (atDec σ π) b w
  have h2 := h2Row_bound _ (atDecorated σ π).target β
    (atDecorated_index_le σ hI π (atDecorated σ π).sq) w
  have h3 : (Finset.univ.filter fun t => atDec σ π t = w).card ≤ 2 :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin 2)
  change linIndex 2 _ _ b w ≤ I + 4
  omega

/-- A local change on `S` costs at most one factorial per changed position. -/
theorem prod_factorial_le_of_eq_off {n J : ℕ} (r r' : Fin n → ℕ) (S : Finset (Fin n))
    (heq : ∀ w, w ∉ S → r' w = r w) (hJ : ∀ w, r' w ≤ J) :
    (∏ w, (r' w).factorial) ≤ (∏ w, (r w).factorial) * J.factorial ^ S.card := by
  have hpoint (w : Fin n) : (r' w).factorial ≤
      (r w).factorial * (if w ∈ S then J.factorial else 1) := by
    by_cases hw : w ∈ S
    · rw [ite_eq_left hw]
      exact (Nat.factorial_le (hJ w)).trans
        (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
    · rw [ite_eq_right hw, mul_one, heq w hw]
  have hprod : (∏ w : Fin n, if w ∈ S then J.factorial else 1) = J.factorial ^ S.card := by
    rw [← Finset.prod_filter]
    simp
  calc (∏ w, (r' w).factorial)
      ≤ ∏ w, (r w).factorial * (if w ∈ S then J.factorial else 1) :=
        Finset.prod_le_prod (fun w _ => hpoint w)
    _ = (∏ w, (r w).factorial) * J.factorial ^ S.card := by
      rw [Finset.prod_mul_distrib, hprod]

theorem hermiteFactorialWeight_atDecorated (σ : BipartiteShape) (π : ATPattern σ) :
    hermiteFactorialWeight (atDecorated σ π).shape = hermiteFactorialWeight σ :=
  atDecorated_shape_induction (fun ρ => hermiteFactorialWeight ρ = hermiteFactorialWeight σ)
    (fun ρ h => (hermiteFactorialWeight_addSquare ρ).trans h)
    (fun ρ h => (hermiteFactorialWeight_addCircle ρ).trans h)
    (fun _ _ _ h => h) σ rfl π

theorem atShape_hermiteFactorialWeight_le (σ : BipartiteShape) {I : ℕ}
    (hI : ∀ u w, σ.index u w ≤ I) (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    hermiteFactorialWeight (atShape σ π β b) ≤
      hermiteFactorialWeight σ * ((I + 4).factorial) ^ 3 := by
  have hrow := prod_factorial_le_of_eq_off
    ((atDecorated σ π).shape.index (atDecorated σ π).sq) (atRow σ π β b)
    (atTouchedCircles σ π) (atRow_eq_of_not_touched σ π β b) (atRow_index_le σ hI π β b)
  have hS := card_atTouchedCircles_le σ π
  have hrow' : (∏ w, (atRow σ π β b w).factorial) ≤
      (∏ w, ((atDecorated σ π).shape.index (atDecorated σ π).sq w).factorial) *
        ((I + 4).factorial) ^ 3 := hrow.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.factorial_pos _) hS))
  have hset := hermiteFactorialWeight_setRow_mul (atDecorated σ π).shape (atDecorated σ π).sq
    (atRow σ π β b)
  have hpos : 0 < ∏ w, ((atDecorated σ π).shape.index (atDecorated σ π).sq w).factorial :=
    Finset.prod_pos (fun w _ => Nat.factorial_pos _)
  have hraw : hermiteFactorialWeight (atRaw σ π β b) ≤
      hermiteFactorialWeight (atDecorated σ π).shape * ((I + 4).factorial) ^ 3 := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc hermiteFactorialWeight (atRaw σ π β b) *
          ∏ w, ((atDecorated σ π).shape.index (atDecorated σ π).sq w).factorial
        = hermiteFactorialWeight (atDecorated σ π).shape *
          ∏ w, (atRow σ π β b w).factorial := hset
      _ ≤ hermiteFactorialWeight (atDecorated σ π).shape *
          ((∏ w, ((atDecorated σ π).shape.index (atDecorated σ π).sq w).factorial) *
            ((I + 4).factorial) ^ 3) := Nat.mul_le_mul_left _ hrow'
      _ = hermiteFactorialWeight (atDecorated σ π).shape * ((I + 4).factorial) ^ 3 *
          ∏ w, ((atDecorated σ π).shape.index (atDecorated σ π).sq w).factorial := by ring
  have hp : hermiteFactorialWeight (atShape σ π β b) =
      hermiteFactorialWeight (atRaw σ π β b) := hermiteFactorialWeight_prune (atRaw σ π β b)
  rw [hp, ← hermiteFactorialWeight_atDecorated σ π]
  exact hraw

theorem abs_atTraceCoeff_le (σ : BipartiteShape) (hd : 1 ≤ (d : ℝ)) (π : ATPattern σ) :
    |atTraceCoeff σ d π| ≤ 1 / (d : ℝ) ^ atTraceLoss σ π := by
  have hd0 : (0 : ℝ) < d := by linarith
  by_cases ht : π.2 = some (atSourceCircle σ π.1)
  · have hq : 1 / (d : ℝ) ≤ 1 := (div_le_one hd0).mpr hd
    have hq0 : 0 ≤ 1 / (d : ℝ) := by positivity
    simp only [atTraceCoeff, atTraceLoss, ite_eq_left ht, pow_zero, div_one]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · simp [atTraceCoeff, atTraceLoss, ht, abs_div, abs_of_nonneg hd0.le]

/-- The trace cost is retained as an additional inverse power of `d`. -/
theorem abs_atCoeff_le (σ : BipartiteShape) {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I)
    (hd : 1 ≤ (d : ℝ)) (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    |atCoeff σ d m π β b| ≤ ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (d : ℝ) ^ atRemovedCircles σ π β b *
      (m : ℝ) ^ atRemovedSquares σ π β b /
        (d : ℝ) ^ (atLowerings β b + atTraceLoss σ π) := by
  by_cases hLR : (atDecorated σ π).shape.left = (atDecorated σ π).shape.right
  · simp only [atCoeff, ite_eq_left hLR, abs_zero]
    positivity
  have hrow := atDecorated_index_le σ hI π (atDecorated σ π).sq
  have hh2 := abs_h2Coeff_le d ((atDecorated σ π).shape.index (atDecorated σ π).sq
    (atDecorated σ π).target) β (hrow _)
  have hcount : ∀ w, h2Row ((atDecorated σ π).shape.index (atDecorated σ π).sq)
      (atDecorated σ π).target β w +
        (Finset.univ.filter fun t => atDec σ π t = w).card ≤ (I + 3) + 1 := by
    intro w
    have h1 := h2Row_bound _ (atDecorated σ π).target β hrow w
    have h2 : (Finset.univ.filter fun t => atDec σ π t = w).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_fin 2)
    omega
  have hlin := abs_linCoeff_le d (I + 3) 2 _ (atDec σ π) b hcount
  have htrace := abs_atTraceCoeff_le σ hd π
  have hpf : ((atRaw σ π β b).pruneFactor d m : ℝ) ≤
      (m : ℝ) ^ atRemovedSquares σ π β b * (d : ℝ) ^ atRemovedCircles σ π β b := by
    exact_mod_cast pruneFactor_le (atRaw σ π β b) d m
  have hlow : β.val + (Finset.univ.filter fun t => b t = false).card ≤ 4 := by
    have h2 : (Finset.univ.filter fun t => b t = false).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_fin 2)
    have := β.isLt
    omega
  have hI1 : (1 : ℝ) ≤ ((2 * I + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * I + 4)
  have hA : ((2 * I + 2 : ℕ) : ℝ) ≤ ((2 * I + 4 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * I + 2 ≤ 2 * I + 4)
  have hB : ((I + 3 : ℕ) : ℝ) ≤ ((2 * I + 4 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : I + 3 ≤ 2 * I + 4)
  set l := (Finset.univ.filter fun t => b t = false).card with hl
  have hL : atLowerings β b = β.val + l := rfl
  simp only [atCoeff, ite_eq_right hLR, abs_mul, Nat.abs_cast, hL]
  calc |atTraceCoeff σ d π| *
        |h2Coeff d ((atDecorated σ π).shape.index (atDecorated σ π).sq
          (atDecorated σ π).target) β| *
        |linCoeff d 2 (h2Row ((atDecorated σ π).shape.index (atDecorated σ π).sq)
          (atDecorated σ π).target β) (atDec σ π) b| * ((atRaw σ π β b).pruneFactor d m : ℝ)
      ≤ (1 / (d : ℝ) ^ atTraceLoss σ π) *
          (((2 * I + 2 : ℕ) : ℝ) ^ β.val / (d : ℝ) ^ β.val) *
          (((I + 3 : ℕ) : ℝ) / d) ^ l *
          ((m : ℝ) ^ atRemovedSquares σ π β b * (d : ℝ) ^ atRemovedCircles σ π β b) := by
        exact mul_le_mul
          (mul_le_mul (mul_le_mul htrace hh2 (abs_nonneg _) (by positivity))
            hlin (abs_nonneg _) (by positivity)) hpf (Nat.cast_nonneg _) (by positivity)
    _ = ((2 * I + 2 : ℕ) : ℝ) ^ β.val * ((I + 3 : ℕ) : ℝ) ^ l *
          ((d : ℝ) ^ atRemovedCircles σ π β b * (m : ℝ) ^ atRemovedSquares σ π β b /
            (d : ℝ) ^ (β.val + l + atTraceLoss σ π)) := by
        rw [div_pow, pow_add, pow_add]
        ring
    _ ≤ ((2 * I + 4 : ℕ) : ℝ) ^ β.val * ((2 * I + 4 : ℕ) : ℝ) ^ l *
          ((d : ℝ) ^ atRemovedCircles σ π β b * (m : ℝ) ^ atRemovedSquares σ π β b /
            (d : ℝ) ^ (β.val + l + atTraceLoss σ π)) := by
        gcongr
    _ = ((2 * I + 4 : ℕ) : ℝ) ^ (β.val + l) *
          ((d : ℝ) ^ atRemovedCircles σ π β b * (m : ℝ) ^ atRemovedSquares σ π β b /
            (d : ℝ) ^ (β.val + l + atTraceLoss σ π)) := by ring
    _ ≤ ((2 * I + 4 : ℕ) : ℝ) ^ 4 *
          ((d : ℝ) ^ atRemovedCircles σ π β b * (m : ℝ) ^ atRemovedSquares σ π β b /
            (d : ℝ) ^ (β.val + l + atTraceLoss σ π)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hI1 hlow) (by positivity)
    _ = ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (d : ℝ) ^ atRemovedCircles σ π β b *
          (m : ℝ) ^ atRemovedSquares σ π β b / (d : ℝ) ^ (β.val + l + atTraceLoss σ π) := by ring


/-- Pruning plus the removed square count recovers all decorated squares. -/
theorem atShape_squares_add (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) :
    (atShape σ π β b).squares + atRemovedSquares σ π β b =
      σ.squares + freshSquares π.1 := by
  have h1 : (atShape σ π β b).squares = (atRaw σ π β b).keptSquares.card := rfl
  have h2 : (atRaw σ π β b).keptSquares.card ≤ (atRaw σ π β b).squares :=
    le_of_le_of_eq (Finset.card_le_univ _) (Fintype.card_fin _)
  have h3 : (atRaw σ π β b).squares = (atDecorated σ π).shape.squares := rfl
  have h4 := atDecorated_squares σ π
  unfold atRemovedSquares
  omega

/-- **Single-term mass.** Local linearization contributes a fixed index-dependent
constant, while the complete effective dimension exponent controls the decay. -/
theorem atMass_le (σ : BipartiteShape) {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool) (r : ℤ)
    (he : atCoeff σ d m π β b ≠ 0 →
      atEffTwice σ π β b ≤ GeometricWord.twiceExponent σ + r) :
    |atCoeff σ d m π β b| * GeometricWord.shapeWeight d γ (atShape σ π β b) ≤
      ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2 *
        GeometricWord.shapeWeight d γ σ * (d : ℝ) ^ ((r : ℝ) / 2) := by
  have hx0 : (0 : ℝ) < d := by linarith
  have hB : 0 ≤ ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2 *
      GeometricWord.shapeWeight d γ σ * (d : ℝ) ^ ((r : ℝ) / 2) := by
    have := GeometricWord.shapeWeight_nonneg d hγ0.le σ
    positivity
  by_cases hc0 : atCoeff σ d m π β b = 0
  · rw [hc0, abs_zero, zero_mul]
    exact hB
  have heff := he hc0
  have heff' : GeometricWord.twiceExponent (atShape σ π β b) -
      2 * ((atLowerings β b + atTraceLoss σ π : ℕ) : ℤ) +
      2 * (atRemovedCircles σ π β b : ℤ) + 4 * (atRemovedSquares σ π β b : ℤ) ≤
        GeometricWord.twiceExponent σ + r := by
    unfold atEffTwice at heff
    push_cast
    omega
  have hsq := atShape_squares_add σ π β b
  have hc := abs_atCoeff_le (d := d) (m := m) σ hI hd π β b
  have hw := atShape_hermiteFactorialWeight_le σ hI π β b
  -- the `d`-exponent
  have heR : ((GeometricWord.twiceExponent (atShape σ π β b) : ℤ) : ℝ) -
      2 * ((atLowerings β b + atTraceLoss σ π) : ℝ) + 2 * (atRemovedCircles σ π β b : ℝ) +
        4 * (atRemovedSquares σ π β b : ℝ) ≤
          ((GeometricWord.twiceExponent σ : ℤ) : ℝ) + (r : ℝ) := by
    exact_mod_cast heff'
  have hpow : (d : ℝ) ^ atRemovedCircles σ π β b * (d : ℝ) ^ (2 * atRemovedSquares σ π β b) *
      (d : ℝ) ^ ((GeometricWord.twiceExponent (atShape σ π β b) : ℝ) / 2) /
        (d : ℝ) ^ (atLowerings β b + atTraceLoss σ π) ≤
          (d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) * (d : ℝ) ^ ((r : ℝ) / 2) := by
    rw [← Real.rpow_natCast (d : ℝ) (atRemovedCircles σ π β b),
      ← Real.rpow_natCast (d : ℝ) (2 * atRemovedSquares σ π β b),
      ← Real.rpow_natCast (d : ℝ) ((atLowerings β b + atTraceLoss σ π)), ← Real.rpow_add hx0, ← Real.rpow_add hx0,
      ← Real.rpow_sub hx0, ← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hd
    push_cast
    linarith
  have hm_pow : (m : ℝ) ^ atRemovedSquares σ π β b =
      (γ / 2) ^ atRemovedSquares σ π β b * (d : ℝ) ^ (2 * atRemovedSquares σ π β b) := by
    rw [hm, mul_pow, ← pow_mul]
  have hcx : |atCoeff σ d m π β b| *
      (d : ℝ) ^ ((GeometricWord.twiceExponent (atShape σ π β b) : ℝ) / 2) ≤
        ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (γ / 2) ^ atRemovedSquares σ π β b *
          ((d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) * (d : ℝ) ^ ((r : ℝ) / 2)) := by
    have hX0 : 0 ≤ (d : ℝ) ^ ((GeometricWord.twiceExponent (atShape σ π β b) : ℝ) / 2) :=
      Real.rpow_nonneg hx0.le _
    calc |atCoeff σ d m π β b| *
          (d : ℝ) ^ ((GeometricWord.twiceExponent (atShape σ π β b) : ℝ) / 2)
        ≤ (((2 * I + 4 : ℕ) : ℝ) ^ 4 * (d : ℝ) ^ atRemovedCircles σ π β b *
            (m : ℝ) ^ atRemovedSquares σ π β b / (d : ℝ) ^ (atLowerings β b + atTraceLoss σ π)) *
            (d : ℝ) ^ ((GeometricWord.twiceExponent (atShape σ π β b) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hc hX0
      _ = ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (γ / 2) ^ atRemovedSquares σ π β b *
            ((d : ℝ) ^ atRemovedCircles σ π β b * (d : ℝ) ^ (2 * atRemovedSquares σ π β b) *
            (d : ℝ) ^ ((GeometricWord.twiceExponent (atShape σ π β b) : ℝ) / 2) /
              (d : ℝ) ^ (atLowerings β b + atTraceLoss σ π)) := by
          rw [hm_pow]
          ring
      _ ≤ ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (γ / 2) ^ atRemovedSquares σ π β b *
            ((d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) * (d : ℝ) ^ ((r : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  -- the `γ`-power
  have hγpow : (γ / 2) ^ atRemovedSquares σ π β b *
      γ ^ (((atShape σ π β b).squares : ℝ) / 2) ≤ γ ^ ((σ.squares : ℝ) / 2) := by
    have h1 : (γ / 2) ^ atRemovedSquares σ π β b ≤
        γ ^ ((atRemovedSquares σ π β b : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    calc (γ / 2) ^ atRemovedSquares σ π β b * γ ^ (((atShape σ π β b).squares : ℝ) / 2)
        ≤ γ ^ ((atRemovedSquares σ π β b : ℕ) : ℝ) *
            γ ^ (((atShape σ π β b).squares : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = γ ^ ((atRemovedSquares σ π β b : ℝ) + ((atShape σ π β b).squares : ℝ) / 2) := by
          rw [Real.rpow_add hγ0]
      _ ≤ γ ^ ((σ.squares : ℝ) / 2) := by
          apply Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1
          have h2 : σ.squares ≤ (atShape σ π β b).squares + atRemovedSquares σ π β b := by
            rw [hsq]
            exact Nat.le_add_right _ _
          have h3 : (σ.squares : ℝ) ≤ ((atShape σ π β b).squares : ℝ) +
              (atRemovedSquares σ π β b : ℝ) := by exact_mod_cast h2
          have h4 : (0 : ℝ) ≤ (atRemovedSquares σ π β b : ℝ) := Nat.cast_nonneg _
          linarith
  -- the Hermite weight
  have hW : Real.sqrt (GeometricWord.hermiteFactorialWeight (atShape σ π β b)) ≤
      Real.sqrt (GeometricWord.hermiteFactorialWeight σ) *
        (((I + 4).factorial : ℕ) : ℝ) ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (((I + 4).factorial : ℕ) : ℝ) ^ 2),
      ← Real.sqrt_mul (Nat.cast_nonneg _)]
    apply Real.sqrt_le_sqrt
    have hF1 : (1 : ℝ) ≤ (((I + 4).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h8 : (GeometricWord.hermiteFactorialWeight (atShape σ π β b) : ℝ) ≤
        (GeometricWord.hermiteFactorialWeight σ : ℝ) * (((I + 4).factorial : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast hw
    calc (GeometricWord.hermiteFactorialWeight (atShape σ π β b) : ℝ)
        ≤ (GeometricWord.hermiteFactorialWeight σ : ℝ) * (((I + 4).factorial : ℕ) : ℝ) ^ 3 := h8
      _ ≤ (GeometricWord.hermiteFactorialWeight σ : ℝ) * (((I + 4).factorial : ℕ) : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF1 (by norm_num)) (Nat.cast_nonneg _)
      _ = (GeometricWord.hermiteFactorialWeight σ : ℝ) *
          ((((I + 4).factorial : ℕ) : ℝ) ^ 2) ^ 2 := by ring
  unfold GeometricWord.shapeWeight
  calc |atCoeff σ d m π β b| *
        ((d : ℝ) ^ ((GeometricWord.twiceExponent (atShape σ π β b) : ℝ) / 2) *
          (γ ^ (((atShape σ π β b).squares : ℝ) / 2) *
            Real.sqrt (GeometricWord.hermiteFactorialWeight (atShape σ π β b))))
      = (|atCoeff σ d m π β b| *
          (d : ℝ) ^ ((GeometricWord.twiceExponent (atShape σ π β b) : ℝ) / 2)) *
          (γ ^ (((atShape σ π β b).squares : ℝ) / 2) *
            Real.sqrt (GeometricWord.hermiteFactorialWeight (atShape σ π β b))) := by ring
    _ ≤ (((2 * I + 4 : ℕ) : ℝ) ^ 4 * (γ / 2) ^ atRemovedSquares σ π β b *
          ((d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) * (d : ℝ) ^ ((r : ℝ) / 2))) *
          (γ ^ (((atShape σ π β b).squares : ℝ) / 2) *
            Real.sqrt (GeometricWord.hermiteFactorialWeight (atShape σ π β b))) :=
        mul_le_mul_of_nonneg_right hcx (by positivity)
    _ = ((2 * I + 4 : ℕ) : ℝ) ^ 4 *
          ((d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) * (d : ℝ) ^ ((r : ℝ) / 2)) *
          ((γ / 2) ^ atRemovedSquares σ π β b * γ ^ (((atShape σ π β b).squares : ℝ) / 2)) *
            Real.sqrt (GeometricWord.hermiteFactorialWeight (atShape σ π β b)) := by ring
    _ ≤ ((2 * I + 4 : ℕ) : ℝ) ^ 4 *
          ((d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) * (d : ℝ) ^ ((r : ℝ) / 2)) *
          γ ^ ((σ.squares : ℝ) / 2) *
            (Real.sqrt (GeometricWord.hermiteFactorialWeight σ) *
              (((I + 4).factorial : ℕ) : ℝ) ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hγpow (by positivity)) hW
          (Real.sqrt_nonneg _) (by positivity)
    _ = ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2 *
          ((d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) *
            (γ ^ ((σ.squares : ℝ) / 2) * Real.sqrt (GeometricWord.hermiteFactorialWeight σ))) *
          (d : ℝ) ^ ((r : ℝ) / 2) := by ring

/-- Every non-beta term gains one half-power of the dimension. -/
theorem atRestMass_le (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (hπ : π ≠ betaPattern σ) :
    |atCoeff σ d m π β b| * GeometricWord.shapeWeight d γ (atShape σ π β b) ≤
      ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2 *
        GeometricWord.shapeWeight d γ σ * (d : ℝ) ^ (-(1 : ℝ) / 2) := by
  have horder : atCoeff σ d m π β b ≠ 0 →
      atEffTwice σ π β b ≤ GeometricWord.twiceExponent σ + (-1) := by
    intro hc
    have h := atEffTwice_le σ hσ π β b hc
    simpa only [ite_eq_right hπ, sub_eq_add_neg] using h
  simpa only [Int.cast_neg, Int.cast_one] using
    atMass_le σ hI hd hm hγ0 hγ1 π β b (-1) horder

/-- The whole insertion, including beta, never increases source order. -/
theorem atMass_le_source (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    |atCoeff σ d m π β b| * GeometricWord.shapeWeight d γ (atShape σ π β b) ≤
      ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2 *
        GeometricWord.shapeWeight d γ σ := by
  have h := atMass_le σ hI hd hm hγ0 hγ1 π β b 0 (fun hc => by
    have he := atEffTwice_le σ hσ π β b hc
    split_ifs at he <;> omega)
  simpa only [Int.cast_zero, zero_div, Real.rpow_zero, mul_one] using h

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `insertion_lift_family_mass` -/

section

/-! # Polynomial family costs for the non-beta diagonal-lift terms

The local insertion has only polynomially many patterns. Its coefficient mass
retains the source branching budget and gains a half-power of the dimension.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

/-- A complete second-Hermite and two-output linearization choice. -/
abbrev ATTerm (σ : BipartiteShape) := ATPattern σ × Fin 3 × (Fin 2 → Bool)

/-- The terms outside the unique beta pattern. -/
abbrev ATRestTerm (σ : BipartiteShape) := {t : ATTerm σ // t.1 ≠ betaPattern σ}

theorem card_atPattern_le (σ : BipartiteShape) :
    Fintype.card (ATPattern σ) ≤ (σ.squares + 1) * (σ.circles + 1) ^ 2 * (σ.circles + 3) := by
  rw [Fintype.card_sigma]
  calc (∑ p : Pattern σ, Fintype.card (Option (Fin (decorated σ p).shape.circles)))
      ≤ ∑ _p : Pattern σ, (σ.circles + 3 : ℕ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        simp only [Fintype.card_option, Fintype.card_fin]
        have h := decorated_circles σ p
        unfold freshCircles at h
        split_ifs at h <;> omega
    _ = (σ.squares + 1) * (σ.circles + 1) ^ 2 * (σ.circles + 3) := by
        simp [Pattern, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
          pow_two, mul_assoc]

theorem card_atTerm_le (σ : BipartiteShape) :
    Fintype.card (ATTerm σ) ≤ 12 * (σ.vertexCount + 3) ^ 4 := by
  have hpat := card_atPattern_le σ
  have hs : σ.squares + 1 ≤ σ.vertexCount + 3 := by unfold vertexCount; omega
  have hc : σ.circles + 1 ≤ σ.vertexCount + 3 := by unfold vertexCount; omega
  have hc3 : σ.circles + 3 ≤ σ.vertexCount + 3 := by unfold vertexCount; omega
  calc Fintype.card (ATTerm σ) = 12 * Fintype.card (ATPattern σ) := by
        simp [ATTerm, Fintype.card_prod , Fintype.card_bool, mul_comm]
    _ ≤ 12 * ((σ.squares + 1) * (σ.circles + 1) ^ 2 * (σ.circles + 3)) :=
        Nat.mul_le_mul_left _ hpat
    _ ≤ 12 * ((σ.vertexCount + 3) * (σ.vertexCount + 3) ^ 2 * (σ.vertexCount + 3)) := by
        gcongr
    _ = 12 * (σ.vertexCount + 3) ^ 4 := by ring

theorem card_atRestTerm_le (σ : BipartiteShape) :
    Fintype.card (ATRestTerm σ) ≤ 12 * (σ.vertexCount + 3) ^ 4 :=
  (Fintype.card_subtype_le _).trans (card_atTerm_le σ)

/-- The only scalar cost depending on the index bound. -/
noncomputable def atMassConst (I : ℕ) : ℝ :=
  ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2

theorem atMassConst_nonneg (I : ℕ) : 0 ≤ atMassConst I := by
  unfold atMassConst
  positivity

/-- Signed non-beta terms arising from a finite source combination. -/
abbrev ATRestFamily {ι : Type} (σ : ι → BipartiteShape) := Σ i, ATRestTerm (σ i)

/-- A uniform polynomial cardinality cost can be factored out of the source mass. -/
theorem sum_atRestFamily_le {ι : Type} [Fintype ι] (σ : ι → BipartiteShape)
    {N : ℕ} (hN : ∀ i, (σ i).vertexCount ≤ N) (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i) :
    (∑ t : ATRestFamily σ, h t.1) ≤ (12 * ((N + 3 : ℕ) : ℝ) ^ 4) * ∑ i, h i := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change (∑ _y : ATRestTerm (σ i), h i) ≤ (12 * ((N + 3 : ℕ) : ℝ) ^ 4) * h i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right ?_ (hh i)
  have hc : Fintype.card (ATRestTerm (σ i)) ≤ 12 * (N + 3) ^ 4 :=
    (card_atRestTerm_le (σ i)).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hN i) 3) 4))
  exact_mod_cast hc

/-- The weighted non-beta family keeps the source budget, up to a fixed local
factor and a fourth-degree pattern count. This accepts any weights with the
local transfer bound `g ≤ F f`, including the constructed branching weights. -/
theorem atRestFamily_mass_le {ι : Type} [Fintype ι] (σ : ι → BipartiteShape)
    (c f : ι → ℝ) (g : ATRestFamily σ → ℝ) {d m I N : ℕ} {γ F : ℝ}
    (hσ : ∀ i, GeometricWord.Admissible (σ i))
    (hI : ∀ i u w, (σ i).index u w ≤ I) (hN : ∀ i, (σ i).vertexCount ≤ N)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ t, 0 ≤ g t) (hF : 0 ≤ F)
    (hgf : ∀ t, g t ≤ F * f t.1)
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ t : ATRestFamily σ,
      |c t.1 * atCoeff (σ t.1) d m t.2.1.1 t.2.1.2.1 t.2.1.2.2| *
        GeometricWord.shapeWeight d γ (atShape (σ t.1) t.2.1.1 t.2.1.2.1 t.2.1.2.2) * g t) ≤
      (12 * ((N + 3 : ℕ) : ℝ) ^ 4) * atMassConst I * F *
        (∑ i, |c i| * GeometricWord.shapeWeight d γ (σ i) * f i) *
          (d : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hw (i : ι) : 0 ≤ GeometricWord.shapeWeight d γ (σ i) :=
    GeometricWord.shapeWeight_nonneg d hγ0.le (σ i)
  have hK := atMassConst_nonneg I
  have hloc (t : ATRestFamily σ) := atRestMass_le (σ t.1) (hσ t.1) (hI t.1)
    hd hm hγ0 hγ1 t.2.1.1 t.2.1.2.1 t.2.1.2.2 t.2.2
  calc (∑ t : ATRestFamily σ,
        |c t.1 * atCoeff (σ t.1) d m t.2.1.1 t.2.1.2.1 t.2.1.2.2| *
          GeometricWord.shapeWeight d γ (atShape (σ t.1) t.2.1.1 t.2.1.2.1 t.2.1.2.2) * g t)
      ≤ ∑ t : ATRestFamily σ, (|c t.1| * GeometricWord.shapeWeight d γ (σ t.1) * f t.1) *
          (atMassConst I * F * (d : ℝ) ^ (-(1 : ℝ) / 2)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [abs_mul]
        have hl : |atCoeff (σ t.1) d m t.2.1.1 t.2.1.2.1 t.2.1.2.2| *
            GeometricWord.shapeWeight d γ (atShape (σ t.1) t.2.1.1 t.2.1.2.1 t.2.1.2.2) ≤
              atMassConst I * GeometricWord.shapeWeight d γ (σ t.1) *
                (d : ℝ) ^ (-(1 : ℝ) / 2) := hloc t
        have hwt := hw t.1
        have hh := mul_le_mul_of_nonneg_left
          (mul_le_mul hl (hgf t) (hg t) (by positivity)) (abs_nonneg (c t.1))
        convert hh using 1 <;> ring
    _ = (∑ t : ATRestFamily σ, |c t.1| * GeometricWord.shapeWeight d γ (σ t.1) * f t.1) *
          (atMassConst I * F * (d : ℝ) ^ (-(1 : ℝ) / 2)) := by rw [Finset.sum_mul]
    _ ≤ ((12 * ((N + 3 : ℕ) : ℝ) ^ 4) *
          ∑ i, |c i| * GeometricWord.shapeWeight d γ (σ i) * f i) *
            (atMassConst I * F * (d : ℝ) ^ (-(1 : ℝ) / 2)) := by
        apply mul_le_mul_of_nonneg_right
          (sum_atRestFamily_le σ hN _ (fun i =>
            mul_nonneg (mul_nonneg (abs_nonneg _) (hw i)) (hf i)))
        positivity
    _ = _ := by ring

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `insertion_lift_parity` -/

section

/-! # Parity and admissibility of the diagonal-lift terms -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

variable {d m : ℕ}

/-- The second-Hermite step preserves each individual index modulo two. -/
theorem cast_h2Row_mod_two {n : ℕ} (r : Fin n → ℕ) (a : Fin n) (β : Fin 3)
    (hβ : β.val ≤ r a) (w : Fin n) : (h2Row r a β w : ZMod 2) = (r w : ZMod 2) := by
  by_cases hw : w = a
  · subst w
    have he : h2Index (r a) β + 2 * β.val = r a + 2 := by
      have := β.isLt
      unfold h2Index
      omega
    have hh := congrArg (fun n : ℕ => (n : ZMod 2)) he
    simpa only [h2Row, Function.update_self, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero] using hh
  · rw [h2Row, Function.update_of_ne hw]

private theorem evenColumns_addSquare (σ : BipartiteShape)
    (h : ∀ c, ∑ s, (σ.index s c : ZMod 2) = 0) :
    ∀ c, ∑ s, (σ.addSquare.index s c : ZMod 2) = 0 := by
  intro c
  change (∑ s : Fin (σ.squares + 1),
    ((Fin.cases 0 (fun u => σ.index u c) s : ℕ) : ZMod 2)) = 0
  rw [Fin.sum_univ_succ]
  simpa only [Fin.cases_zero, Fin.cases_succ, Nat.cast_zero, zero_add] using h c

private theorem evenColumns_addCircle (σ : BipartiteShape)
    (h : ∀ c, ∑ s, (σ.index s c : ZMod 2) = 0) :
    ∀ c, ∑ s, (σ.addCircle.index s c : ZMod 2) = 0 := by
  intro c
  refine Fin.cases ?_ (fun c => ?_) c
  · change (∑ s, ((0 : ℕ) : ZMod 2)) = 0
    simp
  · exact h c

private theorem outputDecorated_evenColumns (σ : BipartiteShape)
    (h : ∀ c, ∑ s, (σ.index s c : ZMod 2) = 0) (π : Pattern σ) :
    ∀ c, ∑ s, ((decorated σ π).shape.index s c : ZMod 2) = 0 := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩
  · exact evenColumns_addCircle _ (evenColumns_addCircle _ (evenColumns_addSquare σ h))
  · exact evenColumns_addCircle _ (evenColumns_addSquare σ h)
  · exact evenColumns_addCircle _ (evenColumns_addSquare σ h)
  · exact evenColumns_addSquare σ h
  · exact evenColumns_addCircle _ (evenColumns_addCircle σ h)
  · exact evenColumns_addCircle σ h
  · exact evenColumns_addCircle σ h
  · exact h

private theorem outputDecorated_evenRows (σ : BipartiteShape) (h : EvenRows σ)
    (π : Pattern σ) : EvenRows (decorated σ π).shape := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩
  · exact h.addSquare.addCircle.addCircle.withBoundary _ _
  · exact h.addSquare.addCircle.withBoundary _ _
  · exact h.addSquare.addCircle.withBoundary _ _
  · exact h.addSquare.withBoundary _ _
  · exact h.addCircle.addCircle.withBoundary _ _
  · exact h.addCircle.withBoundary _ _
  · exact h.addCircle.withBoundary _ _
  · exact h.withBoundary _ _

theorem atDecorated_evenRows (σ : BipartiteShape) (h : EvenRows σ) (π : ATPattern σ) :
    EvenRows (atDecorated σ π).shape := by
  rcases π with ⟨π, _ | c⟩
  · exact (outputDecorated_evenRows σ h π).addCircle
  · exact outputDecorated_evenRows σ h π

theorem atDecorated_evenColumns (σ : BipartiteShape)
    (h : ∀ c, ∑ s, (σ.index s c : ZMod 2) = 0) (π : ATPattern σ) :
    ∀ c, ∑ s, ((atDecorated σ π).shape.index s c : ZMod 2) = 0 := by
  rcases π with ⟨π, _ | c⟩
  · exact evenColumns_addCircle _ (outputDecorated_evenColumns σ h π)
  · exact outputDecorated_evenColumns σ h π

/-- The second-Hermite factor is even; the two output factors are exactly the
two odd columns after changing the row. -/
theorem boundaryParity_setRow_h2_two (σ : BipartiteShape) (u : Fin σ.squares)
    (a : Fin σ.circles) (D : Fin 2 → Fin σ.circles) (β : Fin 3) (b : Fin 2 → Bool)
    (hrow : EvenRows σ) (hcol : ∀ c, ∑ s, (σ.index s c : ZMod 2) = 0)
    (hβ : β.val ≤ σ.index u a) (hv : LinValid 2 (h2Row (σ.index u) a β) D b) :
    EvenRows (σ.setRow u (linIndex 2 (h2Row (σ.index u) a β) D b)) ∧
    BoundaryColumns (σ.setRow u (linIndex 2 (h2Row (σ.index u) a β) D b)) (D 0) (D 1) := by
  have hnew (w : Fin σ.circles) :
      (linIndex 2 (h2Row (σ.index u) a β) D b w : ZMod 2) =
        (σ.index u w : ZMod 2) + ∑ i, if D i = w then 1 else 0 := by
    rw [cast_linIndex_mod_two _ _ b hv, cast_h2Row_mod_two _ _ β hβ]
  constructor
  · change ∀ s : Fin σ.squares, (∑ c : Fin σ.circles,
      ((if s = u then linIndex 2 (h2Row (σ.index u) a β) D b c else σ.index s c) : ℕ) : ZMod 2) = 0
    intro s
    by_cases hs : s = u
    · subst s
      simp only [ite_true]
      simp_rw [hnew]
      rw [Finset.sum_add_distrib, hrow u, zero_add, Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rfl
    · simpa only [ite_eq_right hs] using hrow s
  · change ∀ c : Fin σ.circles, (∑ s : Fin σ.squares,
      ((if s = u then linIndex 2 (h2Row (σ.index u) a β) D b c else σ.index s c) : ℕ) : ZMod 2) =
      (if c = D 0 then 1 else 0) + (if c = D 1 then 1 else 0)
    intro c
    have he : ∀ s : Fin σ.squares,
        (((if s = u then linIndex 2 (h2Row (σ.index u) a β) D b c else σ.index s c) : ℕ) : ZMod 2) =
        (σ.index s c : ZMod 2) + (if s = u then ∑ i, if D i = c then 1 else 0 else 0) := by
      intro s
      by_cases hs : s = u
      · subst s
        simpa only [ite_true] using hnew c
      · simp only [ite_eq_right hs, add_zero]
    simp_rw [he]
    rw [Finset.sum_add_distrib, hcol c, zero_add]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.sum_univ_two]
    simp only [eq_comm]

theorem atRaw_boundaryParity (σ : BipartiteShape) (hrow : EvenRows σ)
    (hcol : ∀ c, ∑ s, (σ.index s c : ZMod 2) = 0)
    (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (hc : atCoeff σ d m π β b ≠ 0) :
    EvenRows (atRaw σ π β b) ∧
    BoundaryColumns (atRaw σ π β b) (atRaw σ π β b).left (atRaw σ π β b).right := by
  obtain ⟨-, hβ, hv⟩ := at_valid_of_coeff_ne_zero σ π β b hc
  exact boundaryParity_setRow_h2_two (atDecorated σ π).shape (atDecorated σ π).sq
    (atDecorated σ π).target (atDec σ π) β b (atDecorated_evenRows σ hrow π)
    (atDecorated_evenColumns σ hcol π) hβ hv

/-- Doubly even inputs give admissible pruned output shapes, including the
disconnected trace forests; parity places both output boundaries in one component. -/
theorem admissible_atShape (σ : BipartiteShape) (hrow : EvenRows σ)
    (hcol : ∀ c, ∑ s, (σ.index s c : ZMod 2) = 0)
    (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (hc : atCoeff σ d m π β b ≠ 0) : GeometricWord.Admissible (atShape σ π β b) := by
  obtain ⟨hr, hp⟩ := atRaw_boundaryParity σ hrow hcol π β b hc
  exact admissible_prune_of_boundaryParity (atRaw σ π β b) hr hp
    (at_valid_of_coeff_ne_zero σ π β b hc).1

theorem atShape_boundaryParity (σ : BipartiteShape) (hrow : EvenRows σ)
    (hcol : ∀ c, ∑ s, (σ.index s c : ZMod 2) = 0)
    (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (hc : atCoeff σ d m π β b ≠ 0) :
    EvenRows (atShape σ π β b) ∧
    BoundaryColumns (atShape σ π β b) (atShape σ π β b).left (atShape σ π β b).right := by
  obtain ⟨hr, hp⟩ := atRaw_boundaryParity σ hrow hcol π β b hc
  exact ⟨hr.prune, hp.prune⟩

end EllipsoidFitting.Graph.BetaInsertion

end
