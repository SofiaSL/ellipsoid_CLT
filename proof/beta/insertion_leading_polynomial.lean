import proof.beta.insertion_order
import proof.beta.insertion_lift_parity
import proof.boundary_parity
import proof.vertical.long_single_normal

/-!
# Insertion leading polynomial

This module collects the following parts, each in its own section:

- `insertion_fresh_geometry`: Fresh diagonal-closure inputs of the second insertion stage
- `insertion_leading`: The fresh-sample diagonal closure and its leading shape
- `insertion_leading_polynomial`: The compatibility bridge from the generic fresh diagonal closure to the existing source-polynomial interface. The core geometry does not depend on the vertical kernel.
-/

/-! ## `insertion_fresh_geometry` -/

section

/-!
# Fresh diagonal-closure inputs of the second insertion stage

The output of a nonzero fresh-sample closure term cannot be isolated. Pruning
therefore gives an admissible diagonal shape, with no redesignation required.
The source boundary parity is canceled by the two degree-one factors, while
the second-Hermite factor preserves parity. All nonzero closure terms have
even row and column sums. These are precisely the input facts needed by AT.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

variable {d m : ℕ}

/-- The fresh-sample half never has an isolated output, including old output collisions. -/
theorem d0Fresh_output_active (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (x : Option (Fin σ.circles)) (β : Fin 3) (b : Fin 2 → Bool)
    (hc : d0Coeff σ d m (none, x) β b ≠ 0) :
    ∃ u, (d0Raw σ (none, x) β b).index u (d0Raw σ (none, x) β b).left ≠ 0 := by
  by_contra h
  push Not at h
  exact (d0_old_of_isolated σ hσ (none, x) β b hc h).1 rfl

/-- Every nonzero fresh-sample closure term is an admissible input to AT. -/
theorem d0Fresh_admissible (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (x : Option (Fin σ.circles)) (β : Fin 3) (b : Fin 2 → Bool)
    (hc : d0Coeff σ d m (none, x) β b ≠ 0) :
    GeometricWord.Admissible (d0Shape σ (none, x) β b) := by
  have hL := d0Fresh_output_active σ hσ x β b hc
  have hdiag := d0Raw_left_eq_right σ (none, x) β b
  have hR : ∃ u, (d0Raw σ (none, x) β b).index u (d0Raw σ (none, x) β b).right ≠ 0 := by
    simpa only [← hdiag] using hL
  apply admissible_prune _ hL hR
  rw [← hdiag]
  exact Reach.base

/-- Absorbing the two source boundary factors closes their parity. -/
theorem evenParity_setRow_h2_two (σ : BipartiteShape) (u : Fin σ.squares)
    (a : Fin σ.circles) (D : Fin 2 → Fin σ.circles) (β : Fin 3) (b : Fin 2 → Bool)
    (hrow : EvenRows σ) (hcol : BoundaryColumns σ (D 0) (D 1))
    (hβ : β.val ≤ σ.index u a) (hv : LinValid 2 (h2Row (σ.index u) a β) D b) :
    EvenRows (σ.setRow u (linIndex 2 (h2Row (σ.index u) a β) D b)) ∧
    ∀ c, ∑ s, ((σ.setRow u (linIndex 2 (h2Row (σ.index u) a β) D b)).index s c : ZMod 2) = 0 := by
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
      ((if s = u then linIndex 2 (h2Row (σ.index u) a β) D b c else σ.index s c) : ℕ) : ZMod 2) = 0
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
    rw [Finset.sum_add_distrib, hcol c]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.sum_univ_two]
    simp only [eq_comm (a := c)]
    ring_nf
    simp only [show (2 : ZMod 2) = 0 from rfl, mul_zero , add_zero ]

/-- The undecorated closure shape retains the original source parity. -/
theorem d0Decorated_boundaryParity (σ : BipartiteShape)
    (hrow : EvenRows σ) (hcol : BoundaryColumns σ σ.left σ.right) (π : D0Pattern σ) :
    EvenRows (d0Decorated σ π).shape ∧ BoundaryColumns (d0Decorated σ π).shape
      ((d0Decorated σ π).dec 0) ((d0Decorated σ π).dec 1) := by
  rcases π with ⟨_ | u, _ | x⟩
  · exact ⟨hrow.addSquare.addCircle.withBoundary _ _, hcol.addSquare.addCircle.withBoundary _ _⟩
  · exact ⟨hrow.addSquare.withBoundary _ _, hcol.addSquare.withBoundary _ _⟩
  · exact ⟨hrow.addCircle.withBoundary _ _, hcol.addCircle.withBoundary _ _⟩
  · exact ⟨hrow.withBoundary _ _, hcol.withBoundary _ _⟩

/-- Every valid raw closure term has even rows and even columns. -/
theorem d0Raw_evenParity (σ : BipartiteShape) (hrow : EvenRows σ)
    (hcol : BoundaryColumns σ σ.left σ.right) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (hc : d0Coeff σ d m π β b ≠ 0) :
    EvenRows (d0Raw σ π β b) ∧ ∀ c, ∑ s, ((d0Raw σ π β b).index s c : ZMod 2) = 0 := by
  obtain ⟨hr, hp⟩ := d0Decorated_boundaryParity σ hrow hcol π
  obtain ⟨hβ, hv⟩ := d0_valid_of_coeff_ne_zero σ π β b hc
  exact evenParity_setRow_h2_two (d0Decorated σ π).shape (d0Decorated σ π).sq
    (d0Decorated σ π).out (d0Decorated σ π).dec β b hr hp hβ hv

/-- The all-even parity is retained by pruning; no connectedness assumption is needed. -/
theorem d0Shape_evenParity (σ : BipartiteShape) (hrow : EvenRows σ)
    (hcol : BoundaryColumns σ σ.left σ.right) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (hc : d0Coeff σ d m π β b ≠ 0) :
    EvenRows (d0Shape σ π β b) ∧ ∀ c, ∑ s, ((d0Shape σ π β b).index s c : ZMod 2) = 0 := by
  obtain ⟨hr, hp⟩ := d0Raw_evenParity σ hrow hcol π β b hc
  have hb : BoundaryColumns (d0Raw σ π β b) (d0Raw σ π β b).left (d0Raw σ π β b).right := by
    intro c
    rw [hp c, d0Raw_left_eq_right]
    split_ifs <;> decide
  refine ⟨hr.prune, ?_⟩
  intro c
  have hh := hb.prune c
  change (∑ s, ((d0Shape σ π β b).index s c : ZMod 2)) =
    (if c = (d0Shape σ π β b).left then 1 else 0) +
      (if c = (d0Shape σ π β b).right then 1 else 0) at hh
  rw [d0Shape_left_eq_right σ π β b] at hh
  by_cases h : c = (d0Shape σ π β b).right <;>
    simpa [h, show (1 + 1 : ZMod 2) = 0 by decide] using hh

theorem d0Shape_boundaryParity (σ : BipartiteShape) (hrow : EvenRows σ)
    (hcol : BoundaryColumns σ σ.left σ.right) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (hc : d0Coeff σ d m π β b ≠ 0) :
    EvenRows (d0Shape σ π β b) ∧ BoundaryColumns (d0Shape σ π β b)
      (d0Shape σ π β b).left (d0Shape σ π β b).right := by
  obtain ⟨hr, hp⟩ := d0Shape_evenParity σ hrow hcol π β b hc
  refine ⟨hr, ?_⟩
  intro c
  rw [hp c, d0Shape_left_eq_right]
  split_ifs <;> decide

/-- The complete admissibility/parity contract for every nonzero fresh term sent to AT. -/
theorem d0Fresh_atInput (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) (hrow : EvenRows σ)
    (hcol : BoundaryColumns σ σ.left σ.right) (x : Option (Fin σ.circles))
    (β : Fin 3) (b : Fin 2 → Bool) (hc : d0Coeff σ d m (none, x) β b ≠ 0) :
    GeometricWord.Admissible (d0Shape σ (none, x) β b) ∧ EvenRows (d0Shape σ (none, x) β b) ∧
      ∀ c, ∑ s, ((d0Shape σ (none, x) β b).index s c : ZMod 2) = 0 :=
  ⟨d0Fresh_admissible σ hσ x β b hc, d0Shape_evenParity σ hrow hcol (none, x) β b hc⟩

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `insertion_leading` -/

section

/-!
# The fresh-sample diagonal closure and its leading shape

The fresh leading shape adds a square `t` and a diagonal output circle `a`,
with indices `t(a)=2`, `t(L)=t(R)=1`. Old indices are unchanged. The leading
matrix identity requires distinct source boundaries; all structural definitions
and the fresh-sample pattern expansion also allow diagonal source shapes.
-/

open Matrix Polynomial
open scoped BigOperators Classical
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

variable {d m : ℕ}

/-- The leading diagonal closure, with the new square and output circle first. -/
abbrev zLead (σ : BipartiteShape) : BipartiteShape where
  squares := σ.squares + 1
  circles := σ.circles + 1
  index := Fin.cases
    (Fin.cases 2 (fun w => (if w = σ.left then 1 else 0) +
      (if w = σ.right then 1 else 0)))
    (fun u => Fin.cases 0 (fun w => σ.index u w))
  left := 0
  right := 0

@[simp] theorem zLead_squares (σ : BipartiteShape) : (zLead σ).squares = σ.squares + 1 := rfl
@[simp] theorem zLead_circles (σ : BipartiteShape) : (zLead σ).circles = σ.circles + 1 := rfl
@[simp] theorem zLead_left (σ : BipartiteShape) : (zLead σ).left = 0 := rfl
@[simp] theorem zLead_right (σ : BipartiteShape) : (zLead σ).right = 0 := rfl

theorem zLead_left_eq_right (σ : BipartiteShape) : (zLead σ).left = (zLead σ).right := rfl

@[simp] theorem zLead_index_zero_zero (σ : BipartiteShape) :
    (zLead σ).index 0 0 = 2 := rfl

@[simp] theorem zLead_index_zero_succ (σ : BipartiteShape) (w : Fin σ.circles) :
    (zLead σ).index 0 w.succ =
      (if w = σ.left then 1 else 0) + (if w = σ.right then 1 else 0) := rfl

@[simp] theorem zLead_index_succ_zero (σ : BipartiteShape) (u : Fin σ.squares) :
    (zLead σ).index u.succ 0 = 0 := rfl

@[simp] theorem zLead_index_succ_succ (σ : BipartiteShape)
    (u : Fin σ.squares) (w : Fin σ.circles) :
    (zLead σ).index u.succ w.succ = σ.index u w := rfl

theorem zLead_index_left (σ : BipartiteShape) (hLR : σ.left ≠ σ.right) :
    (zLead σ).index 0 σ.left.succ = 1 := by simp [hLR]

theorem zLead_index_right (σ : BipartiteShape) (hLR : σ.left ≠ σ.right) :
    (zLead σ).index 0 σ.right.succ = 1 := by simp [Ne.symm hLR]

/-- The new row has degree four, even when the source boundary is diagonal. -/
theorem zLead_row_sum_zero (σ : BipartiteShape) :
    ∑ w, (zLead σ).index 0 w = 4 := by
  rw [Fin.sum_univ_succ]
  simp [Finset.sum_add_distrib]

theorem zLead_row_sum_succ (σ : BipartiteShape) (u : Fin σ.squares) :
    ∑ w, (zLead σ).index u.succ w = ∑ w, σ.index u w := by
  rw [Fin.sum_univ_succ]
  simp only [ 
    Fin.cases_zero, Fin.cases_succ, zero_add]

theorem zLead_degreeFourRows (σ : BipartiteShape)
    (hσ : ∀ u, ∑ w, σ.index u w = 4) :
    ∀ u, ∑ w, (zLead σ).index u w = 4 := by
  intro u
  refine Fin.cases (zLead_row_sum_zero σ) (fun u => ?_) u
  rw [zLead_row_sum_succ, hσ u]

theorem zLead_totalIndex (σ : BipartiteShape) :
    totalIndex (zLead σ) = totalIndex σ + 4 := by
  unfold totalIndex
  rw [Fin.sum_univ_succ, zLead_row_sum_zero]
  simp only [Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_succ, zero_add]
  omega

/-- The new square, new circle and four indices give exactly a half-order gain. -/
theorem zLead_twiceExponent (σ : BipartiteShape) :
    twiceExponent (zLead σ) = twiceExponent σ - 1 := by
  simp only [twiceExponent  , zLead_totalIndex]
  push_cast
  ring

theorem zLead_evenRows (σ : BipartiteShape) (hσ : EvenRows σ) : EvenRows (zLead σ) := by
  intro u
  refine Fin.cases ?_ (fun u => ?_) u
  · have h := congrArg (fun n : ℕ => (n : ZMod 2)) (zLead_row_sum_zero σ)
    simpa only [Nat.cast_sum, Nat.cast_ofNat, show (4 : ZMod 2) = 0 by decide] using h
  · rw [Fin.sum_univ_succ]
    simpa only [Fin.cases_zero, Fin.cases_succ, Nat.cast_zero, zero_add] using hσ u

/-- Closing both odd source boundary columns makes every column even. -/
theorem zLead_columnParity (σ : BipartiteShape) (hσ : BoundaryColumns σ σ.left σ.right) :
    ∀ w, ∑ u, ((zLead σ).index u w : ZMod 2) = 0 := by
  intro w
  refine Fin.cases ?_ (fun w => ?_) w
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Nat.cast_zero,
      Finset.sum_const_zero, add_zero]
    decide
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Nat.cast_add, hσ w]
    split_ifs <;> decide

theorem zLead_boundaryColumns (σ : BipartiteShape)
    (hσ : BoundaryColumns σ σ.left σ.right) :
    BoundaryColumns (zLead σ) (zLead σ).left (zLead σ).right := by
  intro w
  rw [zLead_columnParity σ hσ w]
  change (0 : ZMod 2) = (if w = 0 then 1 else 0) + (if w = 0 then 1 else 0)
  split_ifs <;> decide

theorem zLead_admissible (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) :
    GeometricWord.Admissible (zLead σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    refine Fin.cases ?_ (fun u => ?_) u
    · exact ⟨0, by norm_num⟩
    · obtain ⟨w, hw⟩ := hσ.square_active u
      exact ⟨w.succ, hw⟩
  · intro w
    refine Fin.cases ?_ (fun w => ?_) w
    · exact ⟨0, by norm_num⟩
    · obtain ⟨u, hu⟩ := hσ.circle_active w
      exact ⟨u.succ, hu⟩
  · exact Reach.base

/-- A concrete row formula for the leading branch of the pilot's closure calculus. -/
theorem d0Row_lead_zero (σ : BipartiteShape) :
    d0Row σ (none, none) 0 (fun _ => true) (0 : Fin (σ.circles + 1)) = 2 := by
  simp [d0Row, d0Decorated, h2Row, h2Index, linIndex, addCircle, addSquare,
    withBoundary, Function.update_apply, Fin.tail,
    (Fin.succ_ne_zero σ.left).symm, (Fin.succ_ne_zero σ.right).symm]

theorem d0Row_lead_succ (σ : BipartiteShape) (w : Fin σ.circles) :
    d0Row σ (none, none) 0 (fun _ => true) w.succ =
      (if w = σ.left then 1 else 0) + (if w = σ.right then 1 else 0) := by
  by_cases hL : w = σ.left <;> by_cases hR : w = σ.right <;>
    simp_all [d0Row, d0Decorated, h2Row, h2Index, linIndex, addCircle, addSquare,
      withBoundary, Function.update_apply, Fin.tail]

theorem shape_eq_of_fields {σ τ : BipartiteShape}
    (hs : σ.squares = τ.squares) (hc : σ.circles = τ.circles)
    (hi : HEq σ.index τ.index) (hl : HEq σ.left τ.left) (hr : HEq σ.right τ.right) : σ = τ := by
  obtain ⟨s, c, i, l, r⟩ := σ
  obtain ⟨s', c', i', l', r'⟩ := τ
  dsimp only at hs hc hi hl hr
  subst hs hc
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  rfl

theorem d0Raw_lead (σ : BipartiteShape) :
    d0Raw σ (none, none) 0 (fun _ => true) = zLead σ := by
  refine shape_eq_of_fields rfl rfl (heq_of_eq ?_) (heq_of_eq rfl) (heq_of_eq rfl)
  funext u w
  refine Fin.cases ?_ (fun u => ?_) u
  · change d0Row σ (none, none) 0 (fun _ => true) w =
      Fin.cases 2 (fun c => (if c = σ.left then 1 else 0) +
        (if c = σ.right then 1 else 0)) w
    refine Fin.cases (d0Row_lead_zero σ) (fun w => d0Row_lead_succ σ w) w
  · rfl

private theorem linCoeff_two_zero_boundary (σ : BipartiteShape)
    (r : Fin (σ.circles + 1) → ℕ) (hLR : σ.left ≠ σ.right)
    (hL : r σ.left.succ = 0) (hR : r σ.right.succ = 0)
    (b : Fin 2 → Bool) :
    linCoeff d 2 r ![σ.left.succ, σ.right.succ] b =
      if b = (fun _ => true) then 1 else 0 := by
  have heq : b = (fun _ => true) ↔ b 0 = true ∧ b 1 = true := by
    constructor
    · intro h; simp [h]
    · rintro ⟨h0, h1⟩
      funext t
      fin_cases t <;> assumption
  have hRL : σ.right.succ ≠ σ.left.succ := fun h => hLR (Fin.succ_inj.mp h).symm
  cases h0 : b 0 <;> cases h1 : b 1 <;>
    simp [linCoeff, Fin.tail, h0, h1, hL, hR, Function.update_of_ne hRL, heq]

/-- The fresh-sample, fresh-output pattern has only the all-raising branch. -/
theorem d0_lead (σ : BipartiteShape) (hLR : σ.left ≠ σ.right)
    (v : Fin m → Fin d → ℝ) : d0Matrix σ (none, none) v = (zLead σ).matrix v := by
  have hc (b : Fin 2 → Bool) := linCoeff_two_zero_boundary (d := d) σ
    (h2Row ((d0Decorated σ (none, none)).shape.index (0 : Fin (σ.squares + 1)))
      (0 : Fin (σ.circles + 1)) 0) hLR
    (by simp [h2Row, h2Index, d0Decorated, addCircle, addSquare,
      withBoundary ])
    (by simp [h2Row, h2Index, d0Decorated, addCircle, addSquare,
      withBoundary ]) b
  have hc' (b : Fin 2 → Bool) :
      linCoeff d 2
        (h2Row ((d0Decorated σ (none, none)).shape.index (d0Decorated σ (none, none)).sq)
          (d0Decorated σ (none, none)).out 0)
        (d0Decorated σ (none, none)).dec b = if b = (fun _ => true) then 1 else 0 := hc b
  rw [d0Matrix, h2dmatrix_eq_terms]
  rw [Finset.sum_eq_single (0 : Fin 3)]
  · rw [Finset.sum_eq_single (fun _ : Fin 2 => true)]
    · rw [hc', ite_eq_left rfl, mul_one]
      change (1 : ℝ) • (d0Raw σ (none, none) 0 (fun _ => true)).matrix v = _
      rw [one_smul, d0Raw_lead]
    · intro b _ hb
      rw [hc', ite_eq_right hb, mul_zero, zero_smul]
    · simp
  · intro β _ hβ
    have hz : h2Coeff d 0 β = 0 := h2Coeff_eq_zero_of_lt (by
      have hp : 0 < β.val := by
        by_contra hn
        have he : β = 0 := Fin.ext (by omega)
        exact hβ he
      exact hp)
    apply Finset.sum_eq_zero
    intro b _
    change (h2Coeff d 0 β * _ : ℝ) • _ = 0
    rw [hz, zero_mul, zero_smul]
  · simp

/-- A fresh lift sample cannot lose its square, because the two distinct boundary
decorations leave odd positive indices. No no-zeroable-row hypothesis is needed. -/
theorem d0Fresh_removedSquares_eq_zero (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hLR : σ.left ≠ σ.right) (x : Option (Fin σ.circles))
    (β : Fin 3) (b : Fin 2 → Bool) (hc : d0Coeff σ d m (none, x) β b ≠ 0) :
    d0RemovedSquares σ (none, x) β b = 0 := by
  have hle := d0RemovedSquares_le_one σ hσ (none, x) β b
  by_contra hn
  obtain ⟨u, y, heq, _⟩ :=
    d0_row_of_removedSquares_eq_one σ hσ hLR (none, x) β b hc (by omega)
  have h := congrArg Prod.fst heq
  cases h

/-- Fresh-output terms have exponent `2e−1`, while every old-output term is at
`2e−2`, including its coefficient and pruning multiplicity. -/
theorem d0Fresh_effTwice (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hLR : σ.left ≠ σ.right) (x : Option (Fin σ.circles))
    (β : Fin 3) (b : Fin 2 → Bool) (hc : d0Coeff σ d m (none, x) β b ≠ 0) :
    d0EffTwice σ (none, x) β b = twiceExponent σ - (if x = none then 1 else 2) := by
  rw [d0EffTwice_eq σ (none, x) β b hc,
    d0RemovedCircles_eq_zero σ hσ (none, x) β b rfl,
    d0Fresh_removedSquares_eq_zero σ hσ hLR x β b hc]
  cases x <;> simp [d0FreshWeight] <;> omega

/-- The old-output remainder of the fresh-sample closure has a full dimension gain. -/
theorem d0Fresh_old_mass_le (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hLR : σ.left ≠ σ.right) {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ)^2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (x : Fin σ.circles)
    (β : Fin 3) (b : Fin 2 → Bool) :
    |d0Coeff σ d m (none, some x) β b| * shapeWeight d γ (d0Shape σ (none, some x) β b) ≤
      ((2 * I + 4 : ℕ) : ℝ)^4 * (((I + 3).factorial : ℕ) : ℝ)^2 *
        shapeWeight d γ σ * (d : ℝ)^(-(1 : ℝ)) := by
  have he (hc : d0Coeff σ d m (none, some x) β b ≠ 0) :
      d0EffTwice σ (none, some x) β b ≤ twiceExponent σ + (-2 : ℤ) := by
    rw [d0Fresh_effTwice σ hσ hLR (some x) β b hc]
    simp
  simpa using d0Mass_le σ hI hd hm hγ0 hγ1 (none, some x) β b (-2) he

/-- The literal source constraint with the lift sample excluded from source square labels. -/
noncomputable def freshConstraintCoordinates (σ : BipartiteShape)
    (v : Fin m → Fin d → ℝ) (r : Fin m) : ℝ :=
  ∑ s : Fin σ.squares ↪ Fin m, ∑ c : Fin σ.circles ↪ Fin d,
    if r ∉ Set.range s then
      v r (c σ.left) * v r (c σ.right) * σ.labelingWeight v s c else 0

private theorem fresh_closure_diagonal (σ : BipartiteShape) (v : Fin m → Fin d → ℝ)
    (i : Fin d) :
    ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ freshConstraintCoordinates σ v) i =
      ∑ S : Fin (σ.squares + 1) ↪ Fin m, ∑ c : Fin σ.circles ↪ Fin d,
        (sampleHermite d 2).eval (v (S 0) i) *
          (v (S 0) (c σ.left) * v (S 0) (c σ.right) *
            σ.labelingWeight v (Fin.Embedding.tail S) c) := by
  rw [sum_cons_eq (fun (a : Fin m) (s : Fin σ.squares ↪ Fin m) =>
    ∑ c : Fin σ.circles ↪ Fin d, (sampleHermite d 2).eval (v a i) *
      (v a (c σ.left) * v a (c σ.right) * σ.labelingWeight v s c))]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    CompressedLiftGram.centeredSquareCoordinates,
    CompressedLiftGram.RetainedLift.centeredSquareCoordinate_eq_hermite_two,
    freshConstraintCoordinates, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
  by_cases hr : r ∉ Set.range s <;> simp [hr]

/-- The fresh-sample half of the exact diagonal closure, with every output collision retained. -/
theorem fresh_diagonal_closure_eq_patterns (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) :
    Matrix.diagonal ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
      freshConstraintCoordinates σ v) =
      ∑ x : Option (Fin σ.circles), d0Matrix σ (none, x) v := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, fresh_closure_diagonal, Fintype.sum_option,
      d0Matrix_nn, d0Matrix_ns]
    have h (S : Fin (σ.squares + 1) ↪ Fin m) := sum_coord_split i
      (fun i' (c : Fin σ.circles ↪ Fin d) =>
        (sampleHermite d 2).eval (v (S 0) i') *
          (v (S 0) (c σ.left) * v (S 0) (c σ.right) *
            σ.labelingWeight v (Fin.Embedding.tail S) c))
    simp_rw [h]
    rw [Finset.sum_add_distrib]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact (Finset.sum_eq_zero (fun x _ => d0Matrix_apply_of_ne σ (none, x) v hij)).symm

/-- The same identity indexed by the explicit fresh-sample filter of all patterns. -/
theorem fresh_diagonal_closure_eq_filtered_patterns (σ : BipartiteShape)
    (v : Fin m → Fin d → ℝ) :
    Matrix.diagonal ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
      freshConstraintCoordinates σ v) =
      ∑ π ∈ Finset.univ.filter (fun π : D0Pattern σ => π.1 = none), d0Matrix σ π v := by
  rw [fresh_diagonal_closure_eq_patterns, Finset.sum_filter, Fintype.sum_prod_type,
    Fintype.sum_option]
  simp

/-- The fresh closure splits into its concrete leading shape and old-output patterns. -/
theorem fresh_diagonal_closure_eq_lead_add_rest (σ : BipartiteShape)
    (hLR : σ.left ≠ σ.right) (v : Fin m → Fin d → ℝ) :
    Matrix.diagonal ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
      freshConstraintCoordinates σ v) =
      (zLead σ).matrix v + ∑ x : Fin σ.circles, d0Matrix σ (none, some x) v := by
  rw [fresh_diagonal_closure_eq_patterns, Fintype.sum_option, d0_lead σ hLR]

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `insertion_leading_polynomial` -/

section

/-! The compatibility bridge from the generic fresh diagonal closure to the existing
source-polynomial interface. The core geometry does not depend on the vertical kernel. -/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

variable {d m : ℕ}

/-- This is the existing polynomial fresh constraint on framed sources. -/
theorem freshConstraintCoordinates_framed (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (r : Fin m) : freshConstraintCoordinates τ.toShape v r =
      MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (RemainingScaffold.VerticalLong.SingleHitDefect.freshConstraintPolynomial τ r) := by
  simp only [freshConstraintCoordinates,
    RemainingScaffold.VerticalLong.SingleHitDefect.freshConstraintPolynomial, map_sum,
    apply_ite, map_zero, map_mul, MvPolynomial.eval_X,
    MPInsertion.GaussianIBP.sourceLabelPolynomial_eval]
  all_goals rfl

/-- The fresh-sample closure on the actual framed-source polynomial. -/
theorem fresh_diagonal_closure_framed (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    Matrix.diagonal ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
      (fun r => MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (RemainingScaffold.VerticalLong.SingleHitDefect.freshConstraintPolynomial τ r))) =
      ∑ x : Option (Fin τ.toShape.circles), d0Matrix τ.toShape (none, x) v := by
  have hcoordinates : freshConstraintCoordinates τ.toShape v = _ :=
    funext (freshConstraintCoordinates_framed τ v)
  rw [← hcoordinates]
  exact fresh_diagonal_closure_eq_patterns τ.toShape v

end EllipsoidFitting.Graph.BetaInsertion

end
