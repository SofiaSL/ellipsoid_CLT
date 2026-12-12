import proof.beta.insertion_lift
import proof.lift.pattern_wrap
import proof.shape.extension_transfer

/-!
# Insertion lift transfer

This module collects the following parts, each in its own section:

- `insertion_lift_order`: Power counting for the trace-free diagonal lift
- `insertion_lift_metadata`: Uniform size, index and active-degree bounds for the diagonal lift
- `insertion_lift_transfer`: The local surgery underlying diagonal-lift traversal transfer
-/

/-! ## `insertion_lift_order` -/

section

/-! # Power counting for the trace-free diagonal lift -/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion

variable {d m : ℕ}

noncomputable def atRemovedSquares (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : ℕ :=
  (atRaw σ π β b).squares - (atRaw σ π β b).keptSquares.card

noncomputable def atRemovedCircles (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : ℕ :=
  (atRaw σ π β b).circles - (atRaw σ π β b).keptCircles.card

def atLowerings (β : Fin 3) (b : Fin 2 → Bool) : ℕ :=
  β.val + (Finset.univ.filter fun t => b t = false).card

def atFreshWeight (σ : BipartiteShape) (π : ATPattern σ) : ℕ :=
  freshWeight π.1 + (if π.2 = none then 1 else 0)

/-- Twice the dimension exponent after coefficient costs and pruning. -/
noncomputable def atEffTwice (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : ℤ :=
  GeometricWord.twiceExponent (atShape σ π β b) - 2 * (atLowerings β b : ℤ) -
    2 * (atTraceLoss σ π : ℤ) + 2 * (atRemovedCircles σ π β b : ℤ) +
    4 * (atRemovedSquares σ π β b : ℤ)

private theorem twiceExponent_outputDecorated (σ : BipartiteShape) (π : Pattern σ) :
    GeometricWord.twiceExponent (decorated σ π).shape =
      GeometricWord.twiceExponent σ + (freshWeight π : ℤ) := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩
  · show GeometricWord.twiceExponent σ.addSquare.addCircle.addCircle = _
    have hf : freshWeight (σ := σ) (none, none, none) = 4 := rfl
    rw [twiceExponent_addCircle, twiceExponent_addCircle, twiceExponent_addSquare]
    omega
  · show GeometricWord.twiceExponent σ.addSquare.addCircle = _
    have hf : freshWeight (σ := σ) (none, none, some y) = 3 := rfl
    rw [twiceExponent_addCircle, twiceExponent_addSquare]
    omega
  · show GeometricWord.twiceExponent σ.addSquare.addCircle = _
    have hf : freshWeight (σ := σ) (none, some x, none) = 3 := rfl
    rw [twiceExponent_addCircle, twiceExponent_addSquare]
    omega
  · show GeometricWord.twiceExponent σ.addSquare = _
    have hf : freshWeight (σ := σ) (none, some x, some y) = 2 := rfl
    rw [twiceExponent_addSquare]
    omega
  · show GeometricWord.twiceExponent σ.addCircle.addCircle = _
    have hf : freshWeight (σ := σ) (some t, none, none) = 2 := rfl
    rw [twiceExponent_addCircle, twiceExponent_addCircle]
    omega
  · show GeometricWord.twiceExponent σ.addCircle = _
    have hf : freshWeight (σ := σ) (some t, none, some y) = 1 := rfl
    rw [twiceExponent_addCircle]
    omega
  · show GeometricWord.twiceExponent σ.addCircle = _
    have hf : freshWeight (σ := σ) (some t, some x, none) = 1 := rfl
    rw [twiceExponent_addCircle]
    omega
  · show GeometricWord.twiceExponent σ = _
    have hf : freshWeight (σ := σ) (some t, some x, some y) = 0 := rfl
    omega

theorem twiceExponent_atDecorated (σ : BipartiteShape) (π : ATPattern σ) :
    GeometricWord.twiceExponent (atDecorated σ π).shape =
      GeometricWord.twiceExponent σ + (atFreshWeight σ π : ℤ) := by
  rcases π with ⟨π, _ | c⟩
  · change GeometricWord.twiceExponent (decorated σ π).shape.addCircle = _
    rw [twiceExponent_addCircle, twiceExponent_outputDecorated]
    simp [atFreshWeight, add_assoc]
  · change GeometricWord.twiceExponent (decorated σ π).shape = _
    rw [twiceExponent_outputDecorated]
    simp [atFreshWeight]

theorem sum_atRow (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (hc : atCoeff σ d m π β b ≠ 0) :
    ((∑ w, atRow σ π β b w : ℕ) : ℤ) =
      ((∑ w, (atDecorated σ π).shape.index (atDecorated σ π).sq w : ℕ) : ℤ) + 4 -
        2 * (atLowerings β b : ℤ) := by
  obtain ⟨-, hβ, hv⟩ := at_valid_of_coeff_ne_zero σ π β b hc
  have h1 := sum_linIndex _ _ b hv
  have h2 := sum_h2Row ((atDecorated σ π).shape.index (atDecorated σ π).sq)
    (atDecorated σ π).target β hβ
  have h3 : (Finset.univ.filter fun t => b t = true).card +
      (Finset.univ.filter fun t => b t = false).card = 2 := by
    simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun t => b t = true)
  unfold atLowerings atRow
  omega

/-- Exact exponent formula. The branch choices cancel against their coefficient
costs; only fresh vertices, the trace factor and the removed vertices remain. -/
theorem atEffTwice_eq (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (hc : atCoeff σ d m π β b ≠ 0) :
    atEffTwice σ π β b = GeometricWord.twiceExponent σ + atFreshWeight σ π - 4 -
      2 * atTraceLoss σ π + atRemovedCircles σ π β b + 2 * atRemovedSquares σ π β b := by
  have h1 : GeometricWord.twiceExponent (atShape σ π β b) =
      GeometricWord.twiceExponent (atRaw σ π β b) - 2 * (atRemovedSquares σ π β b : ℤ) -
        (atRemovedCircles σ π β b : ℤ) := twiceExponent_prune (atRaw σ π β b)
  have h2 : GeometricWord.twiceExponent (atRaw σ π β b) =
      GeometricWord.twiceExponent (atDecorated σ π).shape +
        ((∑ w, (atDecorated σ π).shape.index (atDecorated σ π).sq w : ℕ) : ℤ) -
        ((∑ w, atRow σ π β b w : ℕ) : ℤ) :=
    twiceExponent_setRow (atDecorated σ π).shape (atDecorated σ π).sq (atRow σ π β b)
  have h3 := sum_atRow σ π β b hc
  have h4 := twiceExponent_atDecorated σ π
  unfold atEffTwice
  omega

/-- Every undecorated square retains an old active edge. -/
theorem atDecorated_square_active (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : ATPattern σ) (u : Fin (atDecorated σ π).shape.squares)
    (hu : u ≠ (atDecorated σ π).sq) :
    ∃ w, (atDecorated σ π).shape.index u w ≠ 0 := by
  rcases π with ⟨π, _ | c⟩
  · obtain ⟨w, hw⟩ := decorated_square_active σ hσ π u hu
    exact ⟨w.succ, hw⟩
  · exact decorated_square_active σ hσ π u hu

/-- Away from the output boundary and the `h₂` target, a circle has an old edge;
if the sample is fresh, this edge is at an undecorated square. -/
theorem atDecorated_circle_active (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : ATPattern σ) (w : Fin (atDecorated σ π).shape.circles)
    (hL : w ≠ (atDecorated σ π).shape.left)
    (hR : w ≠ (atDecorated σ π).shape.right)
    (hnew : π.2 = none → w ≠ (atDecorated σ π).target) :
    ∃ u, (atDecorated σ π).shape.index u w ≠ 0 ∧
      (π.1.1 = none → u ≠ (atDecorated σ π).sq) := by
  rcases π with ⟨π, _ | c⟩
  · obtain ⟨w, rfl⟩ := (Fin.exists_succ_eq (n := (decorated σ π).shape.circles)).mpr (hnew rfl)
    have hL' : w ≠ (decorated σ π).dec 0 := by
      intro h
      apply hL
      change w.succ = (decorated σ π).shape.left.succ
      rw [(decorated_boundary_eq_dec σ π).1, h]
    have hR' : w ≠ (decorated σ π).dec 1 := by
      intro h
      apply hR
      change w.succ = (decorated σ π).shape.right.succ
      rw [(decorated_boundary_eq_dec σ π).2, h]
    exact exists_index_ne_zero_of_ne_dec σ hσ π w hL' hR'
  · apply exists_index_ne_zero_of_ne_dec σ hσ π w
    · change w ≠ (decorated σ π).shape.left at hL
      rw [(decorated_boundary_eq_dec σ π).1] at hL
      exact hL
    · change w ≠ (decorated σ π).shape.right at hR
      rw [(decorated_boundary_eq_dec σ π).2] at hR
      exact hR

theorem atRemovedSquares_le_one (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    atRemovedSquares σ π β b ≤ 1 := by
  have hsub : (Finset.univ : Finset (Fin (atRaw σ π β b).squares)).erase (atDecorated σ π).sq ⊆
      (atRaw σ π β b).keptSquares := by
    intro u hu
    have hu' : u ≠ (atDecorated σ π).sq := Finset.ne_of_mem_erase hu
    obtain ⟨w, hw⟩ := atDecorated_square_active σ hσ π u hu'
    simp only [keptSquares, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, fun h => hw ((atRaw_index_of_ne σ π β b u w hu').symm.trans h)⟩
  have hcard := Finset.card_le_card hsub
  have herase := Finset.card_erase_of_mem
    (s := (Finset.univ : Finset (Fin (atRaw σ π β b).squares))) (a := (atDecorated σ π).sq)
    (Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at herase
  unfold atRemovedSquares
  omega

theorem mem_keptCircles_atRaw_of_ne_target (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (w : Fin (atRaw σ π β b).circles)
    (hc : w ≠ (atDecorated σ π).target) : w ∈ (atRaw σ π β b).keptCircles := by
  simp only [keptCircles, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hL : w = (atDecorated σ π).shape.left
  · exact Or.inr (Or.inl hL)
  by_cases hR : w = (atDecorated σ π).shape.right
  · exact Or.inr (Or.inr hR)
  obtain ⟨u, hu, -⟩ := atDecorated_circle_active σ hσ π w hL hR (fun _ => hc)
  refine Or.inl ⟨u, fun h => hu ?_⟩
  by_cases hus : u = (atDecorated σ π).sq
  · subst hus
    exact (atRow_of_ne σ π β b w hc hL hR).symm.trans
      ((atRaw_index_self σ π β b w).symm.trans h)
  · exact (atRaw_index_of_ne σ π β b u w hus).symm.trans h

/-- Only the `h₂` target can disappear: the other changed circles are boundaries. -/
theorem atRemovedCircles_le_one (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    atRemovedCircles σ π β b ≤ 1 := by
  have hsub : (Finset.univ : Finset (Fin (atRaw σ π β b).circles)).erase
      (atDecorated σ π).target ⊆ (atRaw σ π β b).keptCircles := by
    intro w hw
    exact mem_keptCircles_atRaw_of_ne_target σ hσ π β b w (Finset.ne_of_mem_erase hw)
  have hcard := Finset.card_le_card hsub
  have herase := Finset.card_erase_of_mem
    (s := (Finset.univ : Finset (Fin (atRaw σ π β b).circles)))
    (a := (atDecorated σ π).target) (Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at herase
  unfold atRemovedCircles
  omega

/-- A removed square must be the decorated square, whose complete row vanishes. -/
theorem atRow_eq_zero_of_removedSquares_eq_one (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (hrs : atRemovedSquares σ π β b = 1) : ∀ w, atRow σ π β b w = 0 := by
  have h := (squares_sub_card_keptSquares_eq_one_iff (atRaw σ π β b) (atDecorated σ π).sq
    (fun u hu => by
      obtain ⟨w, hw⟩ := atDecorated_square_active σ hσ π u hu
      exact ⟨w, fun h => hw ((atRaw_index_of_ne σ π β b u w hu).symm.trans h)⟩)).mp hrs
  exact fun w => (atRaw_index_self σ π β b w).symm.trans (h w)

private theorem outputDecorated_index_sq_of_fresh (σ : BipartiteShape) (π : Pattern σ)
    (h : π.1 = none) (w : Fin (decorated σ π).shape.circles) :
    (decorated σ π).shape.index (decorated σ π).sq w = 0 := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩
  · rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨w, rfl⟩
    · rfl
    · rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨w, rfl⟩ <;> rfl
  · rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨w, rfl⟩ <;> rfl
  · rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨w, rfl⟩ <;> rfl
  · rfl
  all_goals simp at h

theorem atDecorated_index_sq_of_fresh (σ : BipartiteShape) (π : ATPattern σ)
    (h : π.1.1 = none) (w : Fin (atDecorated σ π).shape.circles) :
    (atDecorated σ π).shape.index (atDecorated σ π).sq w = 0 := by
  rcases π with ⟨π, _ | c⟩
  · rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨w, rfl⟩
    · rfl
    · exact outputDecorated_index_sq_of_fresh σ π h w
  · exact outputDecorated_index_sq_of_fresh σ π h w

theorem atDecorated_index_left_of_fresh (σ : BipartiteShape) (π : ATPattern σ)
    (h : π.1.2.1 = none) (u : Fin (atDecorated σ π).shape.squares) :
    (atDecorated σ π).shape.index u (atDecorated σ π).shape.left = 0 := by
  rcases π with ⟨⟨_ | t, _ | x, _ | y⟩, _ | c⟩ <;> first | rfl | simp at h

theorem atDecorated_index_right_of_fresh (σ : BipartiteShape) (π : ATPattern σ)
    (h : π.1.2.2 = none) (u : Fin (atDecorated σ π).shape.squares) :
    (atDecorated σ π).shape.index u (atDecorated σ π).shape.right = 0 := by
  rcases π with ⟨⟨_ | t, _ | x, _ | y⟩, _ | c⟩ <;> first | rfl | simp at h

/-- At the `h₂` target of initial index zero, the final index stays positive:
the two distinct output factors can lower it at most once. -/
theorem atRow_target_pos_of_index_zero (σ : BipartiteShape) (π : ATPattern σ)
    (β : Fin 3) (b : Fin 2 → Bool) (hc : atCoeff σ d m π β b ≠ 0)
    (hz : (atDecorated σ π).shape.index (atDecorated σ π).sq
      (atDecorated σ π).target = 0) : 0 < atRow σ π β b (atDecorated σ π).target := by
  obtain ⟨hLR, hβ, hv⟩ := at_valid_of_coeff_ne_zero σ π β b hc
  have hβ0 : β = 0 := Fin.ext (by simpa [hz] using hβ)
  subst β
  obtain ⟨low, hlow, he⟩ := exists_linIndex_add_two_mul_eq_of_valid 2 _ _ b hv
    (atDecorated σ π).target
  have hcount : (∑ i : Fin 2, if atDec σ π i = (atDecorated σ π).target then 1 else 0) ≤ (1 : ℕ) := by
    have hD : Function.Injective (atDec σ π) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hLR hij).elim
      · exact (hLR hij.symm).elim
      · rfl
    have hc' : (Finset.univ.filter fun i => atDec σ π i = (atDecorated σ π).target).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      exact hD ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    simpa only [Finset.card_filter] using hc'
  have hh : h2Row ((atDecorated σ π).shape.index (atDecorated σ π).sq)
      (atDecorated σ π).target 0 (atDecorated σ π).target = 2 := by
    simp [h2Row, h2Index, hz]
  change atRow σ π 0 b (atDecorated σ π).target + 2 * low = _ at he
  rw [hh] at he
  omega

/-- A boundary with original index zero has odd final index and cannot vanish. -/
theorem atRow_boundary_ne_zero_of_index_zero (σ : BipartiteShape) (π : ATPattern σ)
    (β : Fin 3) (b : Fin 2 → Bool) (hc : atCoeff σ d m π β b ≠ 0)
    (w : Fin (atDecorated σ π).shape.circles)
    (hw : w = (atDecorated σ π).shape.left ∨ w = (atDecorated σ π).shape.right)
    (hz : (atDecorated σ π).shape.index (atDecorated σ π).sq w = 0) :
    atRow σ π β b w ≠ 0 := by
  obtain ⟨hLR, hβ, hv⟩ := at_valid_of_coeff_ne_zero σ π β b hc
  obtain ⟨low, -, he⟩ := exists_linIndex_add_two_mul_eq_of_valid 2 _ _ b hv w
  have hcount : (∑ i : Fin 2, if atDec σ π i = w then 1 else 0) = (1 : ℕ) := by
    rcases hw with rfl | rfl <;> simp [atDec, Fin.sum_univ_two, hLR, hLR.symm]
  rw [hcount] at he
  change atRow σ π β b w + 2 * low = _ at he
  have hh : h2Row ((atDecorated σ π).shape.index (atDecorated σ π).sq)
      (atDecorated σ π).target β w = 0 ∨
      h2Row ((atDecorated σ π).shape.index (atDecorated σ π).sq)
        (atDecorated σ π).target β w = 2 := by
    by_cases hwt : w = (atDecorated σ π).target
    · have ht : (atDecorated σ π).shape.index (atDecorated σ π).sq
          (atDecorated σ π).target = 0 := by simpa [hwt] using hz
      have hβ0 : β = 0 := Fin.ext (by simpa [ht] using hβ)
      right
      simp [h2Row, h2Index, hwt, hβ0, ht]
    · left
      rw [h2Row, Function.update_of_ne hwt, hz]
  omega

theorem atRemovedSquares_eq_zero_of_fresh (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (hc : atCoeff σ d m π β b ≠ 0)
    (hf : π.1.1 = none ∨ π.1.2.1 = none ∨ π.1.2.2 = none) :
    atRemovedSquares σ π β b = 0 := by
  have hrow : ∃ w, atRow σ π β b w ≠ 0 := by
    rcases hf with hs | hL | hR
    · exact ⟨(atDecorated σ π).target, Nat.ne_of_gt
        (atRow_target_pos_of_index_zero σ π β b hc
          (atDecorated_index_sq_of_fresh σ π hs _))⟩
    · exact ⟨(atDecorated σ π).shape.left, atRow_boundary_ne_zero_of_index_zero σ π β b hc _
        (Or.inl rfl) (atDecorated_index_left_of_fresh σ π hL _)⟩
    · exact ⟨(atDecorated σ π).shape.right, atRow_boundary_ne_zero_of_index_zero σ π β b hc _
        (Or.inr rfl) (atDecorated_index_right_of_fresh σ π hR _)⟩
  have hall : (atRaw σ π β b).keptSquares = Finset.univ := by
    refine Finset.eq_univ_of_forall (fun u => ?_)
    simp only [keptSquares, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hu : u = (atDecorated σ π).sq
    · subst hu
      obtain ⟨w, hw⟩ := hrow
      exact ⟨w, fun h => hw ((atRaw_index_self σ π β b w).symm.trans h)⟩
    · obtain ⟨w, hw⟩ := atDecorated_square_active σ hσ π u hu
      exact ⟨w, fun h => hw ((atRaw_index_of_ne σ π β b u w hu).symm.trans h)⟩
  unfold atRemovedSquares
  rw [hall, Finset.card_univ, Fintype.card_fin, Nat.sub_self]

theorem atRemovedCircles_eq_zero_of_fresh (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (hc : atCoeff σ d m π β b ≠ 0) (hf : π.1.1 = none) :
    atRemovedCircles σ π β b = 0 := by
  have ht : atRow σ π β b (atDecorated σ π).target ≠ 0 := Nat.ne_of_gt
    (atRow_target_pos_of_index_zero σ π β b hc (atDecorated_index_sq_of_fresh σ π hf _))
  have hall : (atRaw σ π β b).keptCircles = Finset.univ := by
    refine Finset.eq_univ_of_forall (fun w => ?_)
    by_cases hwt : w = (atDecorated σ π).target
    · rw [hwt]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      exact Or.inl ⟨(atDecorated σ π).sq,
        fun h => ht ((atRaw_index_self σ π β b _).symm.trans h)⟩
    · exact mem_keptCircles_atRaw_of_ne_target σ hσ π β b w hwt
  unfold atRemovedCircles
  rw [hall, Finset.card_univ, Fintype.card_fin, Nat.sub_self]

private theorem betaPattern_eq_of_fresh (σ : BipartiteShape) (π : ATPattern σ)
    (hs : π.1.1 = none) (hi : π.1.2.1 = none) (hj : π.1.2.2 = none)
    (hc : π.2 = some (atSourceCircle σ π.1)) : π = betaPattern σ := by
  rcases π with ⟨⟨s, i, j⟩, c⟩
  simp only at hs hi hj hc
  subst s
  subst i
  subst j
  subst c
  rfl

/-- **The beta order rule.** For an admissible input, every valid term is at least
one half-power smaller than its input, except the unique fresh beta pattern. This includes trace terms
and the old-sample case where the entire decorated square is removed. -/
theorem atEffTwice_le (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (hc : atCoeff σ d m π β b ≠ 0) :
    atEffTwice σ π β b ≤ GeometricWord.twiceExponent σ -
      (if π = betaPattern σ then 0 else 1) := by
  rw [atEffTwice_eq σ π β b hc]
  have hrs := atRemovedSquares_le_one σ hσ π β b
  have hrc := atRemovedCircles_le_one σ hσ π β b
  have hcf : (if π.2 = none then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
  have hif : (if π.1.2.1 = none then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
  have hjf : (if π.1.2.2 = none then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
  by_cases htarget : π.2 = some (atSourceCircle σ π.1)
  · have hn : π.2 ≠ none := by rw [htarget]; simp
    by_cases hs : π.1.1 = none
    · have hs0 := atRemovedSquares_eq_zero_of_fresh σ hσ π β b hc (Or.inl hs)
      have hc0 := atRemovedCircles_eq_zero_of_fresh σ hσ π β b hc hs
      by_cases hi : π.1.2.1 = none
      · by_cases hj : π.1.2.2 = none
        · have hp := betaPattern_eq_of_fresh σ π hs hi hj htarget
          simp only [atFreshWeight, freshWeight, atTraceLoss, ite_eq_left htarget, ite_eq_right hn,
            ite_eq_left hs, ite_eq_left hi, ite_eq_left hj, hs0, hc0, ite_eq_left hp]
          omega
        · simp only [atFreshWeight, freshWeight, atTraceLoss, ite_eq_left htarget, ite_eq_right hn,
            ite_eq_left hs, ite_eq_left hi, ite_eq_right hj, hs0, hc0]
          split_ifs <;> omega
      · simp only [atFreshWeight, freshWeight, atTraceLoss, ite_eq_left htarget, ite_eq_right hn,
          ite_eq_left hs, ite_eq_right hi, hs0, hc0]
        split_ifs <;> omega
    · by_cases hi : π.1.2.1 = none ∨ π.1.2.2 = none
      · have hs0 := atRemovedSquares_eq_zero_of_fresh σ hσ π β b hc (Or.inr hi)
        simp only [atFreshWeight, freshWeight, atTraceLoss, ite_eq_left htarget, ite_eq_right hn,
          ite_eq_right hs, hs0]
        split_ifs <;> omega
      · have hi' : π.1.2.1 ≠ none := fun h => hi (Or.inl h)
        have hj' : π.1.2.2 ≠ none := fun h => hi (Or.inr h)
        simp only [atFreshWeight, freshWeight, atTraceLoss, ite_eq_left htarget, ite_eq_right hn,
          ite_eq_right hs, ite_eq_right hi', ite_eq_right hj']
        split_ifs <;> omega
  · by_cases hs : π.1.1 = none
    · have hs0 := atRemovedSquares_eq_zero_of_fresh σ hσ π β b hc (Or.inl hs)
      have hc0 := atRemovedCircles_eq_zero_of_fresh σ hσ π β b hc hs
      simp only [atFreshWeight, freshWeight, atTraceLoss, ite_eq_right htarget, ite_eq_left hs, hs0, hc0]
      split_ifs <;> omega
    · by_cases hi : π.1.2.1 = none ∨ π.1.2.2 = none
      · have hs0 := atRemovedSquares_eq_zero_of_fresh σ hσ π β b hc (Or.inr hi)
        simp only [atFreshWeight, freshWeight, atTraceLoss, ite_eq_right htarget, ite_eq_right hs, hs0]
        split_ifs <;> omega
      · have hi' : π.1.2.1 ≠ none := fun h => hi (Or.inl h)
        have hj' : π.1.2.2 ≠ none := fun h => hi (Or.inr h)
        simp only [atFreshWeight, freshWeight, atTraceLoss, ite_eq_right htarget, ite_eq_right hs,
          ite_eq_right hi', ite_eq_right hj']
        split_ifs <;> omega

private theorem linValid_two_eq_true_of_zero {n : ℕ} (r : Fin n → ℕ)
    (D : Fin 2 → Fin n) (b : Fin 2 → Bool) (hv : LinValid 2 r D b)
    (hD : D 0 ≠ D 1) (h0 : r (D 0) = 0) (h1 : r (D 1) = 0) :
    b = fun _ => true := by
  have hb0 : b 0 = true := by
    cases h : b 0
    · have hp := hv.1 h
      omega
    · rfl
  have hb1 : b 1 = true := by
    cases h : b 1
    · have hp := hv.2.1 h
      change 0 < Function.update r (D 0)
        (if b 0 then r (D 0) + 1 else r (D 0) - 1) (D 1) at hp
      rw [Function.update_of_ne hD.symm, h1] at hp
      omega
    · rfl
  funext t
  fin_cases t
  · exact hb0
  · exact hb1

/-- Only the all-raising branch survives on the beta pattern. -/
theorem at_beta_choices (σ : BipartiteShape) (β : Fin 3) (b : Fin 2 → Bool)
    (hc : atCoeff σ d m (betaPattern σ) β b ≠ 0) :
    β = 0 ∧ b = fun _ => true := by
  obtain ⟨hLR, hβ, hv⟩ := at_valid_of_coeff_ne_zero σ (betaPattern σ) β b hc
  have hz := atDecorated_index_sq_of_fresh σ (betaPattern σ) rfl
  have hβ0 : β = 0 := Fin.ext (by simpa [hz] using hβ)
  subst β
  refine ⟨rfl, linValid_two_eq_true_of_zero _ _ b hv hLR ?_ ?_⟩
  · have hne : (atDecorated σ (betaPattern σ)).shape.left ≠
        (atDecorated σ (betaPattern σ)).target := by
      change (0 : Fin (σ.circles + 1 + 1)) ≠ σ.left.succ.succ
      exact (Fin.succ_ne_zero _).symm
    change h2Row _ (atDecorated σ (betaPattern σ)).target 0
      (atDecorated σ (betaPattern σ)).shape.left = 0
    rw [h2Row, Function.update_of_ne hne, hz]
  · have hne : (atDecorated σ (betaPattern σ)).shape.right ≠
        (atDecorated σ (betaPattern σ)).target := by
      change (1 : Fin (σ.circles + 1 + 1)) ≠ σ.left.succ.succ
      intro h
      have hh : (0 : Fin (σ.circles + 1)) = σ.left.succ := Fin.succ_injective _ h
      exact Fin.succ_ne_zero _ hh.symm
    change h2Row _ (atDecorated σ (betaPattern σ)).target 0
      (atDecorated σ (betaPattern σ)).shape.right = 0
    rw [h2Row, Function.update_of_ne hne, hz]

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `insertion_lift_metadata` -/

section

/-! # Uniform size, index and active-degree bounds for the diagonal lift -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

variable {d m : ℕ}

theorem atDecorated_shape_induction (P : BipartiteShape → Prop)
    (hs : ∀ ρ, P ρ → P ρ.addSquare) (hc : ∀ ρ, P ρ → P ρ.addCircle)
    (hb : ∀ ρ L R, P ρ → P (ρ.withBoundary L R))
    (σ : BipartiteShape) (hσ : P σ) (π : ATPattern σ) : P (atDecorated σ π).shape := by
  have ho (p : Pattern σ) : P (decorated σ p).shape := by
    rcases p with ⟨_ | t, _ | x, _ | y⟩
    · exact hb _ _ _ (hc _ (hc _ (hs _ hσ)))
    · exact hb _ _ _ (hc _ (hs _ hσ))
    · exact hb _ _ _ (hc _ (hs _ hσ))
    · exact hb _ _ _ (hs _ hσ)
    · exact hb _ _ _ (hc _ (hc _ hσ))
    · exact hb _ _ _ (hc _ hσ)
    · exact hb _ _ _ (hc _ hσ)
    · exact hb _ _ _ hσ
  rcases π with ⟨p, _ | c⟩
  · exact hc _ (ho p)
  · exact ho p

theorem atDecorated_squares (σ : BipartiteShape) (π : ATPattern σ) :
    (atDecorated σ π).shape.squares = σ.squares + freshSquares π.1 := by
  rcases π with ⟨p, _ | c⟩ <;> exact decorated_squares σ p

theorem atDecorated_circles (σ : BipartiteShape) (π : ATPattern σ) :
    (atDecorated σ π).shape.circles =
      σ.circles + freshCircles π.1 + (if π.2 = none then 1 else 0) := by
  rcases π with ⟨p, _ | c⟩
  · change (decorated σ p).shape.circles + 1 = σ.circles + freshCircles p + 1
    rw [decorated_circles]
  · change (decorated σ p).shape.circles = σ.circles + freshCircles p + 0
    simpa only [Nat.add_zero] using decorated_circles σ p

theorem atShape_size_le (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) :
    (atShape σ π β b).squares + (atShape σ π β b).circles ≤ σ.squares + σ.circles + 4 := by
  have hs : (atShape σ π β b).squares ≤ (atDecorated σ π).shape.squares :=
    le_of_le_of_eq (Finset.card_le_univ (atRaw σ π β b).keptSquares) (Fintype.card_fin _)
  have hc : (atShape σ π β b).circles ≤ (atDecorated σ π).shape.circles :=
    le_of_le_of_eq (Finset.card_le_univ (atRaw σ π β b).keptCircles) (Fintype.card_fin _)
  have hs' := atDecorated_squares σ π
  have hc' := atDecorated_circles σ π
  unfold freshSquares at hs'
  unfold freshCircles at hc'
  split_ifs at hs' hc' <;> omega

theorem atDecorated_index_le (σ : BipartiteShape) {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I)
    (π : ATPattern σ) : ∀ u w, (atDecorated σ π).shape.index u w ≤ I :=
  atDecorated_shape_induction (fun ρ => ∀ u w, ρ.index u w ≤ I)
    (fun ρ h => index_addSquare_le ρ h) (fun ρ h => index_addCircle_le ρ h)
    (fun _ _ _ h => h) σ hI π

theorem atShape_index_le (σ : BipartiteShape) {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I)
    (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (hc : atCoeff σ d m π β b ≠ 0) : ∀ u w, (atShape σ π β b).index u w ≤ I + 3 := by
  have hLR := (at_valid_of_coeff_ne_zero σ π β b hc).1
  have hrow (w : Fin (atDecorated σ π).shape.circles) : atRow σ π β b w ≤ I + 3 := by
    have hl := linIndex_le_add_card 2
      (h2Row ((atDecorated σ π).shape.index (atDecorated σ π).sq) (atDecorated σ π).target β)
      (atDec σ π) b w
    have hh : h2Row ((atDecorated σ π).shape.index (atDecorated σ π).sq)
        (atDecorated σ π).target β w ≤ I + 2 := by
      unfold h2Row
      by_cases hw : w = (atDecorated σ π).target
      · subst hw
        rw [Function.update_self]
        have hi := atDecorated_index_le σ hI π (atDecorated σ π).sq (atDecorated σ π).target
        unfold h2Index
        omega
      · rw [Function.update_of_ne hw]
        exact (atDecorated_index_le σ hI π _ _).trans (Nat.le_add_right I 2)
    have hcount : (Finset.univ.filter fun t => atDec σ π t = w).card ≤ 1 := by
      rw [Finset.card_filter, Fin.sum_univ_two]
      change (if (atDecorated σ π).shape.left = w then 1 else 0) +
        (if (atDecorated σ π).shape.right = w then 1 else 0) ≤ (1 : ℕ)
      by_cases hL : (atDecorated σ π).shape.left = w
      · have hR : (atDecorated σ π).shape.right ≠ w := fun h => hLR (hL.trans h.symm)
        simp [hL, hR]
      · split_ifs <;> omega
    change linIndex 2 _ _ b w ≤ I + 3
    omega
  have hraw : ∀ (u : Fin (atRaw σ π β b).squares) (w : Fin (atRaw σ π β b).circles),
      (atRaw σ π β b).index u w ≤ I + 3 := by
    intro u w
    by_cases hu : u = (atDecorated σ π).sq
    · subst hu
      rw [atRaw_index_self]
      exact hrow w
    · rw [atRaw_index_of_ne σ π β b u w hu]
      exact (atDecorated_index_le σ hI π _ _).trans (Nat.le_add_right I 3)
  exact fun u w => hraw _ _

/-- The full finite family, including zero-coefficient diagonal-output patterns,
has the uniform index bound `I+4`. -/
theorem atShape_index_le_unconditional (σ : BipartiteShape) {I : ℕ}
    (hI : ∀ u w, σ.index u w ≤ I) (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    ∀ u w, (atShape σ π β b).index u w ≤ I + 4 := by
  have hrow (w : Fin (atDecorated σ π).shape.circles) : atRow σ π β b w ≤ I + 4 := by
    have hl := linIndex_le_add_card 2
      (h2Row ((atDecorated σ π).shape.index (atDecorated σ π).sq) (atDecorated σ π).target β)
      (atDec σ π) b w
    have hh : h2Row ((atDecorated σ π).shape.index (atDecorated σ π).sq)
        (atDecorated σ π).target β w ≤ I + 2 := by
      unfold h2Row
      by_cases hw : w = (atDecorated σ π).target
      · subst hw
        rw [Function.update_self]
        have hi := atDecorated_index_le σ hI π (atDecorated σ π).sq (atDecorated σ π).target
        unfold h2Index
        omega
      · rw [Function.update_of_ne hw]
        exact (atDecorated_index_le σ hI π _ _).trans (Nat.le_add_right I 2)
    have hcount : (Finset.univ.filter fun t => atDec σ π t = w).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_fin 2)
    change linIndex 2 _ _ b w ≤ I + 4
    omega
  have hraw : ∀ (u : Fin (atRaw σ π β b).squares) (w : Fin (atRaw σ π β b).circles),
      (atRaw σ π β b).index u w ≤ I + 4 := by
    intro u w
    by_cases hu : u = (atDecorated σ π).sq
    · subst hu
      rw [atRaw_index_self]
      exact hrow w
    · rw [atRaw_index_of_ne σ π β b u w hu]
      exact (atDecorated_index_le σ hI π _ _).trans (Nat.le_add_right I 4)
  exact fun u w => hraw _ _

theorem atDecorated_activeDegree_le (σ : BipartiteShape) {Δ : ℕ}
    (hΔ : ∀ x, activeDegree σ x ≤ Δ) (π : ATPattern σ) :
    ∀ x, activeDegree (atDecorated σ π).shape x ≤ Δ :=
  atDecorated_shape_induction (fun ρ => ∀ x, activeDegree ρ x ≤ Δ)
    (fun ρ h => activeDegree_addSquare_le ρ h)
    (fun ρ h => activeDegree_addCircle_le ρ h)
    (fun ρ L R h => activeDegree_withBoundary_le ρ L R h) σ hΔ π

def atTouchedCircles (σ : BipartiteShape) (π : ATPattern σ) :
    Finset (Fin (atDecorated σ π).shape.circles) :=
  insert (atDecorated σ π).target (Finset.univ.image (atDec σ π))

theorem card_atTouchedCircles_le (σ : BipartiteShape) (π : ATPattern σ) :
    (atTouchedCircles σ π).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans_eq (Finset.card_fin 2)) 1)

theorem atRow_eq_of_not_touched (σ : BipartiteShape) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (w : Fin (atDecorated σ π).shape.circles)
    (hw : w ∉ atTouchedCircles σ π) :
    atRow σ π β b w = (atDecorated σ π).shape.index (atDecorated σ π).sq w := by
  have ht : w ≠ (atDecorated σ π).target := fun h =>
    hw (Finset.mem_insert.mpr (Or.inl h))
  have hD : ∀ t, atDec σ π t ≠ w := fun t h =>
    hw (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩)))
  exact atRow_of_ne σ π β b w ht (hD 0).symm (hD 1).symm

theorem atShape_activeDegree_le (σ : BipartiteShape) {Δ : ℕ}
    (hΔ : ∀ x, activeDegree σ x ≤ Δ) (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    ∀ x, activeDegree (atShape σ π β b) x ≤ Δ + 3 := by
  apply activeDegree_prune_le (atRaw σ π β b)
  intro x
  exact (activeDegree_setRow_le (atDecorated σ π).shape (atDecorated σ π).sq (atRow σ π β b)
    (atTouchedCircles σ π) (atRow_eq_of_not_touched σ π β b) x).trans
      (Nat.add_le_add (atDecorated_activeDegree_le σ hΔ π x) (card_atTouchedCircles_le σ π))

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `insertion_lift_transfer` -/

section

/-! # The local surgery underlying diagonal-lift traversal transfer -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted

/-- The sample/output decoration adds only isolated vertices before the new row
is inserted. No arithmetic description of vertex offsets is needed. -/
def outputExtension (σ : BipartiteShape) (π : Pattern σ) :
    IsolatedExtension σ (decorated σ π).shape := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩
  · exact (IsolatedExtension.refl σ).addSquare.addCircle.addCircle.withBoundary _ _
  · exact (IsolatedExtension.refl σ).addSquare.addCircle.withBoundary _ _
  · exact (IsolatedExtension.refl σ).addSquare.addCircle.withBoundary _ _
  · exact (IsolatedExtension.refl σ).addSquare.withBoundary _ _
  · exact (IsolatedExtension.refl σ).addCircle.addCircle.withBoundary _ _
  · exact (IsolatedExtension.refl σ).addCircle.withBoundary _ _
  · exact (IsolatedExtension.refl σ).addCircle.withBoundary _ _
  · exact (IsolatedExtension.refl σ).withBoundary _ _

def atExtension (σ : BipartiteShape) (π : ATPattern σ) :
    IsolatedExtension σ (atDecorated σ π).shape := by
  rcases π with ⟨p, _ | c⟩
  · exact (outputExtension σ p).addCircle
  · exact outputExtension σ p

theorem atDecorated_vertexCount_sub_le (σ : BipartiteShape) (π : ATPattern σ) :
    (atDecorated σ π).shape.vertexCount - σ.vertexCount ≤ 4 := by
  have hs := atDecorated_squares σ π
  have hc := atDecorated_circles σ π
  unfold freshSquares at hs
  unfold freshCircles at hc
  unfold vertexCount
  split_ifs at hs hc <;> omega

theorem left_mem_atTouchedCircles (σ : BipartiteShape) (π : ATPattern σ) :
    (atDecorated σ π).shape.left ∈ atTouchedCircles σ π := by
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)

theorem right_mem_atTouchedCircles (σ : BipartiteShape) (π : ATPattern σ) :
    (atDecorated σ π).shape.right ∈ atTouchedCircles σ π := by
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩)

theorem atExtension_new_card_le (σ : BipartiteShape) (π : ATPattern σ) :
    (Finset.univ.filter fun x => (atExtension σ π).old x = none).card ≤ 4 := by
  rw [(atExtension σ π).card_new]
  exact atDecorated_vertexCount_sub_le σ π

/-- Transfer the source traversal through the isolated extension, local row
change and pruning. -/
noncomputable def atTraversal (σ : BipartiteShape) (T : Traversal σ)
    (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool) : Traversal (atShape σ π β b) :=
  (atExtension σ π).rowSurgeryTraversal T (atDecorated σ π).sq (atRow σ π β b)

theorem atTraversal_roots_card_le (σ : BipartiteShape) (T : Traversal σ)
    (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    (atTraversal σ T π β b).roots.card ≤ T.roots.card + 8 := by
  have h := (atExtension σ π).rowSurgeryTraversal_roots_card_le T (atDecorated σ π).sq
    (atRow σ π β b) (atTouchedCircles σ π) (atRow_eq_of_not_touched σ π β b)
  have hS := card_atTouchedCircles_le σ π
  have hV := atDecorated_vertexCount_sub_le σ π
  change ((atExtension σ π).rowSurgeryTraversal T _ _).roots.card ≤ _
  omega

theorem atTraversal_exceptionalCount_le (σ : BipartiteShape) (T : Traversal σ)
    (π : ATPattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    (atTraversal σ T π β b).exceptionalCount ≤ T.exceptionalCount + 4 := by
  have h := (atExtension σ π).rowSurgeryTraversal_exceptionalCount_le T (atDecorated σ π).sq
    (atRow σ π β b) (atTouchedCircles σ π) (atRow_eq_of_not_touched σ π β b)
    (left_mem_atTouchedCircles σ π) (right_mem_atTouchedCircles σ π)
  have hS := card_atTouchedCircles_le σ π
  change ((atExtension σ π).rowSurgeryTraversal T _ _).exceptionalCount ≤ _
  omega

/-- All untouched vertices retain their original branching cost. -/
noncomputable def atWeights {σ : BipartiteShape} {T : Traversal σ} (W : BranchWeights T)
    {Δ : ℕ} (hΔ : ∀ x, activeDegree σ x ≤ Δ) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : BranchWeights (atTraversal σ T π β b) :=
  (atExtension σ π).rowSurgeryWeights W (atDecorated σ π).sq (atRow σ π β b)
    (atShape_activeDegree_le σ hΔ π β b)

theorem atWeights_factor_le {σ : BipartiteShape} {T : Traversal σ} (W : BranchWeights T)
    {Δ : ℕ} (hΔ : ∀ x, activeDegree σ x ≤ Δ) (π : ATPattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) :
    (atWeights W hΔ π β b).factor ≤ W.factor * ((Δ + 3).factorial) ^ 4 := by
  have h := (atExtension σ π).rowSurgeryWeights_factor_le W (atDecorated σ π).sq
    (atRow σ π β b) (atTouchedCircles σ π) (atRow_eq_of_not_touched σ π β b)
    (left_mem_atTouchedCircles σ π) (right_mem_atTouchedCircles σ π)
    (atShape_activeDegree_le σ hΔ π β b)
  have hS := card_atTouchedCircles_le σ π
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  exact Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega)

end EllipsoidFitting.Graph.BetaInsertion

end
