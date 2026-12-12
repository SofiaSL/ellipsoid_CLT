import proof.lambda.leading_split
import proof.beta.insertion_lift_transfer
import proof.beta.insertion_beta
import proof.beta.insertion_lift_parity

/-!
# Term mass

This module collects the following parts, each in its own section:

- `at_bridge`: AT's middle H₂ branch changes no index. It supplies the geometry of the lambda terms, but its extra scalar is kept explicit and is never divided out.
- `static_transfer`: Leading-lambda traversals retain the original source branching factor. Only fixed local factorial costs are added by the two successive surgeries.
- `term_order`: No coordinate is pruned by the two-output calculus: the only changed circles are retained boundaries. A selected row of degree at least three cannot disappear after two linear decorations.
- `term_mass`: Transfer the sharper lambda exponent to AT's single-term mass theorem. The artificial factor `(1-1/d)*4/d` is charged explicitly, and its extra inverse power is canceled only after the two-unit expone
-/

/-! ## `at_bridge` -/

section

/-! AT's middle H₂ branch changes no index. It supplies the geometry of the
lambda terms, but its extra scalar is kept explicit and is never divided out. -/

open Matrix Polynomial
open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted

variable {d m : ℕ}

def lambdaATPattern (σ : BipartiteShape) (π : Pattern σ) : ATPattern σ :=
  ⟨π, some (atSourceCircle σ π)⟩

theorem h2Row_one {n : ℕ} (r : Fin n → ℕ) (a : Fin n) :
    h2Row r a (1 : Fin 3) = r := by
  simp [h2Row, h2Index, Function.update_eq_self]

theorem atRow_lambdaATPattern (σ : BipartiteShape) (π : Pattern σ) (b : Fin 2 → Bool) :
    atRow σ (lambdaATPattern σ π) 1 b = lambdaTermRow σ π b := by
  simp only [atRow, lambdaATPattern, atDecorated, h2Row_one, atDec, lambdaTermRow]

theorem lambdaTermRaw_eq_atRaw (σ : BipartiteShape) (π : Pattern σ) (b : Fin 2 → Bool) :
    lambdaTermRaw σ π b = atRaw σ (lambdaATPattern σ π) 1 b := by
  rw [atRaw, atRow_lambdaATPattern]
  rfl

theorem lambdaTermShape_eq_atShape (σ : BipartiteShape) (π : Pattern σ) (b : Fin 2 → Bool) :
    lambdaTermShape σ π b = atShape σ (lambdaATPattern σ π) 1 b := by
  rw [lambdaTermShape, lambdaTermRaw_eq_atRaw]
  rfl

/-- The AT coefficient has two additional factors. The genuine lambda
coefficient remains meaningful when either additional factor vanishes. -/
theorem atCoeff_lambdaATPattern (σ : BipartiteShape) (π : Pattern σ) (b : Fin 2 → Bool)
    (d m : ℕ) :
    atCoeff σ d m (lambdaATPattern σ π) 1 b =
      (1 - 1 / (d : ℝ)) *
        (2 * ((decorated σ π).shape.index (decorated σ π).sq (atSourceCircle σ π) : ℝ) / d) *
        lambdaTermCoeff σ d m π b := by
  simp only [atCoeff, atTraceCoeff, lambdaATPattern, atDecorated, h2Coeff,
    Matrix.cons_val_one, Matrix.cons_val_zero, ite_true, h2Row_one, atDec, lambdaTermCoeff]
  erw [← lambdaTermRaw_eq_atRaw]
  split_ifs <;> ring

/-- Source-to-term traversal geometry can be reused without any claim that
the scalar coefficients of the two expansions agree. -/
noncomputable def lambdaTraversal (σ : BipartiteShape) (T : Traversal σ)
    (π : Pattern σ) (b : Fin 2 → Bool) : Traversal (lambdaTermShape σ π b) :=
  (lambdaTermShape_eq_atShape σ π b).symm ▸ atTraversal σ T (lambdaATPattern σ π) 1 b

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `static_transfer` -/

section

/-! Leading-lambda traversals retain the original source branching factor.
Only fixed local factorial costs are added by the two successive surgeries. -/

open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted

noncomputable def lambdaLeadATIso (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) :
    Iso (atShape (zLead σ) (lambdaATPattern (zLead σ) (some 0, none, none)) 1
      (fun _ => true)) (lambdaLead σ) := by
  rw [← lambdaTermShape_eq_atShape, lambdaTermShape, lambdaTermRaw_fresh_true]
  exact pruneIsoOfAdmissible _ (lambdaLead_admissible σ hσ)

noncomputable def lambdaLeadTraversal (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (T : Traversal σ) : Traversal (lambdaLead σ) :=
  (atTraversal (zLead σ) (zLeadTraversal σ hσ T)
    (lambdaATPattern (zLead σ) (some 0, none, none)) 1 (fun _ => true)).ofIso
      (lambdaLeadATIso σ hσ)

theorem lambdaLeadTraversal_roots_card_le (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (T : Traversal σ) :
    (lambdaLeadTraversal σ hσ T).roots.card ≤ T.roots.card + 14 := by
  have h1 := Traversal.ofIso_roots_card_le
    (atTraversal (zLead σ) (zLeadTraversal σ hσ T)
      (lambdaATPattern (zLead σ) (some 0, none, none)) 1 (fun _ => true))
    (lambdaLeadATIso σ hσ)
  have h2 := atTraversal_roots_card_le (zLead σ) (zLeadTraversal σ hσ T)
    (lambdaATPattern (zLead σ) (some 0, none, none)) 1 (fun _ => true)
  have h3 := zLeadTraversal_roots_card_le σ hσ T
  change ((atTraversal _ _ _ _ _).ofIso _).roots.card ≤ _
  omega

noncomputable def lambdaLeadWeights {σ : BipartiteShape} (hσ : GeometricWord.Admissible σ)
    {T : Traversal σ} (W : BranchWeights T) {Δ ZΔ : ℕ}
    (hΔ : ∀ x, activeDegree σ x ≤ Δ) (hZ : ∀ x, activeDegree (zLead σ) x ≤ ZΔ) :
    BranchWeights (lambdaLeadTraversal σ hσ T) :=
  (atWeights (zLeadWeights hσ W hΔ) hZ
    (lambdaATPattern (zLead σ) (some 0, none, none)) 1 (fun _ => true)).ofIso
      (lambdaLeadATIso σ hσ)

theorem lambdaLeadWeights_factor_le {σ : BipartiteShape} (hσ : GeometricWord.Admissible σ)
    {T : Traversal σ} (W : BranchWeights T) {Δ ZΔ : ℕ}
    (hΔ : ∀ x, activeDegree σ x ≤ Δ) (hZ : ∀ x, activeDegree (zLead σ) x ≤ ZΔ) :
    (lambdaLeadWeights hσ W hΔ hZ).factor ≤
      W.factor * (Δ + 3).factorial ^ 4 * (ZΔ + 3).factorial ^ 4 := by
  apply (BranchWeights.factor_ofIso_le _ _).trans
  apply (atWeights_factor_le _ _ _ _ _).trans
  exact Nat.mul_le_mul_right _ (zLeadWeights_factor_le hσ W hΔ)

theorem lambdaRaw_index_le (σ : BipartiteShape) (u : Fin σ.squares) {I : ℕ}
    (hI : ∀ s w, σ.index s w ≤ I) : ∀ s w, (lambdaRaw σ u).index s w ≤ max I 1 := by
  intro s w
  refine Fin.cases ?_ (fun w => Fin.cases ?_ (fun w => (hI s w).trans (le_max_left _ _)) w) w
  all_goals simp only [Fin.cases_zero, Fin.cases_succ]; split_ifs <;> omega

theorem lambdaLead_index_le (σ : BipartiteShape) {I : ℕ}
    (hI : ∀ s w, σ.index s w ≤ I) : ∀ s w, (lambdaLead σ).index s w ≤ max I 2 := by
  have h := lambdaRaw_index_le (zLead σ) 0 (zLead_index_le σ hI)
  simpa only [max_assoc, show max 2 1 = 2 by decide] using h

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `term_order` -/

section

/-! No coordinate is pruned by the two-output calculus: the only changed
circles are retained boundaries. A selected row of degree at least three
cannot disappear after two linear decorations. -/

open Matrix Polynomial
open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

variable {d m : ℕ}

theorem lambda_valid_of_coeff_ne_zero (σ : BipartiteShape) (π : Pattern σ)
    (b : Fin 2 → Bool) (hc : lambdaTermCoeff σ d m π b ≠ 0) :
    (decorated σ π).shape.left ≠ (decorated σ π).shape.right ∧
    LinValid 2 ((decorated σ π).shape.index (decorated σ π).sq)
      ![(decorated σ π).shape.left, (decorated σ π).shape.right] b := by
  have hLR : (decorated σ π).shape.left ≠ (decorated σ π).shape.right := by
    intro h
    exact hc (by simp [lambdaTermCoeff, h])
  refine ⟨hLR, ?_⟩
  by_contra hv
  have hz := linCoeff_eq_zero_of_not_valid d
    ((decorated σ π).shape.index (decorated σ π).sq)
    ![(decorated σ π).shape.left, (decorated σ π).shape.right] b hv
  exact hc (by simp [lambdaTermCoeff, hLR, hz])

theorem lambdaTermRow_of_ne (σ : BipartiteShape) (π : Pattern σ) (b : Fin 2 → Bool)
    (w : Fin (decorated σ π).shape.circles)
    (hL : w ≠ (decorated σ π).shape.left) (hR : w ≠ (decorated σ π).shape.right) :
    lambdaTermRow σ π b w = (decorated σ π).shape.index (decorated σ π).sq w :=
  linIndex_of_forall_ne 2 _ _ b w (Fin.forall_fin_two.mpr ⟨hL.symm, hR.symm⟩)

theorem lambdaTermRaw_index_self (σ : BipartiteShape) (π : Pattern σ) (b : Fin 2 → Bool)
    (w : Fin (lambdaTermRaw σ π b).circles) :
    (lambdaTermRaw σ π b).index (decorated σ π).sq w = lambdaTermRow σ π b w :=
  ite_eq_left rfl

theorem lambdaTermRaw_index_of_ne (σ : BipartiteShape) (π : Pattern σ) (b : Fin 2 → Bool)
    (u : Fin (lambdaTermRaw σ π b).squares) (w : Fin (lambdaTermRaw σ π b).circles)
    (hu : u ≠ (decorated σ π).sq) :
    (lambdaTermRaw σ π b).index u w = (decorated σ π).shape.index u w :=
  ite_eq_right hu

theorem lambdaTermRaw_keptCircles (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : Pattern σ) (b : Fin 2 → Bool) :
    (lambdaTermRaw σ π b).keptCircles = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro w
  simp only [keptCircles, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hL : w = (decorated σ π).shape.left
  · exact Or.inr (Or.inl hL)
  by_cases hR : w = (decorated σ π).shape.right
  · exact Or.inr (Or.inr hR)
  obtain ⟨u, hu, -⟩ := exists_index_ne_zero_of_ne_dec σ hσ π w
    (by simpa only [← (decorated_boundary_eq_dec σ π).1] using hL)
    (by simpa only [← (decorated_boundary_eq_dec σ π).2] using hR)
  refine Or.inl ⟨u, ?_⟩
  by_cases hs : u = (decorated σ π).sq
  · subst u
    rw [lambdaTermRaw_index_self, lambdaTermRow_of_ne σ π b w hL hR]
    exact hu
  · rw [lambdaTermRaw_index_of_ne σ π b u w hs]
    exact hu

theorem lambdaTermRaw_keptSquares (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : Pattern σ) (b : Fin 2 → Bool) (hc : lambdaTermCoeff σ d m π b ≠ 0)
    (hrow : 3 ≤ ∑ w, (decorated σ π).shape.index (decorated σ π).sq w) :
    (lambdaTermRaw σ π b).keptSquares = Finset.univ := by
  have hv := (lambda_valid_of_coeff_ne_zero σ π b hc).2
  have hsum := sum_linIndex ((decorated σ π).shape.index (decorated σ π).sq)
    ![(decorated σ π).shape.left, (decorated σ π).shape.right] b hv
  have hlo : (Finset.univ.filter fun t : Fin 2 => b t = false).card ≤ 2 := by
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hactive : ∃ w, lambdaTermRow σ π b w ≠ 0 := by
    by_contra hn
    push Not at hn
    have hz : ∑ w, lambdaTermRow σ π b w = 0 := by simp [hn]
    change ((∑ w, lambdaTermRow σ π b w : ℕ) : ℤ) =
        ((∑ w, (decorated σ π).shape.index (decorated σ π).sq w : ℕ) : ℤ) +
          ((Finset.univ.filter fun t : Fin 2 => b t = true).card : ℤ) -
          ((Finset.univ.filter fun t : Fin 2 => b t = false).card : ℤ) at hsum
    omega
  apply Finset.eq_univ_of_forall
  intro u
  simp only [keptSquares, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hu : u = (decorated σ π).sq
  · subst u
    obtain ⟨w, hw⟩ := hactive
    exact ⟨w, fun h => hw ((lambdaTermRaw_index_self σ π b w).symm.trans h)⟩
  · obtain ⟨w, hw⟩ := decorated_square_active σ hσ π u hu
    exact ⟨w, by simpa only [lambdaTermRaw_index_of_ne σ π b u w hu] using hw⟩

theorem lambdaTermRaw_pruneFactor (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : Pattern σ) (b : Fin 2 → Bool) (hc : lambdaTermCoeff σ d m π b ≠ 0)
    (hrow : 3 ≤ ∑ w, (decorated σ π).shape.index (decorated σ π).sq w) :
    (lambdaTermRaw σ π b).pruneFactor d m = 1 := by
  simp [pruneFactor, lambdaTermRaw_keptCircles σ hσ π b,
    lambdaTermRaw_keptSquares σ hσ π b hc hrow]

def lambdaLowerings (b : Fin 2 → Bool) : ℕ :=
  (Finset.univ.filter fun t => b t = false).card

/-- Here the pruning factor is one; each linear lowering contributes one
power of `d⁻¹`, hence two units in this doubled exponent. -/
noncomputable def lambdaEffTwice (σ : BipartiteShape) (π : Pattern σ)
    (b : Fin 2 → Bool) : ℤ :=
  twiceExponent (lambdaTermShape σ π b) - 2 * (lambdaLowerings b : ℤ)

theorem lambdaEffTwice_eq (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : Pattern σ) (b : Fin 2 → Bool) (hc : lambdaTermCoeff σ d m π b ≠ 0)
    (hrow : 3 ≤ ∑ w, (decorated σ π).shape.index (decorated σ π).sq w) :
    lambdaEffTwice σ π b = twiceExponent σ + (freshWeight π : ℤ) - 2 := by
  have hv := (lambda_valid_of_coeff_ne_zero σ π b hc).2
  have hsum := sum_linIndex ((decorated σ π).shape.index (decorated σ π).sq)
    ![(decorated σ π).shape.left, (decorated σ π).shape.right] b hv
  have hcount : (Finset.univ.filter fun t => b t = true).card + lambdaLowerings b = 2 := by
    simpa [lambdaLowerings] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun t => b t = true)
  have hdec : twiceExponent (decorated σ π).shape = twiceExponent σ + freshWeight π := by
    simpa [lambdaATPattern, atDecorated, atFreshWeight] using
      twiceExponent_atDecorated σ (lambdaATPattern σ π)
  have hraw := twiceExponent_setRow (decorated σ π).shape (decorated σ π).sq
    (lambdaTermRow σ π b)
  have hpr : twiceExponent (lambdaTermShape σ π b) = twiceExponent (lambdaTermRaw σ π b) := by
    rw [lambdaTermShape, twiceExponent_prune,
      lambdaTermRaw_keptSquares σ hσ π b hc hrow, lambdaTermRaw_keptCircles σ hσ π b]
    simp
  change ((∑ w, lambdaTermRow σ π b w : ℕ) : ℤ) =
      ((∑ w, (decorated σ π).shape.index (decorated σ π).sq w : ℕ) : ℤ) +
        ((Finset.univ.filter fun t : Fin 2 => b t = true).card : ℤ) -
        ((Finset.univ.filter fun t : Fin 2 => b t = false).card : ℤ) at hsum
  change twiceExponent (lambdaTermRaw σ π b) = twiceExponent (decorated σ π).shape +
    ((∑ w, (decorated σ π).shape.index (decorated σ π).sq w : ℕ) : ℤ) -
    ((∑ w, lambdaTermRow σ π b w : ℕ) : ℤ) at hraw
  unfold lambdaEffTwice
  rw [hpr, hraw, hdec]
  unfold lambdaLowerings at hcount ⊢
  omega

theorem lambdaDecorated_row_sum (σ : BipartiteShape) (u : Fin σ.squares)
    (x y : Option (Fin σ.circles)) :
    (∑ w, (decorated σ (some u, x, y)).shape.index
      (decorated σ (some u, x, y)).sq w) = ∑ w, σ.index u w := by
  cases x <;> cases y <;>
    simp [decorated, addCircle, withBoundary, Fin.sum_univ_succ]

theorem lambdaZLead_effTwice_eq (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (x y : Option (Fin (zLead σ).circles)) (b : Fin 2 → Bool)
    (hc : lambdaTermCoeff (zLead σ) d m (some 0, x, y) b ≠ 0) :
    lambdaEffTwice (zLead σ) (some 0, x, y) b =
      twiceExponent σ - 3 + (if x = none then 1 else 0) + (if y = none then 1 else 0) := by
  rw [lambdaEffTwice_eq _ (zLead_admissible σ hσ) _ _ hc (by
    rw [lambdaDecorated_row_sum, zLead_row_sum_zero]; omega), zLead_twiceExponent]
  simp only [freshWeight, Option.some_ne_none, ite_false]
  split_ifs <;> norm_num <;> omega

theorem lambdaZLead_remainder_effTwice_le (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (x y : Option (Fin (zLead σ).circles))
    (b : Fin 2 → Bool) (hc : lambdaTermCoeff (zLead σ) d m (some 0, x, y) b ≠ 0)
    (hrest : x ≠ none ∨ y ≠ none) :
    lambdaEffTwice (zLead σ) (some 0, x, y) b ≤ twiceExponent σ - 2 := by
  rw [lambdaZLead_effTwice_eq σ hσ x y b hc]
  split_ifs <;> simp_all
  omega

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `term_mass` -/

section

/-! Transfer the sharper lambda exponent to AT's single-term mass theorem.
The artificial factor `(1-1/d)*4/d` is charged explicitly, and its extra
inverse power is canceled only after the two-unit exponent improvement. -/

open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

variable {d m : ℕ}

theorem lambdaZLead_target_index (σ : BipartiteShape)
    (x y : Option (Fin (zLead σ).circles)) :
    (decorated (zLead σ) (some 0, x, y)).shape.index
      (decorated (zLead σ) (some 0, x, y)).sq
      (atSourceCircle (zLead σ) (some 0, x, y)) = 2 := by
  cases x <;> cases y <;> rfl

theorem lambdaZLead_atCoeff (σ : BipartiteShape)
    (x y : Option (Fin (zLead σ).circles)) (b : Fin 2 → Bool) (d m : ℕ) :
    atCoeff (zLead σ) d m (lambdaATPattern (zLead σ) (some 0, x, y)) 1 b =
      ((1 - 1 / (d : ℝ)) * (4 / (d : ℝ))) *
        lambdaTermCoeff (zLead σ) d m (some 0, x, y) b := by
  rw [atCoeff_lambdaATPattern, lambdaZLead_target_index]
  norm_num

theorem lambdaZLead_atEffTwice (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (x y : Option (Fin (zLead σ).circles)) (b : Fin 2 → Bool)
    (hc : lambdaTermCoeff (zLead σ) d m (some 0, x, y) b ≠ 0) :
    atEffTwice (zLead σ) (lambdaATPattern (zLead σ) (some 0, x, y)) 1 b =
      lambdaEffTwice (zLead σ) (some 0, x, y) b - 2 := by
  have hrow : 3 ≤ ∑ w, (decorated (zLead σ) (some 0, x, y)).shape.index
      (decorated (zLead σ) (some 0, x, y)).sq w := by
    rw [lambdaDecorated_row_sum, zLead_row_sum_zero]
    omega
  have hs : atRemovedSquares (zLead σ)
      (lambdaATPattern (zLead σ) (some 0, x, y)) 1 b = 0 := by
    unfold atRemovedSquares
    rw [← lambdaTermRaw_eq_atRaw,
      lambdaTermRaw_keptSquares _ (zLead_admissible σ hσ) _ _ hc hrow]
    simp
  have hcirc : atRemovedCircles (zLead σ)
      (lambdaATPattern (zLead σ) (some 0, x, y)) 1 b = 0 := by
    unfold atRemovedCircles
    rw [← lambdaTermRaw_eq_atRaw, lambdaTermRaw_keptCircles _ (zLead_admissible σ hσ)]
    simp
  unfold atEffTwice
  rw [← lambdaTermShape_eq_atShape, hs, hcirc]
  simp only [atLowerings, atTraceLoss, lambdaATPattern ,
    Nat.cast_zero, mul_zero , add_zero, lambdaEffTwice, lambdaLowerings]
  push_cast
  norm_num only [Fin.val_one, Nat.cast_one]
  ring

/-- A genuine lambda term with relative exponent `r` has the same relative
mass decay. The AT invocation below uses the sharper exponent `r-2`. -/
theorem lambdaZLeadMass_le (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I) {γ : ℝ}
    (hd : 2 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ)^2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (x y : Option (Fin (zLead σ).circles)) (b : Fin 2 → Bool) (r : ℤ)
    (he : lambdaTermCoeff (zLead σ) d m (some 0, x, y) b ≠ 0 →
      lambdaEffTwice (zLead σ) (some 0, x, y) b ≤ twiceExponent (zLead σ) + r) :
    |lambdaTermCoeff (zLead σ) d m (some 0, x, y) b| *
      shapeWeight d γ (lambdaTermShape (zLead σ) (some 0, x, y) b) ≤
      ((2 * max I 2 + 4 : ℕ) : ℝ)^4 * (((max I 2 + 4).factorial : ℕ) : ℝ)^2 *
        shapeWeight d γ (zLead σ) * (d : ℝ)^((r : ℝ) / 2) := by
  have hd0 : 0 < (d : ℝ) := by linarith
  have hd1 : 1 ≤ (d : ℝ) := by linarith
  have hdim : (d : ℝ) ≠ 0 := ne_of_gt hd0
  have hmAT := atMass_le (zLead σ) (zLead_index_le σ hI) hd1 hm hγ0 hγ1
    (lambdaATPattern (zLead σ) (some 0, x, y)) 1 b (r - 2) (by
      intro hcAT
      have hc : lambdaTermCoeff (zLead σ) d m (some 0, x, y) b ≠ 0 := by
        intro hz
        rw [lambdaZLead_atCoeff, hz, mul_zero] at hcAT
        exact hcAT rfl
      rw [lambdaZLead_atEffTwice σ hσ x y b hc]
      have hh := he hc
      omega)
  rw [← lambdaTermShape_eq_atShape] at hmAT
  let f : ℝ := (1 - 1 / (d : ℝ)) * (4 / (d : ℝ))
  have hq : 1 / (d : ℝ) ≤ 1 := (div_le_one hd0).mpr hd1
  have hf : 0 ≤ f := mul_nonneg (sub_nonneg.mpr hq) (by positivity)
  have hdf : 1 ≤ (d : ℝ) * f := by
    have hq4 : 4 / (d : ℝ) ≤ 2 := (div_le_iff₀ hd0).mpr (by linarith)
    have heq : (d : ℝ) * f = 4 - 4 / (d : ℝ) := by
      dsimp only [f]
      field_simp [hdim]
    rw [heq]
    linarith
  have habs : |atCoeff (zLead σ) d m
      (lambdaATPattern (zLead σ) (some 0, x, y)) 1 b| =
      f * |lambdaTermCoeff (zLead σ) d m (some 0, x, y) b| := by
    rw [lambdaZLead_atCoeff, abs_mul, abs_of_nonneg hf]
  have hscale : |lambdaTermCoeff (zLead σ) d m (some 0, x, y) b| *
      shapeWeight d γ (lambdaTermShape (zLead σ) (some 0, x, y) b) ≤
      (d : ℝ) * (|atCoeff (zLead σ) d m
        (lambdaATPattern (zLead σ) (some 0, x, y)) 1 b| *
        shapeWeight d γ (lambdaTermShape (zLead σ) (some 0, x, y) b)) := by
    rw [habs]
    have hnonneg := mul_nonneg
      (abs_nonneg (lambdaTermCoeff (zLead σ) d m (some 0, x, y) b))
      (shapeWeight_nonneg d hγ0.le (lambdaTermShape (zLead σ) (some 0, x, y) b))
    nlinarith [mul_le_mul_of_nonneg_right hdf hnonneg]
  have hp : (d : ℝ) * (d : ℝ)^(((r - 2 : ℤ) : ℝ) / 2) =
      (d : ℝ)^((r : ℝ) / 2) := by
    calc (d : ℝ) * (d : ℝ)^(((r - 2 : ℤ) : ℝ) / 2)
        = (d : ℝ)^(1 : ℝ) * (d : ℝ)^(((r - 2 : ℤ) : ℝ) / 2) := by rw [Real.rpow_one]
      _ = (d : ℝ)^(1 + (((r - 2 : ℤ) : ℝ) / 2)) := by rw [Real.rpow_add hd0]
      _ = _ := by congr 1; push_cast; ring
  apply hscale.trans
  apply (mul_le_mul_of_nonneg_left hmAT hd0.le).trans_eq
  let C : ℝ := ((2 * max I 2 + 4 : ℕ) : ℝ)^4 *
    (((max I 2 + 4).factorial : ℕ) : ℝ)^2
  change (d : ℝ) * (C * shapeWeight d γ (zLead σ) *
      (d : ℝ)^(((r - 2 : ℤ) : ℝ) / 2)) =
    C * shapeWeight d γ (zLead σ) * (d : ℝ)^((r : ℝ) / 2)
  calc (d : ℝ) * (C * shapeWeight d γ (zLead σ) *
        (d : ℝ)^(((r - 2 : ℤ) : ℝ) / 2))
      = C * shapeWeight d γ (zLead σ) *
        ((d : ℝ) * (d : ℝ)^(((r - 2 : ℤ) : ℝ) / 2)) := by ring
    _ = _ := by rw [hp]

/-- Old-output terms are a full inverse dimension below the original source,
including the gain already present in the fresh diagonal closure. -/
theorem lambdaZLeadRestMass_le (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hLR : σ.left ≠ σ.right) {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I) {γ : ℝ}
    (hd : 2 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ)^2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (x y : Option (Fin (zLead σ).circles)) (b : Fin 2 → Bool)
    (hrest : x ≠ none ∨ y ≠ none) :
    |lambdaTermCoeff (zLead σ) d m (some 0, x, y) b| *
      shapeWeight d γ (lambdaTermShape (zLead σ) (some 0, x, y) b) ≤
      ((2 * max I 2 + 4 : ℕ) : ℝ)^4 * (((max I 2 + 4).factorial : ℕ) : ℝ)^2 *
        Real.sqrt 2 * γ^(1 / 2 : ℝ) * shapeWeight d γ σ * (d : ℝ)⁻¹ := by
  have hd0 : 0 < (d : ℝ) := by linarith
  have hmass := lambdaZLeadMass_le σ hσ hI hd hm hγ0 hγ1 x y b (-1) (by
    intro hc
    have h := lambdaZLead_remainder_effTwice_le σ hσ x y b hc hrest
    rw [zLead_twiceExponent]
    omega)
  have hw : shapeWeight d γ (zLead σ) =
      Real.sqrt 2 * γ^(1 / 2 : ℝ) * shapeWeight d γ σ * (d : ℝ)^(-(1 / 2 : ℝ)) := by
    have h := lambdaLead_shapeWeight σ hLR hd0 hγ0
    rw [lambdaRaw_shapeWeight] at h
    exact h
  have hp : (d : ℝ)^(-(1 / 2 : ℝ)) * (d : ℝ)^(-(1 / 2 : ℝ)) = (d : ℝ)⁻¹ := by
    rw [← Real.rpow_add hd0]
    norm_num
    exact Real.rpow_neg_one _
  norm_num only [Int.cast_neg, Int.cast_one] at hmass
  rw [hw] at hmass
  apply hmass.trans_eq
  calc ((2 * max I 2 + 4 : ℕ) : ℝ)^4 * (((max I 2 + 4).factorial : ℕ) : ℝ)^2 *
        (Real.sqrt 2 * γ^(1 / 2 : ℝ) * shapeWeight d γ σ * (d : ℝ)^(-(1 / 2 : ℝ))) *
        (d : ℝ)^(-(1 / 2 : ℝ))
      = ((2 * max I 2 + 4 : ℕ) : ℝ)^4 * (((max I 2 + 4).factorial : ℕ) : ℝ)^2 *
        Real.sqrt 2 * γ^(1 / 2 : ℝ) * shapeWeight d γ σ *
        ((d : ℝ)^(-(1 / 2 : ℝ)) * (d : ℝ)^(-(1 / 2 : ℝ))) := by ring
    _ = _ := by rw [hp]

end EllipsoidFitting.Graph.BetaInsertion

end
