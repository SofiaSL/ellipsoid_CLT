import proof.lambda.term_mass
import proof.beta.insertion_lift_parity
import proof.lambda.leading_split

/-!
# Remainder

This module collects the following parts, each in its own section:

- `remainder_geometry`: A dimension-independent index for the genuine old-output lambda terms. Validity is a combinatorial predicate, so the family geometry is uniform in the sample and coordinate dimensions, even when some 
- `remainder_sum`: Exact finite-family realization and cardinality of the lambda remainder. Invalid and collapsed terms have zero coefficient before any norm estimate.
-/

/-! ## `remainder_geometry` -/

section

/-! A dimension-independent index for the genuine old-output lambda terms.
Validity is a combinatorial predicate, so the family geometry is uniform in
the sample and coordinate dimensions, even when some coefficients vanish. -/

open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted

abbrev LambdaOutputChoice (σ : BipartiteShape) :=
  Option (Fin (zLead σ).circles) × Option (Fin (zLead σ).circles) × (Fin 2 → Bool)

def lambdaOutputValid (σ : BipartiteShape) (p : LambdaOutputChoice σ) : Prop :=
  (decorated (zLead σ) (some 0, p.1, p.2.1)).shape.left ≠
    (decorated (zLead σ) (some 0, p.1, p.2.1)).shape.right ∧
  LinValid 2
    ((decorated (zLead σ) (some 0, p.1, p.2.1)).shape.index
      (decorated (zLead σ) (some 0, p.1, p.2.1)).sq)
    ![(decorated (zLead σ) (some 0, p.1, p.2.1)).shape.left,
      (decorated (zLead σ) (some 0, p.1, p.2.1)).shape.right] p.2.2

abbrev LambdaRestTerm (σ : BipartiteShape) :=
  {p : LambdaOutputChoice σ // (p.1 ≠ none ∨ p.2.1 ≠ none) ∧ lambdaOutputValid σ p}

def lambdaRestPattern (σ : BipartiteShape) (p : LambdaRestTerm σ) : ATPattern (zLead σ) :=
  lambdaATPattern (zLead σ) (some 0, p.val.1, p.val.2.1)

noncomputable def lambdaRestShape (σ : BipartiteShape) (p : LambdaRestTerm σ) : BipartiteShape :=
  atShape (zLead σ) (lambdaRestPattern σ p) 1 p.val.2.2

noncomputable def lambdaRestCoefficient (σ : BipartiteShape) (d m : ℕ)
    (p : LambdaRestTerm σ) : ℝ :=
  lambdaTermCoeff (zLead σ) d m (some 0, p.val.1, p.val.2.1) p.val.2.2

theorem lambdaRestShape_eq_termShape (σ : BipartiteShape) (p : LambdaRestTerm σ) :
    lambdaRestShape σ p = lambdaTermShape (zLead σ)
      (some 0, p.val.1, p.val.2.1) p.val.2.2 :=
  (lambdaTermShape_eq_atShape _ _ _).symm

theorem lambdaRestRaw_boundaryParity (σ : BipartiteShape) (hrow : EvenRows σ)
    (hcol : BoundaryColumns σ σ.left σ.right) (p : LambdaRestTerm σ) :
    EvenRows (atRaw (zLead σ) (lambdaRestPattern σ p) 1 p.val.2.2) ∧
    BoundaryColumns (atRaw (zLead σ) (lambdaRestPattern σ p) 1 p.val.2.2)
      (atRaw (zLead σ) (lambdaRestPattern σ p) 1 p.val.2.2).left
      (atRaw (zLead σ) (lambdaRestPattern σ p) 1 p.val.2.2).right := by
  apply boundaryParity_setRow_h2_two (atDecorated (zLead σ) (lambdaRestPattern σ p)).shape
    (atDecorated (zLead σ) (lambdaRestPattern σ p)).sq
    (atDecorated (zLead σ) (lambdaRestPattern σ p)).target
    (atDec (zLead σ) (lambdaRestPattern σ p)) 1 p.val.2.2
    (atDecorated_evenRows _ (zLead_evenRows σ hrow) _)
    (atDecorated_evenColumns _ (zLead_columnParity σ hcol) _)
  · change (1 : Fin 3).val ≤ (decorated (zLead σ) (some 0, p.val.1, p.val.2.1)).shape.index
      (decorated (zLead σ) (some 0, p.val.1, p.val.2.1)).sq
      (atSourceCircle (zLead σ) (some 0, p.val.1, p.val.2.1))
    rw [lambdaZLead_target_index]
    decide
  · simpa only [lambdaRestPattern, lambdaATPattern, atDecorated, atDec, h2Row_one] using
      p.property.2.2

theorem lambdaRestShape_admissible (σ : BipartiteShape) (hrow : EvenRows σ)
    (hcol : BoundaryColumns σ σ.left σ.right) (p : LambdaRestTerm σ) :
    GeometricWord.Admissible (lambdaRestShape σ p) := by
  obtain ⟨hr, hc⟩ := lambdaRestRaw_boundaryParity σ hrow hcol p
  exact admissible_prune_of_boundaryParity _ hr hc p.property.2.1

theorem lambdaRestShape_boundaryParity (σ : BipartiteShape) (hrow : EvenRows σ)
    (hcol : BoundaryColumns σ σ.left σ.right) (p : LambdaRestTerm σ) :
    EvenRows (lambdaRestShape σ p) ∧
      BoundaryColumns (lambdaRestShape σ p) (lambdaRestShape σ p).left
        (lambdaRestShape σ p).right := by
  obtain ⟨hr, hc⟩ := lambdaRestRaw_boundaryParity σ hrow hcol p
  exact ⟨hr.prune, hc.prune⟩

theorem lambdaRestShape_left_ne_right (σ : BipartiteShape) (p : LambdaRestTerm σ) :
    (lambdaRestShape σ p).left ≠ (lambdaRestShape σ p).right := by
  intro h
  change (atRaw (zLead σ) (lambdaRestPattern σ p) 1 p.val.2.2).prune.left =
    (atRaw (zLead σ) (lambdaRestPattern σ p) 1 p.val.2.2).prune.right at h
  have hh := congrArg
    ((atRaw (zLead σ) (lambdaRestPattern σ p) 1 p.val.2.2).keptCircles.orderEmbOfFin rfl) h
  rw [orderEmbOfFin_keptCircles_prune_left, orderEmbOfFin_keptCircles_prune_right] at hh
  exact p.property.2.1 hh

noncomputable def lambdaRestTraversal (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (T : Traversal σ) (p : LambdaRestTerm σ) : Traversal (lambdaRestShape σ p) :=
  atTraversal (zLead σ) (zLeadTraversal σ hσ T) (lambdaRestPattern σ p) 1 p.val.2.2

theorem lambdaRestTraversal_roots_card_le (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (T : Traversal σ) (p : LambdaRestTerm σ) :
    (lambdaRestTraversal σ hσ T p).roots.card ≤ T.roots.card + 14 := by
  have h1 := atTraversal_roots_card_le (zLead σ) (zLeadTraversal σ hσ T)
    (lambdaRestPattern σ p) 1 p.val.2.2
  have h2 := zLeadTraversal_roots_card_le σ hσ T
  change (atTraversal _ _ _ _ _).roots.card ≤ _
  omega

noncomputable def lambdaRestWeights {σ : BipartiteShape} (hσ : GeometricWord.Admissible σ)
    {T : Traversal σ} (W : BranchWeights T) {Δ ZΔ : ℕ}
    (hΔ : ∀ x, activeDegree σ x ≤ Δ) (hZ : ∀ x, activeDegree (zLead σ) x ≤ ZΔ)
    (p : LambdaRestTerm σ) : BranchWeights (lambdaRestTraversal σ hσ T p) :=
  atWeights (zLeadWeights hσ W hΔ) hZ (lambdaRestPattern σ p) 1 p.val.2.2

theorem lambdaRestWeights_factor_le {σ : BipartiteShape} (hσ : GeometricWord.Admissible σ)
    {T : Traversal σ} (W : BranchWeights T) {Δ ZΔ : ℕ}
    (hΔ : ∀ x, activeDegree σ x ≤ Δ) (hZ : ∀ x, activeDegree (zLead σ) x ≤ ZΔ)
    (p : LambdaRestTerm σ) :
    (lambdaRestWeights hσ W hΔ hZ p).factor ≤
      W.factor * (Δ + 3).factorial^4 * (ZΔ + 3).factorial^4 := by
  apply (atWeights_factor_le _ _ _ _ _).trans
  exact Nat.mul_le_mul_right _ (zLeadWeights_factor_le hσ W hΔ)

theorem lambdaRestCoefficient_mass_le (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hLR : σ.left ≠ σ.right) {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I)
    {d m : ℕ} {γ : ℝ} (hd : 2 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ)^2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (p : LambdaRestTerm σ) :
    |lambdaRestCoefficient σ d m p| * shapeWeight d γ (lambdaRestShape σ p) ≤
      ((2 * max I 2 + 4 : ℕ) : ℝ)^4 * (((max I 2 + 4).factorial : ℕ) : ℝ)^2 *
        Real.sqrt 2 * γ^(1 / 2 : ℝ) * shapeWeight d γ σ * (d : ℝ)⁻¹ := by
  rw [lambdaRestShape_eq_termShape]
  exact lambdaZLeadRestMass_le σ hσ hLR hI hd hm hγ0 hγ1 _ _ _ p.property.1

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `remainder_sum` -/

section

/-! Exact finite-family realization and cardinality of the lambda remainder.
Invalid and collapsed terms have zero coefficient before any norm estimate. -/

open Matrix
open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

theorem card_lambdaRestTerm_le (σ : BipartiteShape) :
    Fintype.card (LambdaRestTerm σ) ≤ 4 * ((zLead σ).circles + 1)^2 := by
  calc Fintype.card (LambdaRestTerm σ) ≤ Fintype.card (LambdaOutputChoice σ) :=
      Fintype.card_subtype_le _
    _ = _ := by simp [LambdaOutputChoice]; ring

theorem lambdaRemainder_eq_sum_rest (σ : BipartiteShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    lambdaRemainder (zLead σ) 0 v =
      ∑ p : LambdaRestTerm σ, lambdaRestCoefficient σ d m p •
        (lambdaRestShape σ p).matrix v := by
  let G : LambdaOutputChoice σ → Mat d := fun p =>
    lambdaTermCoeff (zLead σ) d m (some 0, p.1, p.2.1) p.2.2 •
      (lambdaTermShape (zLead σ) (some 0, p.1, p.2.1) p.2.2).matrix v
  have hsub : (∑ p : LambdaRestTerm σ, G p.val) =
      ∑ p : LambdaOutputChoice σ,
        if (p.1 ≠ none ∨ p.2.1 ≠ none) ∧ lambdaOutputValid σ p then G p else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun p : LambdaOutputChoice σ =>
      (p.1 ≠ none ∨ p.2.1 ≠ none) ∧ lambdaOutputValid σ p)
      (by intro p; simp) G).symm
  have hthin (p : LambdaOutputChoice σ) :
      (if (p.1 ≠ none ∨ p.2.1 ≠ none) ∧ lambdaOutputValid σ p then G p else 0) =
        if p.1 ≠ none ∨ p.2.1 ≠ none then G p else 0 := by
    by_cases hr : p.1 ≠ none ∨ p.2.1 ≠ none
    · by_cases hv : lambdaOutputValid σ p
      · simp only [hr, hv, and_self, ite_true]
      · have hz : lambdaTermCoeff (zLead σ) d m (some 0, p.1, p.2.1) p.2.2 = 0 := by
          by_contra hc
          exact hv (lambda_valid_of_coeff_ne_zero (zLead σ) _ _ hc)
        simp [hr, hv, G, hz]
    · simp [hr]
  symm
  simp only [lambdaRestCoefficient, lambdaRestShape_eq_termShape]
  change (∑ p : LambdaRestTerm σ, G p.val) = _
  rw [hsub]
  simp_rw [hthin]
  simp [G, lambdaRemainder, Fintype.sum_prod_type, Fintype.sum_option,
    Finset.sum_add_distrib, add_assoc]
  abel

end EllipsoidFitting.Graph.BetaInsertion

end
