import proof.lambda.term_mass
import proof.initial.pair_lambda_coordinates
import proof.initial.pair
import proof.beta.insertion_events
import proof.lambda.remainder
import proof.initial.pair_beta_d0_remainder_family

/-!
# Pair lambda

This module collects the following parts, each in its own section:

- `pair_lambda_family_geometry`: Geometry of the actual positive-depth lambda family. Its fresh root has weighted degree six. The original horizontal source is the only exponential branching cost; both local surgeries cost a fixed fa
- `pair_lambda_family`: The signed positive-depth lambda family includes the exact finite excluded coordinate coefficient. `T` counts mixed depths 1,...,T; depth zero stays separate.
- `pair_lambda_insertion_events`: D0 and trace-free insertion on the actual signed lambda weighted series. The isolated-output branches are handled by the pilot closure theorem; no admissibility certificate for those outputs is assume
- `pair_lambda_remainder_family`: The actual signed positive-depth mixed remainder, indexed by the valid old-output lambda terms. The exact finite source coefficient stays in the family; no term at mixed depth zero is included.
-/

/-! ## `pair_lambda_family_geometry` -/

section

/-! Geometry of the actual positive-depth lambda family. Its fresh root has
weighted degree six. The original horizontal source is the only exponential
branching cost; both local surgeries cost a fixed factorial factor. -/

open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  HorizontalSpaceSupport

abbrev initialLambdaStem (τ : FramedShape) (j : ℕ) : BipartiteShape :=
  lambdaLead (FramedShape.stem j τ).toShape

private theorem lambdaSource_rows {τ : FramedShape} (hτ : ProperHorizontalShape τ) (j : ℕ) :
    ∀ u, ∑ w, (FramedShape.stem j τ).toShape.index u w = 4 := by
  intro u
  exact FramedShape.stem_degreeFourRows j
    (InitialWrapHermite.degreeFourRows_of_horizontalShape hτ) u.val u.isLt

private theorem lambdaSource_columns {τ : FramedShape} (hτ : ProperHorizontalShape τ) (j : ℕ) :
    ∀ w, ∑ u, (FramedShape.stem j τ).toShape.index u w ≤ 2 := by
  intro w
  have hc := FramedShape.stem_regularColumns j
    (InitialRootedWick.horizontal_source_regularColumns hτ)
  have he : (∑ u, (FramedShape.stem j τ).toShape.index u w) =
      (FramedShape.stem j τ).column w.val := by
    apply Finset.sum_congr rfl
    intro u _
    exact (ite_eq_left
      (show u.val < (FramedShape.stem j τ).squares ∧
        w.val < (FramedShape.stem j τ).interior + 2 from ⟨u.isLt, w.isLt⟩)).symm
  rw [he, hc w.val]
  split_ifs <;> omega

private theorem zLead_columns_le_four (σ : BipartiteShape)
    (hc : ∀ w, ∑ u, σ.index u w ≤ 2) : ∀ w, ∑ u, (zLead σ).index u w ≤ 4 := by
  intro w
  refine Fin.cases ?_ (fun w => ?_) w
  · rw [zLead_column_sum_zero]; norm_num
  · rw [zLead_column_sum_succ]
    have h := hc w
    split_ifs <;> omega

theorem lambdaSource_zLead_degree {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) :
    ∀ x, activeDegree (zLead (FramedShape.stem j τ).toShape) x ≤ 4 := by
  rintro (u | w)
  · apply (activeDegree_inl_le _ u).trans
    refine Fin.cases (zLead_row_sum_zero _).le (fun u => ?_) u
    rw [zLead_row_sum_succ, lambdaSource_rows hτ j]
  · exact (activeDegree_inr_le _ w).trans
      (zLead_columns_le_four _ (lambdaSource_columns hτ j) w)

theorem initialLambdaStem_activeDegree_le {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) :
    ∀ x, activeDegree (initialLambdaStem τ j) x ≤ 6 := by
  rintro (u | w)
  · apply (activeDegree_inl_le _ u).trans
    rw [lambdaRaw_row_sum]
    have hr : (∑ w, (zLead (FramedShape.stem j τ).toShape).index u w) ≤ 4 := by
      refine Fin.cases (zLead_row_sum_zero _).le (fun u => ?_) u
      rw [zLead_row_sum_succ, lambdaSource_rows hτ j]
    split_ifs <;> omega
  · apply (activeDegree_inr_le _ w).trans
    refine Fin.cases ?_ (fun w => Fin.cases ?_ (fun w => ?_) w) w
    · change (∑ u : Fin ((FramedShape.stem j τ).toShape.squares + 1),
        if u = 0 then 1 else 0 : ℕ) ≤ 6
      simp
    · change (∑ u : Fin ((FramedShape.stem j τ).toShape.squares + 1),
        if u = 0 then 1 else 0 : ℕ) ≤ 6
      simp
    · exact (zLead_columns_le_four _ (lambdaSource_columns hτ j) w).trans (by omega)

theorem initialLambdaStem_metadata {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) :
    GeometricWord.Admissible (initialLambdaStem τ j) ∧
      (∀ x, activeDegree (initialLambdaStem τ j) x ≤ 6) ∧
      (∀ u w, (initialLambdaStem τ j).index u w ≤ 2) ∧
      (initialLambdaStem τ j).vertexCount = τ.toShape.vertexCount + 3 * j + 4 := by
  refine ⟨lambdaLead_admissible _ (FramedShape.admissible_stem j hτ.admissible),
    initialLambdaStem_activeDegree_le hτ j, ?_, ?_⟩
  · simpa only [max_self] using lambdaLead_index_le (FramedShape.stem j τ).toShape
      (fun u w => FramedShape.stem_boundedIndex j hτ.boundedIndex u.val w.val)
  · have hs := FramedShape.stem_vertexCount j τ
    change (FramedShape.stem j τ).toShape.squares + 1 +
      ((FramedShape.stem j τ).toShape.circles + 1 + 1 + 1) = _
    change (FramedShape.stem j τ).toShape.squares +
      (FramedShape.stem j τ).toShape.circles = _ at hs
    omega

/-- The D0 hypothesis is invariant under boundary-preserving graph isomorphism. -/
theorem noZeroableRow_of_iso {σ τ : BipartiteShape} (e : Iso σ τ)
    (hτ : ∀ (u : Fin τ.squares) (c : Fin τ.circles),
      (∀ w, w ≠ τ.left → w ≠ τ.right → w ≠ c → τ.index u w = 0) →
      Odd (τ.index u τ.left) → Odd (τ.index u τ.right) →
      6 ≤ ∑ w, τ.index u w) :
    ∀ (u : Fin σ.squares) (c : Fin σ.circles),
      (∀ w, w ≠ σ.left → w ≠ σ.right → w ≠ c → σ.index u w = 0) →
      Odd (σ.index u σ.left) → Odd (σ.index u σ.right) →
      6 ≤ ∑ w, σ.index u w := by
  intro u c hsupp hL hR
  have h := hτ (e.square u) (e.circle c) (by
    intro w hwL hwR hwc
    obtain ⟨w, rfl⟩ := e.circle.surjective w
    rw [e.edge]
    exact hsupp w (fun hh => hwL (hh ▸ e.left))
      (fun hh => hwR (hh ▸ e.right)) (fun hh => hwc (congrArg e.circle hh)))
    (by simpa only [← e.left, e.edge] using hL)
    (by simpa only [← e.right, e.edge] using hR)
  have he : (∑ w, σ.index u w) = ∑ w, τ.index (e.square u) w :=
    Fintype.sum_equiv e.circle _ _ (fun w => (e.edge u w).symm)
  rwa [he]

noncomputable def initialLambdaFrame (τ : FramedShape) (j : ℕ) : FramedShape :=
  (initialLambdaStem τ j).toFramed

noncomputable def initialLambdaFrameIso (τ : FramedShape) (j : ℕ) :
    Iso (initialLambdaFrame τ j).toShape (initialLambdaStem τ j) :=
  (initialLambdaStem τ j).toFramedIso (lambdaRaw_left_ne_right _ _)

theorem initialLambdaFrame_metadata {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) :
    GeometricWord.Admissible (initialLambdaFrame τ j).toShape ∧
      (∀ x, activeDegree (initialLambdaFrame τ j).toShape x ≤ 6) ∧
      (∀ u w, (initialLambdaFrame τ j).toShape.index u w ≤ 2) ∧
      (initialLambdaFrame τ j).toShape.vertexCount = τ.toShape.vertexCount + 3 * j + 4 := by
  obtain ⟨ha, hd, hi, hs⟩ := initialLambdaStem_metadata hτ j
  let e := initialLambdaFrameIso τ j
  refine ⟨e.symm.admissible ha, e.symm.activeDegree_le hd, e.symm.index_le hi, ?_⟩
  have hsq : (initialLambdaFrame τ j).toShape.squares = (initialLambdaStem τ j).squares := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e.square
  have hci : (initialLambdaFrame τ j).toShape.circles = (initialLambdaStem τ j).circles := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e.circle
  unfold BipartiteShape.vertexCount at hs ⊢
  rwa [hsq, hci]

theorem initialLambdaFrame_noZeroableRow (τ : FramedShape) (j : ℕ) :
    ∀ (u : Fin (initialLambdaFrame τ j).toShape.squares)
      (c : Fin (initialLambdaFrame τ j).toShape.circles),
      (∀ w, w ≠ (initialLambdaFrame τ j).toShape.left →
        w ≠ (initialLambdaFrame τ j).toShape.right → w ≠ c →
        (initialLambdaFrame τ j).toShape.index u w = 0) →
      Odd ((initialLambdaFrame τ j).toShape.index u (initialLambdaFrame τ j).toShape.left) →
      Odd ((initialLambdaFrame τ j).toShape.index u (initialLambdaFrame τ j).toShape.right) →
      6 ≤ ∑ w, (initialLambdaFrame τ j).toShape.index u w :=
  noZeroableRow_of_iso (initialLambdaFrameIso τ j)
    (lambdaRaw_noZeroableRow _ _ (zLead_row_sum_zero _).ge)

noncomputable def initialLambdaStemTraversal {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) : Traversal (initialLambdaStem τ j) :=
  lambdaLeadTraversal (FramedShape.stem j τ).toShape
    (FramedShape.admissible_stem j hτ.admissible) (stemTraversal τ hτ.traversal j)

noncomputable def initialLambdaStemWeights {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) : BranchWeights (initialLambdaStemTraversal hτ j) :=
  lambdaLeadWeights (FramedShape.admissible_stem j hτ.admissible) (hτ.stemWeights j)
    (horizontalStem_activeDegree_le hτ j) (lambdaSource_zLead_degree hτ j)

noncomputable def initialLambdaFrameTraversal {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) : Traversal (initialLambdaFrame τ j).toShape :=
  (initialLambdaStemTraversal hτ j).ofIso (initialLambdaFrameIso τ j).symm

noncomputable def initialLambdaFrameWeights {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) : BranchWeights (initialLambdaFrameTraversal hτ j) :=
  (initialLambdaStemWeights hτ j).ofIso (initialLambdaFrameIso τ j).symm

theorem initialLambdaFrameTraversal_roots_card_le {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) :
    (initialLambdaFrameTraversal hτ j).roots.card ≤ 15 := by
  apply (Traversal.ofIso_roots_card_le _ _).trans
  apply (lambdaLeadTraversal_roots_card_le (FramedShape.stem j τ).toShape
    (FramedShape.admissible_stem j hτ.admissible) (stemTraversal τ hτ.traversal j)).trans
  have h := stemTraversal_roots_card_le τ hτ.traversal j
  rw [hτ.traversal_roots_card] at h
  omega

def initialLambdaBranchConstant : ℕ := 12^2 * (Nat.factorial 7)^8

theorem initialLambdaFrameWeights_factor_le {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) :
    (initialLambdaFrameWeights hτ j).factor ≤
      initialLambdaBranchConstant * 12^τ.toShape.vertexCount := by
  apply (BranchWeights.factor_ofIso_le _ _).trans
  calc
    (initialLambdaStemWeights hτ j).factor ≤
        (hτ.stemWeights j).factor * (Nat.factorial 7)^4 * (Nat.factorial 7)^4 :=
      lambdaLeadWeights_factor_le (FramedShape.admissible_stem j hτ.admissible)
        (hτ.stemWeights j) (horizontalStem_activeDegree_le hτ j) (lambdaSource_zLead_degree hτ j)
    _ ≤ 12^(τ.toShape.vertexCount + 2) * (Nat.factorial 7)^4 * (Nat.factorial 7)^4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hτ.stemWeights_factor_le j))
    _ = _ := by unfold initialLambdaBranchConstant; rw [pow_add]; ring

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_lambda_family` -/

section

/-! The signed positive-depth lambda family includes the exact finite excluded
coordinate coefficient. `T` counts mixed depths 1,...,T; depth zero stays separate. -/

open Matrix
open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof JacobiKernel

variable {d m : ℕ}

theorem lambdaRaw_matrix_isSymm (σ : BipartiteShape) (u : Fin σ.squares)
    (v : Fin m → Fin d → ℝ) : ((lambdaRaw σ u).matrix v).IsSymm := by
  apply matrix_isSymm_of_index_left_eq
  intro s
  rfl

theorem initialLambdaFrame_matrix (τ : FramedShape) (j : ℕ)
    (v : Fin m → Fin d → ℝ) :
    (initialLambdaFrame τ j).toShape.matrix v = (initialLambdaStem τ j).matrix v :=
  (initialLambdaFrameIso τ j).matrix_eq v

theorem initialLambdaFrame_framedWrap_zero (τ : FramedShape) (j : ℕ)
    (v : Fin m → Fin d → ℝ) :
    framedWrap v (initialLambdaFrame τ j) 0 = (initialLambdaStem τ j).matrix v := by
  rw [framedWrap, initialLambdaFrame_matrix, (lambdaRaw_matrix_isSymm _ _ v).eq]
  module

abbrev InitialLambdaIndex (H : FramedCombination) (T : ℕ) :=
  Fin T × {τ // τ ∈ H.support}

noncomputable def initialLambdaFamilyFrame (H : FramedCombination) (T : ℕ)
    (p : InitialLambdaIndex H T) : FramedShape := initialLambdaFrame p.2.val p.1.val

noncomputable def initialLambdaFamilyCoefficient (H : FramedCombination) (T d : ℕ)
    (p : InitialLambdaIndex H T) : ℝ :=
  (-1 : ℝ)^(p.1.val + 1) * H p.2.val *
    initialLambdaCoefficient (FramedShape.stem p.1.val p.2.val) d

noncomputable def initialLambdaFamilyFactor (H : FramedCombination) (T : ℕ)
    (p : InitialLambdaIndex H T) : ℝ := (12 : ℝ)^p.2.val.toShape.vertexCount

noncomputable def initialLambdaFamilySequence (H : FramedCombination) (T d : ℕ)
    (v : Fin m → Fin d → ℝ) : ℕ → Mat d :=
  familyWrap v (initialLambdaFamilyFrame H T) (initialLambdaFamilyCoefficient H T d)

noncomputable def initialLambdaFamilyTraversal (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialLambdaIndex H T) :
    Traversal (initialLambdaFamilyFrame H T p).toShape :=
  initialLambdaFrameTraversal (hH p.2.val p.2.property) p.1.val

noncomputable def initialLambdaFamilyWeights (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialLambdaIndex H T) :
    BranchWeights (initialLambdaFamilyTraversal H hH T p) :=
  initialLambdaFrameWeights (hH p.2.val p.2.property) p.1.val

theorem initialLambdaFamilySequence_zero (H : FramedCombination) (T : ℕ)
    (v : Fin m → Fin d → ℝ) :
    initialLambdaFamilySequence H T d v 0 =
      ∑ j ∈ Finset.range T, (-1 : ℝ)^(j + 1) •
        (∑ τ ∈ H.support, (H τ * initialLambdaCoefficient (FramedShape.stem j τ) d) •
          (initialLambdaStem τ j).matrix v) := by
  simp only [initialLambdaFamilySequence, familyWrap, Fintype.sum_prod_type,
    initialLambdaFamilyFrame, initialLambdaFrame_framedWrap_zero, initialLambdaFamilyCoefficient]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_subtype H.support (fun _ => Iff.rfl)
    (fun τ => ((-1 : ℝ)^(j.val + 1) * H τ *
      initialLambdaCoefficient (FramedShape.stem j.val τ) d) • (initialLambdaStem τ j.val).matrix v)]
  apply Finset.sum_congr rfl
  intro τ _
  congr 1
  ring

@[simp] theorem initialLambdaFamilySequence_zero_source (T d : ℕ)
    (v : Fin m → Fin d → ℝ) (k : ℕ) : initialLambdaFamilySequence 0 T d v k = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  have hp := p.2.property
  simp only [Finsupp.support_zero, Finset.notMem_empty] at hp

noncomputable def initialLambdaRemainderField (H : FramedCombination) (T : ℕ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ j ∈ Finset.range T, (-1 : ℝ)^(j + 1) •
    (∑ τ ∈ H.support, (H τ * initialLambdaCoefficient (FramedShape.stem j τ) d) •
      lambdaRemainder (zLead (FramedShape.stem j τ).toShape) 0 v)

/-- Exact separation of the positive-depth mixed field; natural subtraction in
`initialLambdaCoefficient` is kept even when the coordinate pool is empty. -/
theorem initialMixed_positive_eq_lambda_add_remainder (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ)
    (v : Fin m → Fin d → ℝ) :
    (∑ j ∈ Finset.range T, (-1 : ℝ)^(j + 1) • initialMixedStemField H v (j + 1)) =
      initialLambdaFamilySequence H T d v 0 + initialLambdaRemainderField H T v := by
  rw [initialLambdaFamilySequence_zero]
  unfold initialLambdaRemainderField
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [initialMixedStemField_succ_eq_rootedLift, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [rootedLift_eq_leading_add_remainder _ _
    (zLead_admissible _ (FramedShape.admissible_stem j (hH τ hτ).admissible)), smul_add]

theorem initialLambdaCoefficient_nonneg (τ : FramedShape) (d : ℕ) :
    0 ≤ initialLambdaCoefficient τ d := by unfold initialLambdaCoefficient; positivity

theorem initialLambdaCoefficient_le_two (τ : FramedShape) (hd : 0 < (d : ℝ)) :
    initialLambdaCoefficient τ d ≤ 2 := by
  rw [initialLambdaCoefficient, div_le_iff₀ hd]
  have hn : ((d - (τ.interior + 2) - 1 : ℕ) : ℝ) ≤ d := by
    exact_mod_cast (show d - (τ.interior + 2) - 1 ≤ d by omega)
  linarith

theorem initialLambdaFamilyCoefficient_abs_le (H : FramedCombination) (T : ℕ)
    (hd : 0 < (d : ℝ)) (p : InitialLambdaIndex H T) :
    |initialLambdaFamilyCoefficient H T d p| ≤ 2 * |H p.2.val| := by
  simp only [initialLambdaFamilyCoefficient, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (initialLambdaCoefficient_nonneg _ _)]
  calc _ ≤ |H p.2.val| * 2 :=
      mul_le_mul_of_nonneg_left (initialLambdaCoefficient_le_two _ hd) (abs_nonneg _)
    _ = _ := mul_comm _ _

theorem initialLambdaFrame_weighted_mass_le {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    {Dv : ℕ} (hsize : τ.toShape.vertexCount ≤ Dv) (j : ℕ) {γ : ℝ}
    (hd : 0 < (d : ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    shapeWeight d γ (initialLambdaFrame τ j).toShape * (12 : ℝ)^τ.toShape.vertexCount ≤
      2 * 16^Dv * (d : ℝ)^(-(1 / 2 : ℝ)) := by
  rw [(initialLambdaFrameIso τ j).shapeWeight_eq d γ,
    lambdaLead_shapeWeight _ (FramedShape.boundary_distinct _) hd hγ0,
    FramedShape.shapeWeight_stem d j hγ0 τ]
  have hp : γ ^ ((j : ℝ) / 2) ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (by positivity)
  have hg : γ ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (by norm_num)
  have hs := horizontal_shapeWeight_mul_twelve_le (d := d) hτ hsize hγ0.le hγ1
  have hsq : Real.sqrt 2 ≤ 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  calc
    _ = (Real.sqrt 2 * γ ^ (1 / 2 : ℝ) * γ ^ ((j : ℝ) / 2)) *
        (shapeWeight d γ τ.toShape * (12 : ℝ)^τ.toShape.vertexCount) *
          (d : ℝ)^(-(1 / 2 : ℝ)) := by ring
    _ ≤ (2 * 1 * 1) * 16^Dv * (d : ℝ)^(-(1 / 2 : ℝ)) := by
      gcongr
      exact mul_nonneg (shapeWeight_nonneg d hγ0.le _) (by positivity)
    _ = _ := by ring

theorem initialLambdaFamily_mass_le (H : FramedCombination) (Dv T : ℕ) (A : ℝ)
    (hH : HorizontalBudget H Dv A) (_hA : 0 ≤ A) {γ : ℝ}
    (hd : 0 < (d : ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ p : InitialLambdaIndex H T, |initialLambdaFamilyCoefficient H T d p| *
      (shapeWeight d γ (initialLambdaFamilyFrame H T p).toShape * initialLambdaFamilyFactor H T p)) ≤
      (A * 16^Dv * (Dv + T + 3 : ℝ)^3) * (4 * (d : ℝ)^(-(1 / 2 : ℝ))) := by
  let B : ℝ := 2 * 16^Dv * (d : ℝ)^(-(1 / 2 : ℝ))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : (∑ τ : {τ // τ ∈ H.support}, |H τ.val|) ≤ A := by
    rw [← Finset.sum_subtype H.support (fun _ => Iff.rfl) (fun τ => |H τ|)]
    exact hH.2.2
  have hper (j : Fin T) (τ : {τ // τ ∈ H.support}) :
      |initialLambdaFamilyCoefficient H T d (j, τ)| *
        (shapeWeight d γ (initialLambdaFamilyFrame H T (j, τ)).toShape *
          initialLambdaFamilyFactor H T (j, τ)) ≤ (2 * |H τ.val|) * B := by
    exact mul_le_mul (initialLambdaFamilyCoefficient_abs_le H T hd (j, τ))
      (initialLambdaFrame_weighted_mass_le (horizontalSpace_support hH.1 τ.val τ.property)
        (hH.2.1 τ.val τ.property) j.val hd hγ0 hγ1)
      (mul_nonneg (shapeWeight_nonneg d hγ0.le _) (by dsimp [initialLambdaFamilyFactor]; positivity))
      (by positivity)
  have hT : (T : ℝ) ≤ (Dv + T + 3 : ℝ)^3 := by
    have h1 : (1 : ℝ) ≤ Dv + T + 3 := by
      linarith only [Nat.cast_nonneg Dv (α := ℝ), Nat.cast_nonneg T (α := ℝ)]
    have hp : (Dv + T + 3 : ℝ) ≤ (Dv + T + 3 : ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 3)
    exact (by linarith [Nat.cast_nonneg Dv (α := ℝ)] : (T : ℝ) ≤ Dv + T + 3).trans hp
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ j : Fin T, ∑ τ : {τ // τ ∈ H.support}, (2 * |H τ.val|) * B :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun τ _ => hper j τ
    _ = (T : ℝ) * ((∑ τ : {τ // τ ∈ H.support}, |H τ.val|) * (2 * B)) := by
      simp only [mul_assoc, mul_left_comm (2 : ℝ), ← Finset.sum_mul]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ (Dv + T + 3 : ℝ)^3 * (A * (2 * B)) :=
      mul_le_mul hT (mul_le_mul_of_nonneg_right hL (by positivity))
        (by positivity) (by positivity)
    _ = _ := by dsimp [B]; ring

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_lambda_insertion_events` -/

section

/-! D0 and trace-free insertion on the actual signed lambda weighted series.
The isolated-output branches are handled by the pilot closure theorem; no
admissibility certificate for those outputs is assumed. -/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof JacobiKernel

variable {d m : ℕ}

/-- A source-uniform D0 event, with the exact positive-depth lambda coefficient.
Both caps are uniform up to a fixed logarithmic multiple. -/
theorem eventually_initialLambda_insertion_frob_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ)^2 = γ / 2 →
      1 / 4 ≤ γ → γ ≤ 3 / 4 → ∀ (H : FramedCombination) (Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → (Dv : ℝ) ≤ Real.log d →
      ∀ T K : ℕ, (T : ℝ) ≤ κ * Real.log d → (K : ℝ) ≤ κ * Real.log d →
      gaussianSample d m {v | ¬(
        ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ constraintMap v
          (weightedSeries (initialLambdaFamilySequence H T d v) K)) ⬝ᵥ
        ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ constraintMap v
          (weightedSeries (initialLambdaFamilySequence H T d v) K)) ≤
        (3 * (A * 16^Dv * (Dv + T + 3 : ℝ)^3) * (d : ℝ)^(-(15 / 32) : ℝ))^2)} ≤
        ENNReal.ofReal (3 * (d : ℝ)^(-5 : ℝ)) := by
  let M : ℝ := 4 * (|κ| + 1)^2
  let F : ℝ := ((initialLambdaBranchConstant * (Nat.factorial 7)^2 : ℕ) : ℝ)
  filter_upwards [eventually_closure_frob_failure_le 7 2 15 2 (1 + 6 * κ) 4 M F,
    Filter.eventually_ge_atTop 1] with d hev hd1
  intro m γ hcal hγ hγ1 H Dv A hH hDv T K hT hK
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 ≤ Real.log d := Real.log_nonneg hdR
  have hγ0 : 0 < γ := by linarith
  by_cases hAz : A = 0
  · have hHz : H = 0 := VerticalLongFiniteCoefficients.eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    subst hHz
    refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    intro v hv
    apply hv
    simp only [weightedSeries, initialLambdaFamilySequence_zero_source,
      smul_zero, Finset.sum_const_zero, map_zero, Matrix.mulVec_zero, dotProduct_zero]
    positivity
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  let S : ℝ := A * 16^Dv * (Dv + T + 3 : ℝ)^3
  have hS : 0 < S := by dsimp [S]; positivity
  let hp : ∀ τ ∈ H.support, ProperHorizontalShape τ := horizontalSpace_support hH.1
  have hm (p : InitialLambdaIndex H T) := initialLambdaFrame_metadata (hp p.2.val p.2.property) p.1.val
  have hf0 (p : InitialLambdaIndex H T) : 0 ≤ initialLambdaFamilyFactor H T p := by
    unfold initialLambdaFamilyFactor; positivity
  have hsz (x : Fin (K + 1) × InitialLambdaIndex H T) :
      (((FramedShape.stem x.1.val (initialLambdaFamilyFrame H T x.2)).toShape.squares +
        (FramedShape.stem x.1.val (initialLambdaFamilyFrame H T x.2)).toShape.circles : ℕ) : ℝ) ≤
          (1 + 6 * κ) * Real.log d + 4 := by
    rw [← BipartiteShape.vertexCount, FramedShape.stem_vertexCount]
    have hs := (hm x.2).2.2.2
    have hτ := hH.2.1 x.2.2.val x.2.2.property
    have hk : x.1.val ≤ K := Nat.lt_succ_iff.mp x.1.isLt
    have hj : x.2.1.val ≤ T := x.2.1.isLt.le
    have hn : (initialLambdaFamilyFrame H T x.2).toShape.vertexCount + 3 * x.1.val ≤
        Dv + 3 * T + 4 + 3 * K := by dsimp [initialLambdaFamilyFrame]; omega
    have hr : (((initialLambdaFamilyFrame H T x.2).toShape.vertexCount + 3 * x.1.val : ℕ) : ℝ) ≤
        (Dv : ℝ) + 3 * T + 4 + 3 * K := by exact_mod_cast hn
    nlinarith only [hr, hDv, hT, hK]
  have hfac (x : Fin (K + 1) × InitialLambdaIndex H T) :
      (((initialLambdaFamilyWeights H hp T x.2).stem (hm x.2).2.1 x.1.val).factor : ℝ) ≤
        F * initialLambdaFamilyFactor H T x.2 := by
    have ho := BranchWeights.factor_stem_le (initialLambdaFamilyWeights H hp T x.2)
      (hm x.2).2.1 x.1.val
    have hw := initialLambdaFrameWeights_factor_le (hp x.2.2.val x.2.2.property) x.2.1.val
    have hn : ((initialLambdaFamilyWeights H hp T x.2).stem (hm x.2).2.1 x.1.val).factor ≤
        (initialLambdaBranchConstant * 12^x.2.2.val.toShape.vertexCount) * (Nat.factorial 7)^2 :=
      ho.trans (Nat.mul_le_mul_right _ hw)
    have hr : (((initialLambdaFamilyWeights H hp T x.2).stem (hm x.2).2.1 x.1.val).factor : ℝ) ≤
        (((initialLambdaBranchConstant * 12^x.2.2.val.toShape.vertexCount) *
          (Nat.factorial 7)^2 : ℕ) : ℝ) := by exact_mod_cast hn
    convert hr using 1; 
      simp only [F, initialLambdaFamilyFactor, Nat.cast_mul, Nat.cast_pow]; ring
  have hsw (k : ℕ) (τ : FramedShape) :
      shapeWeight d γ (FramedShape.stem k τ).toShape ≤ shapeWeight d γ τ.toShape := by
    rw [FramedShape.shapeWeight_stem d k hγ0 τ]
    exact mul_le_of_le_one_left (shapeWeight_nonneg d hγ0.le τ.toShape)
      (Real.rpow_le_one hγ0.le (by linarith) (by positivity))
  have hcoef (x : Fin (K + 1) × InitialLambdaIndex H T) :
      |((x.1.val : ℝ) + 1) * (-1 : ℝ)^x.1.val * initialLambdaFamilyCoefficient H T d x.2| =
        ((x.1.val : ℝ) + 1) * |initialLambdaFamilyCoefficient H T d x.2| := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (by positivity)]
  have hK1 : ((K : ℝ) + 1) * ((K : ℝ) + 1) ≤ (|κ| + 1)^2 * (Real.log d + 1)^2 := by
    have h1 : (K : ℝ) + 1 ≤ (|κ| + 1) * (Real.log d + 1) := by
      have h2 := mul_le_mul_of_nonneg_right (le_abs_self κ) hlog
      nlinarith [abs_nonneg κ]
    have h0 : 0 ≤ (K : ℝ) + 1 := by positivity
    calc _ ≤ ((|κ| + 1) * (Real.log d + 1)) * ((|κ| + 1) * (Real.log d + 1)) :=
        mul_le_mul h1 h1 h0 (h0.trans h1)
      _ = _ := by ring
  have hmass := initialLambdaFamily_mass_le H Dv T A hH hA hd0 hγ0 (by linarith)
  have hwmass : ∑ x : Fin (K + 1) × InitialLambdaIndex H T,
      |((x.1.val : ℝ) + 1) * (-1 : ℝ)^x.1.val * initialLambdaFamilyCoefficient H T d x.2| *
        (shapeWeight d γ (FramedShape.stem x.1.val (initialLambdaFamilyFrame H T x.2)).toShape *
          initialLambdaFamilyFactor H T x.2) ≤
      S * (M * (Real.log d + 1)^2 * (d : ℝ)^(-(1 / 2 : ℝ))) := by
    calc
      _ ≤ ∑ x : Fin (K + 1) × InitialLambdaIndex H T, ((K : ℝ) + 1) *
          (|initialLambdaFamilyCoefficient H T d x.2| *
            (shapeWeight d γ (initialLambdaFamilyFrame H T x.2).toShape *
              initialLambdaFamilyFactor H T x.2)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [hcoef]
        have hk : (x.1.val : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp x.1.isLt
        calc _ ≤ ((x.1.val : ℝ) + 1) * |initialLambdaFamilyCoefficient H T d x.2| *
            (shapeWeight d γ (initialLambdaFamilyFrame H T x.2).toShape *
              initialLambdaFamilyFactor H T x.2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hsw _ _) (hf0 _)) (by positivity)
          _ ≤ ((K : ℝ) + 1) * |initialLambdaFamilyCoefficient H T d x.2| *
            (shapeWeight d γ (initialLambdaFamilyFrame H T x.2).toShape *
              initialLambdaFamilyFactor H T x.2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
              (mul_nonneg (shapeWeight_nonneg d hγ0.le _) (hf0 _))
          _ = _ := by ring
      _ = ((K : ℝ) + 1) * ((K : ℝ) + 1) * ∑ p : InitialLambdaIndex H T,
          |initialLambdaFamilyCoefficient H T d p| *
            (shapeWeight d γ (initialLambdaFamilyFrame H T p).toShape * initialLambdaFamilyFactor H T p) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        push_cast
        ring
      _ ≤ ((K : ℝ) + 1) * ((K : ℝ) + 1) *
          (S * (4 * (d : ℝ)^(-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ (|κ| + 1)^2 * (Real.log d + 1)^2 * (S * (4 * (d : ℝ)^(-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ = _ := by dsimp [M]; ring
  have hsplit (v : Fin m → Fin d → ℝ) :
      constraintMap v (weightedSeries (initialLambdaFamilySequence H T d v) K) =
      constraintMap v (∑ x : Fin (K + 1) × InitialLambdaIndex H T,
        (((x.1.val : ℝ) + 1) * (-1 : ℝ)^x.1.val * initialLambdaFamilyCoefficient H T d x.2) •
          (FramedShape.stem x.1.val (initialLambdaFamilyFrame H T x.2)).toShape.matrix v) := by
    simp only [initialLambdaFamilySequence, weightedSeries, familyWrap, map_sum, map_smul,
      constraintMap_framedWrap, Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
    rw [Finset.sum_range]
  have key := hev m γ hcal hγ hγ1
    (ι := Fin (K + 1) × InitialLambdaIndex H T) (κ := PEmpty)
    (fun x => (FramedShape.stem x.1.val (initialLambdaFamilyFrame H T x.2)).toShape)
    (fun x => stemTraversal (initialLambdaFamilyFrame H T x.2)
      (initialLambdaFamilyTraversal H hp T x.2) x.1.val)
    (fun x => (initialLambdaFamilyWeights H hp T x.2).stem (hm x.2).2.1 x.1.val)
    (fun x => ((x.1.val : ℝ) + 1) * (-1 : ℝ)^x.1.val * initialLambdaFamilyCoefficient H T d x.2)
    (fun x => initialLambdaFamilyFactor H T x.2)
    (fun x : PEmpty => nomatch x) (fun x : PEmpty => nomatch x)
    (fun x : PEmpty => nomatch x) (fun x : PEmpty => nomatch x) (fun x : PEmpty => nomatch x)
    S hS (fun x => FramedShape.admissible_stem _ (hm x.2).1)
    (fun x => FramedShape.boundary_distinct _)
    (by
      rintro ⟨⟨_ | k, hk⟩, p⟩ u c hsupp hL hR
      · exact initialLambdaFrame_noZeroableRow p.2.val p.1.val u c hsupp hL hR
      · exact stem_succ_row_sum_ge_six (initialLambdaFamilyFrame H T p) k u c hsupp hL)
    (fun x : PEmpty => nomatch x) (fun x : PEmpty => nomatch x) (fun x : PEmpty => nomatch x)
    (fun x => FramedShape.activeDegree_stem_le _ _ (hm x.2).2.1)
    (fun x : PEmpty => nomatch x)
    (fun x => FramedShape.index_stem_le _ _ (hm x.2).2.2.1)
    (fun x : PEmpty => nomatch x) hsz (fun x : PEmpty => nomatch x)
    hfac (fun x : PEmpty => nomatch x)
    (fun x => (stemTraversal_roots_card_le _ _ _).trans
      (initialLambdaFrameTraversal_roots_card_le (hp x.2.2.val x.2.2.property) x.2.1.val))
    (fun x : PEmpty => nomatch x) (fun x => hf0 x.2) (fun x : PEmpty => nomatch x)
    hwmass (by simp only [Finset.univ_eq_empty, Finset.sum_empty]; dsimp [M]; positivity)
  simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← hsplit] using key

/-- N3's weighted static input, after the trace-free insertion. -/
theorem eventually_initialLambda_traceFreeInsertion_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ)^2 = γ / 2 →
      1 / 4 ≤ γ → γ ≤ 3 / 4 → ∀ (H : FramedCombination) (Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → (Dv : ℝ) ≤ Real.log d →
      ∀ T K : ℕ, (T : ℝ) ≤ κ * Real.log d → (K : ℝ) ≤ κ * Real.log d →
      gaussianSample d m {v |
        QFBound (CompressedLiftGram.offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧ ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬frobInner (traceFreeInsertion v (weightedSeries (initialLambdaFamilySequence H T d v) K))
          (traceFreeInsertion v (weightedSeries (initialLambdaFamilySequence H T d v) K)) ≤
          (9 * (A * 16^Dv * (Dv + T + 3 : ℝ)^3) * (d : ℝ)^(-(15 / 32) : ℝ))^2} ≤
        ENNReal.ofReal (3 * (d : ℝ)^(-5 : ℝ)) := by
  filter_upwards [eventually_initialLambda_insertion_frob_failure_le κ] with d hev
  intro m γ hcal hγ hγ1 H Dv A hH hDv T K hT hK
  refine (measure_mono ?_).trans (hev m γ hcal hγ hγ1 H Dv A hH hDv T K hT hK)
  rintro v ⟨hG, hH2, hbad⟩ hz
  apply hbad
  have h := (frobInner_traceFreeInsertion_le v hγ hγ1 hG hH2 _).trans
    (mul_le_mul_of_nonneg_left hz (by norm_num))
  apply h.trans
  nlinarith [sq_nonneg ((A * 16^Dv * (Dv + T + 3 : ℝ)^3) * (d : ℝ)^(-(15 / 32) : ℝ))]

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_lambda_remainder_family` -/

section

/-! The actual signed positive-depth mixed remainder, indexed by the valid
old-output lambda terms. The exact finite source coefficient stays in the
family; no term at mixed depth zero is included. -/

open Matrix
open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof CompressedLiftGram

variable {d m : ℕ}

abbrev InitialLambdaRemainderIndex (H : FramedCombination) (T : ℕ) :=
  Σ p : InitialLambdaIndex H T,
    LambdaRestTerm (FramedShape.stem p.1.val p.2.val).toShape

noncomputable def initialLambdaRemainderShape (H : FramedCombination) (T : ℕ)
    (p : InitialLambdaRemainderIndex H T) : BipartiteShape :=
  lambdaRestShape (FramedShape.stem p.1.1.val p.1.2.val).toShape p.2

noncomputable def initialLambdaRemainderCoefficient (H : FramedCombination) (T d m : ℕ)
    (p : InitialLambdaRemainderIndex H T) : ℝ :=
  initialLambdaFamilyCoefficient H T d p.1 *
    lambdaRestCoefficient (FramedShape.stem p.1.1.val p.1.2.val).toShape d m p.2

theorem initialLambdaRemainderShape_admissible (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ)
    (p : InitialLambdaRemainderIndex H T) : GeometricWord.Admissible (initialLambdaRemainderShape H T p) := by
  obtain ⟨hr, hc⟩ := GeometricWord.ProperHorizontalShape.boundaryParity
    (hH p.1.2.val p.1.2.property)
  obtain ⟨hrj, hcj⟩ := boundaryParity_stem p.1.2.val hr hc p.1.1.val
  exact lambdaRestShape_admissible _ hrj hcj p.2

theorem initialLambdaRemainderShape_metadata (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ)
    (p : InitialLambdaRemainderIndex H T) :
    (∀ x, activeDegree (initialLambdaRemainderShape H T p) x ≤ 7) ∧
      (∀ s c, (initialLambdaRemainderShape H T p).index s c ≤ 6) ∧
      (initialLambdaRemainderShape H T p).vertexCount ≤
        p.1.2.val.toShape.vertexCount + 3*T + 6 := by
  have hτ := hH p.1.2.val p.1.2.property
  refine ⟨atShape_activeDegree_le _ (lambdaSource_zLead_degree hτ p.1.1.val) _ _ _,
    atShape_index_le_unconditional _ (initialZLeadStem_index_le hτ p.1.1.val) _ _ _, ?_⟩
  have hs := atShape_size_le (zLead (FramedShape.stem p.1.1.val p.1.2.val).toShape)
    (lambdaRestPattern _ p.2) 1 p.2.val.2.2
  have hz := initialZLeadStem_vertexCount p.1.2.val p.1.1.val
  have hj := p.1.1.isLt
  change (atShape _ _ _ _).squares + (atShape _ _ _ _).circles ≤ _
  refine hs.trans ?_
  change (zLead (FramedShape.stem p.1.1.val p.1.2.val).toShape).vertexCount + 4 ≤ _
  rw [hz]
  omega

noncomputable def initialLambdaRemainderTraversal (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ)
    (p : InitialLambdaRemainderIndex H T) : Traversal (initialLambdaRemainderShape H T p) :=
  lambdaRestTraversal _ (FramedShape.admissible_stem _ (hH p.1.2.val p.1.2.property).admissible)
    (stemTraversal p.1.2.val (hH p.1.2.val p.1.2.property).traversal p.1.1.val) p.2

theorem initialLambdaRemainderTraversal_roots_card_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ)
    (p : InitialLambdaRemainderIndex H T) :
    (initialLambdaRemainderTraversal H hH T p).roots.card ≤ 15 := by
  have hτ := hH p.1.2.val p.1.2.property
  have h1 := lambdaRestTraversal_roots_card_le _ (FramedShape.admissible_stem _ hτ.admissible)
    (stemTraversal p.1.2.val hτ.traversal p.1.1.val) p.2
  have h2 := stemTraversal_roots_card_le p.1.2.val hτ.traversal p.1.1.val
  rw [hτ.traversal_roots_card] at h2
  change (lambdaRestTraversal _ _ _ _).roots.card ≤ _
  omega

noncomputable def initialLambdaRemainderWeights (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ)
    (p : InitialLambdaRemainderIndex H T) :
    BranchWeights (initialLambdaRemainderTraversal H hH T p) :=
  lambdaRestWeights (FramedShape.admissible_stem _ (hH p.1.2.val p.1.2.property).admissible)
    ((hH p.1.2.val p.1.2.property).stemWeights p.1.1.val)
    (horizontalStem_activeDegree_le (hH p.1.2.val p.1.2.property) p.1.1.val)
    (lambdaSource_zLead_degree (hH p.1.2.val p.1.2.property) p.1.1.val) p.2

theorem initialLambdaRemainderWeights_factor_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ)
    (p : InitialLambdaRemainderIndex H T) :
    (initialLambdaRemainderWeights H hH T p).factor ≤
      initialLambdaBranchConstant * 12^p.1.2.val.toShape.vertexCount := by
  have hτ := hH p.1.2.val p.1.2.property
  calc
    _ ≤ (hτ.stemWeights p.1.1.val).factor * (Nat.factorial 7)^4 * (Nat.factorial 7)^4 :=
      lambdaRestWeights_factor_le _ _ (horizontalStem_activeDegree_le hτ p.1.1.val)
        (lambdaSource_zLead_degree hτ p.1.1.val) p.2
    _ ≤ 12^(p.1.2.val.toShape.vertexCount + 2) * (Nat.factorial 7)^4 * (Nat.factorial 7)^4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hτ.stemWeights_factor_le p.1.1.val))
    _ = _ := by unfold initialLambdaBranchConstant; rw [pow_add]; ring

theorem lambdaRemainder_isSymm (σ : BipartiteShape) (u : Fin σ.squares)
    (hσ : GeometricWord.Admissible σ) (v : Fin m → Fin d → ℝ) : (lambdaRemainder σ u v).IsSymm := by
  have he : lambdaRemainder σ u v = rootedLift σ u v - (lambdaRaw σ u).matrix v := by
    rw [rootedLift_eq_leading_add_remainder σ u hσ v]
    abel
  rw [he]
  exact (offdiagLift_isSymm v _).sub (lambdaRaw_matrix_isSymm σ u v)

theorem initialLambdaRemainderField_isSymm (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ)
    (v : Fin m → Fin d → ℝ) : (initialLambdaRemainderField H T v).IsSymm := by
  change (initialLambdaRemainderField H T v)ᵀ = _
  simp only [initialLambdaRemainderField, Matrix.transpose_sum, Matrix.transpose_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.sum_congr rfl
  intro τ hτ
  congr 1
  exact (lambdaRemainder_isSymm _ _
    (zLead_admissible _ (FramedShape.admissible_stem j (hH τ hτ).admissible)) v).eq

@[simp] theorem initialLambdaRemainderField_zero_source (T : ℕ) (v : Fin m → Fin d → ℝ) :
    initialLambdaRemainderField 0 T v = 0 := by simp [initialLambdaRemainderField]

@[simp] theorem initialLambdaRemainderField_zero_cap (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : initialLambdaRemainderField H 0 v = 0 := by
  simp [initialLambdaRemainderField]

theorem initialLambdaRemainder_combination (H : FramedCombination) (T : ℕ)
    (v : Fin m → Fin d → ℝ) :
    (∑ p : InitialLambdaRemainderIndex H T, initialLambdaRemainderCoefficient H T d m p •
      (initialLambdaRemainderShape H T p).matrix v) = initialLambdaRemainderField H T v := by
  rw [Fintype.sum_sigma]
  simp only [initialLambdaRemainderCoefficient, initialLambdaRemainderShape,
    mul_smul, ← Finset.smul_sum, ← lambdaRemainder_eq_sum_rest]
  rw [Fintype.sum_prod_type]
  simp only [initialLambdaFamilyCoefficient, mul_smul, ← Finset.smul_sum]
  unfold initialLambdaRemainderField
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_smul]
  rw [← Finset.sum_subtype H.support (fun _ => Iff.rfl)
    (fun τ => H τ • initialLambdaCoefficient (FramedShape.stem j.val τ) d •
      lambdaRemainder (zLead (FramedShape.stem j.val τ).toShape) 0 v)]

private theorem lambda_shape_offDiag (σ : BipartiteShape) (hLR : σ.left ≠ σ.right)
    (v : Fin m → Fin d → ℝ) : offdiagProjection d (σ.matrix v) = σ.matrix v := by
  have hdiag (i : Fin d) : σ.matrix v i i = 0 := by
    rw [← (σ.toFramedIso hLR).matrix_eq v]
    exact FramedShape.matrix_diag_eq_zero σ.toFramed v i
  ext i j
  by_cases hij : i = j
  · subst j
    simp [offdiagProjection_apply, SeedAlgebra.seedOffDiag, hdiag]
  · simp [offdiagProjection_apply, SeedAlgebra.seedOffDiag, hij]

theorem initialLambdaRemainderField_offDiag (H : FramedCombination) (T : ℕ)
    (v : Fin m → Fin d → ℝ) :
    offdiagProjection d (initialLambdaRemainderField H T v) = initialLambdaRemainderField H T v := by
  rw [← initialLambdaRemainder_combination]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  exact lambda_shape_offDiag _ (lambdaRestShape_left_ne_right _ p.2) v

end EllipsoidFitting.Graph.BetaInsertion

end
