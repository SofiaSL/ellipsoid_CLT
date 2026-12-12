import proof.initial.pair_beta_geometry
import proof.beta.insertion_transfer
import proof.lift.pattern_traversal

/-!
# Insertion beta

This module collects the following parts, each in its own section:

- `insertion_beta_pattern`: The beta pattern is an ordinary fresh lift of a diagonal shape
- `insertion_beta_transfer`: Traversal transfer for the concrete beta static
-/

/-! ## `insertion_beta_pattern` -/

section

/-! # The beta pattern is an ordinary fresh lift of a diagonal shape -/

open scoped BigOperators Classical
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

variable {d m : ℕ}

/-- The two coincident source decorations of an ordinary lift give exactly the
second-Hermite leading index of beta. The input is diagonal, not off-diagonal. -/
theorem betaRaw_eq_termRaw (σ : BipartiteShape) (hdiag : σ.left = σ.right) :
    betaRaw σ = termRaw σ (none, none, none) (fun _ => true) := by
  change (decorated σ (none, none, none)).shape.setRow (0 : Fin (σ.squares + 1))
      (atRow σ (betaPattern σ) 0 (fun _ => true)) =
    (decorated σ (none, none, none)).shape.setRow (0 : Fin (σ.squares + 1))
      (termRow σ (none, none, none) (fun _ => true))
  congr 1
  let r : Fin (σ.circles + 1 + 1) → ℕ :=
    fun w => Fin.cases 0 (fun w' => Fin.cases 0 (fun _ => 0) w') w
  have hr : r = (fun _ => 0) := by
    funext w
    refine Fin.cases rfl (fun w => Fin.cases rfl (fun _ => rfl) w) w
  change linIndex 2 (h2Row r σ.left.succ.succ 0) ![0, 1] (fun _ => true) =
    linIndex 4 r ![0, 1, σ.left.succ.succ, σ.right.succ.succ] (fun _ => true)
  rw [hr, ← hdiag]
  have ha0 : σ.left.succ.succ ≠ (0 : Fin (σ.circles + 1 + 1)) := Fin.succ_ne_zero _
  have ha1 : σ.left.succ.succ ≠ (1 : Fin (σ.circles + 1 + 1)) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_one] at hv
    omega
  have h01 : (0 : Fin (σ.circles + 1 + 1)) ≠ 1 := by norm_num
  funext w
  by_cases hw0 : w = 0 <;> by_cases hw1 : w = 1 <;>
    by_cases hwa : w = σ.left.succ.succ <;>
    simp [linIndex, h2Row, h2Index , Fin.tail,
      hw0, hw1, hwa, ha0, ha1, ha0.symm, ha1.symm, h01, h01.symm]

theorem betaShape_eq_termShape (σ : BipartiteShape) (hdiag : σ.left = σ.right) :
    betaShape σ = termShape σ (none, none, none) (fun _ => true) := by
  rw [betaShape, termShape, betaRaw_eq_termRaw σ hdiag]

/-- The ordinary fresh coefficient is one; beta retains the separate projector factor. -/
theorem betaFresh_termCoeff (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hdiag : σ.left = σ.right) (d m : ℕ) :
    termCoeff σ d m (none, none, none) (fun _ => true) = 1 := by
  have hnd : (decorated σ (none, none, none)).shape.left ≠
      (decorated σ (none, none, none)).shape.right := betaRaw_left_ne_right σ
  rw [termCoeff, ite_eq_right hnd, linCoeff_four_true, ← betaRaw_eq_termRaw σ hdiag,
    betaRaw_pruneFactor σ hσ]
  simp

theorem betaFresh_coeff_bridge (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hdiag : σ.left = σ.right) (d m : ℕ) :
    atCoeff σ d m (betaPattern σ) 0 (fun _ => true) =
      (1 - 1 / (d : ℝ)) * termCoeff σ d m (none, none, none) (fun _ => true) := by
  rw [atCoeff_betaPattern σ hσ, betaFresh_termCoeff σ hσ hdiag, mul_one]

theorem betaFresh_matrix_bridge (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hdiag : σ.left = σ.right) (v : Fin m → Fin d → ℝ) :
    atCoeff σ d m (betaPattern σ) 0 (fun _ => true) • (betaShape σ).matrix v =
      (1 - 1 / (d : ℝ)) •
        (termCoeff σ d m (none, none, none) (fun _ => true) •
          (termShape σ (none, none, none) (fun _ => true)).matrix v) := by
  rw [atCoeff_betaPattern σ hσ, betaShape_eq_termShape σ hdiag,
    betaFresh_termCoeff σ hσ hdiag, one_smul]

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `insertion_beta_transfer` -/

section

/-!
# Traversal transfer for the concrete beta static

The fresh D0 stage is transported through its harmless pruning, then the beta
stage reuses the ordinary lift transfer on a diagonal input. The coarse local
costs are independent of the source size and of any stem depth.
-/

open scoped BigOperators Classical
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BipartiteShape

open GeometricWord

private noncomputable def fullSubtypeEquiv {α : Type*} (S : Finset α)
    (hS : ∀ x, x ∈ S) : {x // x ∈ S} ≃ α where
  toFun := Subtype.val
  invFun x := ⟨x, hS x⟩
  left_inv _x := Subtype.ext rfl
  right_inv _ := rfl

/-- Pruning an active shape is a boundary-preserving renumbering. -/
noncomputable def pruneIsoOfAdmissible (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) :
    Iso σ.prune σ where
  square := (σ.keptSquares.orderIsoOfFin rfl).toEquiv.trans
    (fullSubtypeEquiv σ.keptSquares fun u =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.square_active u⟩)
  circle := (σ.keptCircles.orderIsoOfFin rfl).toEquiv.trans
    (fullSubtypeEquiv σ.keptCircles fun w =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hσ.circle_active w)⟩)
  left := by
    change σ.keptCircles.orderEmbOfFin rfl σ.prune.left = σ.left
    exact orderEmbOfFin_keptCircles_prune_left σ
  right := by
    change σ.keptCircles.orderEmbOfFin rfl σ.prune.right = σ.right
    exact orderEmbOfFin_keptCircles_prune_right σ
  edge _ _ := rfl

end EllipsoidFitting.Graph.BipartiteShape

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted

/-- The leading D0 term is the concrete raw closure up to its harmless pruning. -/
noncomputable def zLeadClosureIso (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) :
    Iso (d0Shape σ (none, none) 0 (fun _ => true)) (zLead σ) := by
  change Iso (d0Raw σ (none, none) 0 (fun _ => true)).prune (zLead σ)
  rw [d0Raw_lead]
  exact pruneIsoOfAdmissible _ (zLead_admissible σ hσ)

noncomputable def zLeadTraversal (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (T : Traversal σ) : Traversal (zLead σ) :=
  (d0Traversal σ T (none, none) 0 (fun _ => true)).ofIso (zLeadClosureIso σ hσ)

theorem zLeadTraversal_roots_card_le (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (T : Traversal σ) : (zLeadTraversal σ hσ T).roots.card ≤ T.roots.card + 6 :=
  (Traversal.ofIso_roots_card_le _ _).trans (d0Traversal_roots_card_le σ T _ _ _)

noncomputable def zLeadWeights {σ : BipartiteShape} (hσ : GeometricWord.Admissible σ)
    {T : Traversal σ} (W : BranchWeights T) {Δ : ℕ}
    (hΔ : ∀ x, activeDegree σ x ≤ Δ) : BranchWeights (zLeadTraversal σ hσ T) :=
  (d0Weights W (none, none) 0 (fun _ => true)
    (d0Shape_activeDegree_le σ hΔ (none, none) 0 (fun _ => true))).ofIso
      (zLeadClosureIso σ hσ)

theorem zLeadWeights_factor_le {σ : BipartiteShape} (hσ : GeometricWord.Admissible σ)
    {T : Traversal σ} (W : BranchWeights T) {Δ : ℕ}
    (hΔ : ∀ x, activeDegree σ x ≤ Δ) :
    (zLeadWeights hσ W hΔ).factor ≤ W.factor * (Δ + 3).factorial^4 :=
  (BranchWeights.factor_ofIso_le _ _).trans (d0Weights_factor_le W _ _ _ _)

/-- The ordinary fresh term, with coincident source decorations, is the raw beta graph. -/
noncomputable def betaTermRawIso (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hdiag : σ.left = σ.right) :
    Iso (termShape σ (none, none, none) (fun _ => true)) (betaRaw σ) := by
  change Iso (termRaw σ (none, none, none) (fun _ => true)).prune (betaRaw σ)
  rw [← betaRaw_eq_termRaw σ hdiag]
  exact pruneIsoOfAdmissible _ (betaRaw_admissible σ hσ)

noncomputable def betaTraversal (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hdiag : σ.left = σ.right) (T : Traversal σ) : Traversal (betaRaw σ) :=
  (termTraversal σ T (none, none, none) (fun _ => true)).ofIso (betaTermRawIso σ hσ hdiag)

theorem betaTraversal_roots_card_le (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hdiag : σ.left = σ.right) (T : Traversal σ) :
    (betaTraversal σ hσ hdiag T).roots.card ≤ T.roots.card + 8 :=
  (Traversal.ofIso_roots_card_le _ _).trans (termTraversal_roots_card_le σ T _ _)

/-- Generic ordinary-term weights, with only the fixed touched-set cost charged. -/
private noncomputable def ordinaryTermWeights {σ : BipartiteShape} {T : Traversal σ}
    (W : BranchWeights T) (π : Pattern σ) (b : Fin 4 → Bool) {D : ℕ}
    (hD : ∀ x, activeDegree (termShape σ π b) x ≤ D) :
    BranchWeights (termTraversal σ T π b) :=
  W.transfer (termTransfer σ π b)
    (Transfer.NewData.greedy (termTransfer σ π b)
      (fun w => (Fintype.equivFin (termShape σ π b).Vertex w : ℕ))
      (fun _ _ _ _ h => (Fintype.equivFin _).injective (Fin.ext h))) hD

private theorem ordinaryTermWeights_factor_le {σ : BipartiteShape} {T : Traversal σ}
    (W : BranchWeights T) (π : Pattern σ) (b : Fin 4 → Bool) {D : ℕ}
    (hD : ∀ x, activeDegree (termShape σ π b) x ≤ D) :
    (ordinaryTermWeights W π b hD).factor ≤ W.factor * D.factorial^5 := by
  unfold ordinaryTermWeights
  apply (BranchWeights.factor_transfer_le _ _ _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.factorial_pos _)
  exact (Finset.card_filter_le _ _).trans
    ((Finset.card_le_card (termTransfer_changed_subset σ π b)).trans (card_touched_le σ π b))

noncomputable def betaWeights {σ : BipartiteShape} (hσ : GeometricWord.Admissible σ)
    (hdiag : σ.left = σ.right) {T : Traversal σ} (W : BranchWeights T) {D : ℕ}
    (hD : ∀ x, activeDegree (betaRaw σ) x ≤ D) :
    BranchWeights (betaTraversal σ hσ hdiag T) :=
  (ordinaryTermWeights W (none, none, none) (fun _ => true)
    ((betaTermRawIso σ hσ hdiag).symm.activeDegree_le hD)).ofIso (betaTermRawIso σ hσ hdiag)

theorem betaWeights_factor_le {σ : BipartiteShape} (hσ : GeometricWord.Admissible σ)
    (hdiag : σ.left = σ.right) {T : Traversal σ} (W : BranchWeights T) {D : ℕ}
    (hD : ∀ x, activeDegree (betaRaw σ) x ≤ D) :
    (betaWeights hσ hdiag W hD).factor ≤ W.factor * D.factorial^5 :=
  (BranchWeights.factor_ofIso_le _ _).trans (ordinaryTermWeights_factor_le W _ _ _)

/-- The composed two-stage traversal on the literal static. -/
noncomputable def initialBetaTraversal (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (T : Traversal σ) : Traversal (initialBetaShape σ) :=
  betaTraversal (zLead σ) (zLead_admissible σ hσ) (zLead_left_eq_right σ)
    (zLeadTraversal σ hσ T)

theorem initialBetaTraversal_roots_card_le (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (T : Traversal σ) : (initialBetaTraversal σ hσ T).roots.card ≤ T.roots.card + 14 := by
  have h1 := betaTraversal_roots_card_le (zLead σ) (zLead_admissible σ hσ)
    (zLead_left_eq_right σ) (zLeadTraversal σ hσ T)
  have h2 := zLeadTraversal_roots_card_le σ hσ T
  change (betaTraversal _ _ _ _).roots.card ≤ _
  omega

noncomputable def initialBetaWeights {σ : BipartiteShape} (hσ : GeometricWord.Admissible σ)
    {T : Traversal σ} (W : BranchWeights T) {Δ D : ℕ}
    (hΔ : ∀ x, activeDegree σ x ≤ Δ) (hD : ∀ x, activeDegree (initialBetaShape σ) x ≤ D) :
    BranchWeights (initialBetaTraversal σ hσ T) :=
  betaWeights (zLead_admissible σ hσ) (zLead_left_eq_right σ) (zLeadWeights hσ W hΔ) hD

theorem initialBetaWeights_factor_le {σ : BipartiteShape} (hσ : GeometricWord.Admissible σ)
    {T : Traversal σ} (W : BranchWeights T) {Δ D : ℕ}
    (hΔ : ∀ x, activeDegree σ x ≤ Δ) (hD : ∀ x, activeDegree (initialBetaShape σ) x ≤ D) :
    (initialBetaWeights hσ W hΔ hD).factor ≤
      W.factor * (Δ + 3).factorial^4 * D.factorial^5 := by
  apply (betaWeights_factor_le _ _ _ _).trans
  exact Nat.mul_le_mul_right _ (zLeadWeights_factor_le hσ W hΔ)

end EllipsoidFitting.Graph.BetaInsertion

end
