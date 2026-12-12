import graph.original.transposed_label_sums
import graph.original.estimates_budgets

/-!
# The actual random collision sectors are full original-factor sums

These identities start with the defined nonbacktracking and centered-backtrack
matrices. Their finite sums range over every individual original graph factor
label tuple, with the actual chain kernel, actual sector and exact compensated
scalar retained. No expansion or moment estimate is supplied as a hypothesis.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape HorizontalChainGeometry OriginalEstimatesProof

@[simp] theorem PairLabeling.castRightShape_weight {σ ρ ρ' : FramedShape} {d m : ℕ}
    (h : ρ=ρ') (L : PairLabeling σ ρ d m) (v : Fin m → Fin d → ℝ) :
    (L.castRightShape h).weight v=L.weight v := by
  cases h
  rw [PairLabeling.castRightShape_rfl]

@[simp] theorem PairLabeling.castRightShape_scalarAtom {σ ρ ρ' : FramedShape} {d m : ℕ}
    (h : ρ=ρ') (L : PairLabeling σ ρ d m) (x : ℝ) :
    (L.castRightShape h).scalarAtom x=L.scalarAtom x := by
  cases h
  rw [PairLabeling.castRightShape_rfl]

noncomputable def originalTerminalCenteredScalar {d m : ℕ} {σ : FramedShape}
    (μ : FramedShape)
    (L : PairLabeling σ (chain (List.ofFn (fun _ : Fin 1 => μ))) d m)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  (μ.toShape.labelingWeight v
    (chainSquareLabels 1 (fun _ : Fin 1 => μ) L.rightSquare 0)
    (chainCircleLabels 1 (fun _ : Fin 1 => μ) L.rightCircle 0))^2-
      μ.toShape.hermiteNorm d

/-- The terminal case has its actual positive one-factor tail. -/
theorem nonbacktrackCollisionMatrix_eq_full_original_units {d m : ℕ}
    (σ μ : FramedShape) (v : Fin m → Fin d → ℝ) :
    nonbacktrackCollisionMatrix σ μ v=
      ∑ U : OriginalFactorLabels (Fin.cons σ.toShape (fun _ : Fin 1 => μ.toShape)) d m,
        originalPairSectorScalar σ (fun _ : Fin 1 => μ)
          (fun L => ¬L.Fresh ∧ ¬L.BacktracksHead) (fun L => L.weight v) U •
            originalUnitWord _ U := by
  rw [← sum_pairChain_scalarAtoms_eq_full_original_units σ (fun _ : Fin 1 => μ),
    nonbacktrackCollisionMatrix_eq_scalar_atoms]
  apply Fintype.sum_equiv (pairLabelingCastRightEquiv (chain_one_eq μ).symm)
  intro L
  have hE : (pairLabelingCastRightEquiv (chain_one_eq μ).symm) L=L.originalTerminalChain := rfl
  rw [hE]
  have hFresh : L.originalTerminalChain.Fresh ↔ L.Fresh :=
    PairLabeling.castRightShape_fresh_iff _ L
  have hsector : (¬L.originalTerminalChain.Fresh ∧ ¬L.originalTerminalChain.BacktracksHead) ↔
      (¬L.Fresh ∧ ¬L.Backtracks) :=
    and_congr (not_congr hFresh) (not_congr L.originalTerminalChain_backtracksHead_iff)
  by_cases hs : ¬L.Fresh ∧ ¬L.Backtracks
  · rw [ite_eq_left hs,ite_eq_left (hsector.mpr hs)]
    change L.scalarAtom (L.weight v)=(L.castRightShape ((chain_one_eq μ).symm)).scalarAtom
      ((L.castRightShape ((chain_one_eq μ).symm)).weight v)
    rw [PairLabeling.castRightShape_weight,PairLabeling.castRightShape_scalarAtom]
  · rw [ite_eq_right hs,ite_eq_right (fun h => hs (hsector.mp h))]

theorem centeredBacktrackMatrix_eq_full_original_units {d m : ℕ}
    (σ μ : FramedShape) (v : Fin m → Fin d → ℝ) :
    centeredBacktrackMatrix σ μ v=
      ∑ U : OriginalFactorLabels (Fin.cons σ.toShape (fun _ : Fin 1 => μ.toShape)) d m,
        originalPairSectorScalar σ (fun _ : Fin 1 => μ) (fun L => L.BacktracksHead)
          (fun L => originalTerminalCenteredScalar μ L v) U • originalUnitWord _ U := by
  rw [← sum_pairChain_scalarAtoms_eq_full_original_units σ (fun _ : Fin 1 => μ),
    centeredBacktrackMatrix_eq_scalar_atoms]
  apply Fintype.sum_equiv (pairLabelingCastRightEquiv (chain_one_eq μ).symm)
  intro L
  change (if L.Backtracks then L.scalarAtom (L.backtrackCentered v) else 0)=
    if L.originalTerminalChain.BacktracksHead then
      L.originalTerminalChain.scalarAtom (originalTerminalCenteredScalar μ L.originalTerminalChain v)
      else 0
  have hs : chainSquareLabels 1 (fun _ : Fin 1 => μ) L.originalTerminalChain.rightSquare 0=
      L.rightSquare := Function.Embedding.ext L.originalTerminalChain_headSquare
  have hc : chainCircleLabels 1 (fun _ : Fin 1 => μ) L.originalTerminalChain.rightCircle 0=
      L.rightCircle := Function.Embedding.ext L.originalTerminalChain_headCircle
  have hF : originalTerminalCenteredScalar μ L.originalTerminalChain v=L.backtrackCentered v := by
    unfold originalTerminalCenteredScalar
    rw [hs,hc]
    rfl
  rw [L.originalTerminalChain_backtracksHead_iff,hF]
  unfold PairLabeling.originalTerminalChain
  rw [PairLabeling.castRightShape_scalarAtom]

noncomputable def originalFirstCenteredScalar {n d m : ℕ} {σ : FramedShape}
    (μ : FramedShape) (τ : Fin (n+1) → FramedShape)
    (L : PairLabeling σ (chain (List.ofFn (Fin.cons μ τ))) d m)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  ((μ.toShape.labelingWeight v
    (chainSquareLabels (n+2) (Fin.cons μ τ) L.rightSquare 0)
    (chainCircleLabels (n+2) (Fin.cons μ τ) L.rightCircle 0))^2-
      μ.toShape.hermiteNorm d) *
    ∏ i,(τ i).toShape.labelingWeight v
      (chainSquareLabels (n+2) (Fin.cons μ τ) L.rightSquare i.succ)
      (chainCircleLabels (n+2) (Fin.cons μ τ) L.rightCircle i.succ)

/-- The actual longer-tail nonbacktracking matrix, with all original factors. -/
theorem nonbacktrackFirstCollisionMatrix_eq_full_original_units {n d m : ℕ}
    (σ μ : FramedShape) (τ : Fin (n+1) → FramedShape) (v : Fin m → Fin d → ℝ) :
    nonbacktrackFirstCollisionMatrix σ μ (chain (List.ofFn τ)) v=
      ∑ U : OriginalFactorLabels
          (Fin.cons σ.toShape (fun i : Fin (n+2) => ((Fin.cons μ τ : Fin (n+2) → FramedShape) i).toShape)) d m,
        originalPairSectorScalar σ (Fin.cons μ τ)
          (fun L => ¬L.Fresh ∧ ¬L.BacktracksHead) (fun L => L.weight v) U •
            originalUnitWord _ U := by
  rw [← sum_pairChain_scalarAtoms_eq_full_original_units σ (Fin.cons μ τ),
    nonbacktrackFirstCollisionMatrix_eq_scalar_atoms]
  apply Fintype.sum_equiv (pairLabelingCastRightEquiv (chain_cons_eq n μ τ).symm)
  intro L
  have hE : (pairLabelingCastRightEquiv (chain_cons_eq n μ τ).symm) L=L.originalChain := rfl
  rw [hE]
  have hFresh : L.originalChain.Fresh ↔ L.Fresh :=
    PairLabeling.castRightShape_fresh_iff _ L
  have hsector : (¬L.originalChain.Fresh ∧ ¬L.originalChain.BacktracksHead) ↔
      (¬L.Fresh ∧ ¬L.BacktracksFirst) :=
    and_congr (not_congr hFresh) (not_congr L.originalChain_backtracksHead_iff)
  by_cases hs : ¬L.Fresh ∧ ¬L.BacktracksFirst
  · rw [ite_eq_left hs,ite_eq_left (hsector.mpr hs)]
    change L.scalarAtom (L.weight v)=(L.castRightShape ((chain_cons_eq n μ τ).symm)).scalarAtom
      ((L.castRightShape ((chain_cons_eq n μ τ).symm)).weight v)
    rw [PairLabeling.castRightShape_weight,PairLabeling.castRightShape_scalarAtom]
  · rw [ite_eq_right hs,ite_eq_right (fun h => hs (hsector.mp h))]

/-- The actual longer-tail centered-backtrack matrix, with its original
matched square and every original remaining tail monomial. -/
theorem centeredBacktrackFirstMatrix_eq_full_original_units {n d m : ℕ}
    (σ μ : FramedShape) (τ : Fin (n+1) → FramedShape) (v : Fin m → Fin d → ℝ) :
    centeredBacktrackFirstMatrix σ μ (chain (List.ofFn τ)) v=
      ∑ U : OriginalFactorLabels
          (Fin.cons σ.toShape (fun i : Fin (n+2) => ((Fin.cons μ τ : Fin (n+2) → FramedShape) i).toShape)) d m,
        originalPairSectorScalar σ (Fin.cons μ τ) (fun L => L.BacktracksHead)
          (fun L => originalFirstCenteredScalar μ τ L v) U • originalUnitWord _ U := by
  rw [← sum_pairChain_scalarAtoms_eq_full_original_units σ (Fin.cons μ τ),
    centeredBacktrackFirstMatrix_eq_scalar_atoms]
  apply Fintype.sum_equiv (pairLabelingCastRightEquiv (chain_cons_eq n μ τ).symm)
  intro L
  change (if L.BacktracksFirst then L.scalarAtom (L.backtrackFirstCentered v) else 0)=
    if L.originalChain.BacktracksHead then
      L.originalChain.scalarAtom (originalFirstCenteredScalar μ τ L.originalChain v) else 0
  have hF : originalFirstCenteredScalar μ τ L.originalChain v=L.backtrackFirstCentered v :=
    (L.backtrackFirstCentered_eq_original_factor_product v).symm
  rw [L.originalChain_backtracksHead_iff,hF]
  unfold PairLabeling.originalChain
  rw [PairLabeling.castRightShape_scalarAtom]

end EllipsoidFitting.Graph.HorizontalJoin
