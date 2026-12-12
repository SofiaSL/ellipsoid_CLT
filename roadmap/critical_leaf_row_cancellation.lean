import roadmap.critical_boundary_columns
import roadmap.critical_schur_direct

/-! # Orthogonality between one-row graph entries and the deleted horizontal source

Condition on every point except the inserted one. A one-row regular
framed matrix uses both external coordinates of its entry. Every
coefficient of the signed deleted horizontal entry omits at least one
of these coordinates. Gaussian Hermite orthogonality applies on this
same row before any average over the frozen points. -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph Quantitative ProperRecursion BipartiteShape RemainingScaffold.FreshQuadraticGate
variable {d m : ℕ}

private theorem frozen_entry (r : Fin (m+1)) (w : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (i j : Fin d) (x : Fin 1 → Fin d → ℝ) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    (evaluateFramed (r.insertNth (x 0) w) H - evaluateFramed w H) i j =
      fourierEval x (restrictToRow r w (deletedEntryFourier r f K i j)) := by
  dsimp only
  have he : deleteRow r (r.insertNth (x 0) w) = w :=
    funext fun t => Fin.insertNth_apply_succAbove r _ _ t
  rw [←fourierEval_insert_row,deletedEntryFourier_eval,he]

/-- Exact conditional cancellation on the original Gaussian point. Both
factors use that same point, and the other sample rows are arbitrary. -/
theorem single_row_deleted_entry_zero (τ : FramedShape) (hτ : τ.RegularColumns)
    (ht : ∀ a b, τ.toShape.index a b ≤ 2) (r : Fin (m+1)) (w : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (i j : Fin d) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    (∫ x, τ.toShape.matrix (fun _ : Fin 1 => x) i j *
      (evaluateFramed (r.insertNth x w) H - evaluateFramed w H) i j ∂gaussianPoint d) = 0 := by
  intro H
  let c := τ.toShape.matrixFourier (d:=d) (m:=1) ht i j
  let b := restrictToRow r w (deletedEntryFourier r f K i j)
  have hv (x : Fin 1 → Fin d → ℝ) : (fun _ : Fin 1 => x 0) = x := by
    funext u; exact congrArg x (Subsingleton.elim 0 u)
  rw [←(measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp']
  change (∫ x : Fin 1 → Fin d → ℝ, τ.toShape.matrix (fun _ : Fin 1 => x 0) i j *
    (evaluateFramed (r.insertNth (x 0) w) H - evaluateFramed w H) i j ∂gaussianSample d 1) = 0
  have e (x : Fin 1 → Fin d → ℝ) :
      τ.toShape.matrix (fun _ : Fin 1 => x 0) i j *
        (evaluateFramed (r.insertNth (x 0) w) H - evaluateFramed w H) i j =
        fourierEval x c * fourierEval x b := by
    apply congrArg₂ (· * ·)
    · rw [hv]
      exact (fourierEval_matrixFourier τ.toShape ht x i j).symm
    · exact frozen_entry r w f K i j x
  apply (integral_congr_ae (.of_forall e)).trans
  rw [integral_fourierEval_mul]
  simp only [fourierPairing,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro G hG
  have hn := Finsupp.mem_support_iff.mp hG
  have hi : (G 0 i).val = 1 := by
    simpa only [Fin.sum_univ_one] using (matrixFourier_unit_columns τ hτ ht i j i G hn).2 (Or.inl rfl)
  have hj : (G 0 j).val = 1 := by
    simpa only [Fin.sum_univ_one] using (matrixFourier_unit_columns τ hτ ht i j j G hn).2 (Or.inr rfl)
  have hz : b G = 0 := by
    by_contra h
    rcases (deleted_row_entry_support r w f K i j G (Finsupp.mem_support_iff.mpr h)).2 with h₁|h₂
    · simp [h₁] at hi
    · simp [h₂] at hj
  simp only [hz,zero_mul,mul_zero]

end EllipsoidFitting.Roadmap.ChainEnergy
