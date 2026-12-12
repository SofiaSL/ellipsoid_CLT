import roadmap.critical_row_degrees
import quantitative.localized_positive

/-! # Fourier coefficients at a deleted Gaussian row

The nonlinear horizontal activation uses the modes of order at least two.
Every occupied sample row has Hermite degree four. This persists in a
signed sum of words, after the other rows are frozen, and after taking a
Frobenius inner product with any matrix fixed by those rows. -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap

namespace CriticalGram

/-- Nonlinear modes of the localized activation. -/
def modes (K : ℕ) : Finset (Fin (12*K+2+1)) := Finset.univ.filter fun j => 2 ≤ j.val

end CriticalGram

namespace ChainEnergy
open EllipsoidFitting.Graph Quantitative ProperRecursion BipartiteShape
open private Word frame from graph.polynomial.terminal_chain

variable {d m : ℕ}

/-- Coefficients on one fresh row after evaluating all the other Hermite factors. -/
noncomputable def restrictToRow (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (c : FourierIndex d (m+1) →₀ ℝ) : FourierIndex d 1 →₀ ℝ :=
  ∑ F ∈ c.support, Finsupp.single (fun _ => F r)
    (c F * coordinateHermite (fun i => F (r.succAbove i)) v)

theorem fourierEval_insert_row (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (x : Fin 1 → Fin d → ℝ) (c : FourierIndex d (m+1) →₀ ℝ) :
    fourierEval (r.insertNth (x 0) v) c = fourierEval x (restrictToRow r v c) := by
  rw [fourierEval_apply]
  simp only [restrictToRow, map_sum, fourierEval, Finsupp.linearCombination_single, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro F _
  unfold coordinateHermite
  rw [Fin.prod_univ_succAbove _ r, Fin.prod_univ_one]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ac_rfl

/-- The signed Hermite coefficients of a single entry removed by the row deletion. -/
noncomputable def deletedEntryFourier (r : Fin (m+1)) (f : DerivationTree →₀ ℝ)
    (K : ℕ) (i j : Fin d) : FourierIndex d (m+1) →₀ ℝ :=
  ∑ l ∈ CriticalGram.modes K, activationCoefficients K l.val •
    (if hl : 0 < l.val then ∑ a : Word f l.val, (∏ h, f (a h).val) •
      (((frame a).toShape.matrixFourier (TerminalChain.word_fourier_geometry hl a).1 i j).filter
        (fun F => ∃ k, F r k ≠ 0)) else 0)

/-- Collect the alignment against a fixed receiver before taking the row moment.
The receiver may depend arbitrarily on the remaining sample. -/
noncomputable def alignmentCoefficients (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (A : Mat d) : FourierIndex d 1 →₀ ℝ :=
  ∑ i, ∑ j, A i j • restrictToRow r v (deletedEntryFourier r f K i j)

private theorem deleted_entry_degree (r : Fin (m+1)) (f : DerivationTree →₀ ℝ) (K : ℕ)
    (i j : Fin d) (F : FourierIndex d (m+1)) (hn : (∑ t, (F r t).val) ≠ 4) :
    deletedEntryFourier r f K i j F = 0 := by
  classical
  simp only [deletedEntryFourier,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro l _
  split
  · rename_i hl
    rw [Finsupp.finsetSum_apply]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro w _
    simp only [Finsupp.smul_apply,smul_eq_mul]
    apply mul_eq_zero_of_right
    by_cases hr : ∃ t, F r t ≠ 0
    · simp only [Finsupp.filter_apply, ite_eq_left hr]
      by_contra h
      exact hn (RowMoments.matrixFourier_active_row_degree _ _ (RowMoments.native_word_row_degree f w) i j r F h hr)
    · simp [hr]
  · simp

/-- All nonzero coefficients of the deleted-row alignment have total
Hermite degree four, for an arbitrary matrix fixed by the exterior sample. -/
theorem row_alignment_coefficients_degree (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (A : Mat d) (G : FourierIndex d 1)
    (h : G ∈ (alignmentCoefficients r v f K A).support) : ∑ t, (G 0 t).val = 4 := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp h
  have hrow (i j : Fin d) : restrictToRow r v (deletedEntryFourier r f K i j) G = 0 := by
    simp only [restrictToRow,Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro F hF
    apply Finsupp.single_eq_of_ne
    intro he
    have hg : (fun _ : Fin 1 => F r) = G := he.symm
    have hz : (∑ t, (F r t).val) ≠ 4 := by simpa only [←hg] using hn
    exact Finsupp.mem_support_iff.mp hF (deleted_entry_degree r f K i j F hz)
  simp [alignmentCoefficients,Finsupp.finsetSum_apply,hrow]

end ChainEnergy
end EllipsoidFitting.Roadmap
