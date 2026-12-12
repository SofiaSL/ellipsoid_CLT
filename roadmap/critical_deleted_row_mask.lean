import roadmap.critical_row_physical
import roadmap.critical_word_volume

/-! # Occupied rows in the Fourier expansion of the deleted horizontal matrix -/

open Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph Quantitative ProperRecursion BipartiteShape
open private Word frame cost from graph.polynomial.terminal_chain
open private deleted_entry_degree from roadmap.critical_row_fourier
variable {d m : ℕ}

noncomputable def occupiedFourierRows (F : FourierIndex d m) : Finset (Fin m) :=
  Finset.univ.filter fun u => ∃ t, F u t ≠ 0

/-- A nonzero coefficient of a physical row deletion uses the marked row
and at most the arity cutoff times the largest source-tree cost many rows. -/
theorem deletedEntryFourier_occupied_rows (r : Fin (m+1)) (f : DerivationTree →₀ ℝ) (K S : ℕ)
    (hS : ∀ t ∈ f.support, t.cost ≤ S) (i j : Fin d) (F : FourierIndex d (m+1))
    (hF : deletedEntryFourier r f K i j F ≠ 0) :
    r ∈ occupiedFourierRows F ∧ (occupiedFourierRows F).card ≤ (12*K+2)*S := by
  constructor
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra! h
    exact hF (deleted_entry_degree r f K i j F (by simp [h]))
  · by_contra hn
    apply hF
    simp only [deletedEntryFourier,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro l _
    split
    · rename_i hl
      rw [Finsupp.finsetSum_apply]
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro a _
      simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.filter_apply]
      apply mul_eq_zero_of_right
      split
      · by_contra hmat
        apply hn
        change HorizontalPins.rowVolume F ≤ (12*K+2)*S
        rw [HorizontalPins.word_fourier_row_volume hl a i j F hmat]
        calc
          _ ≤ ∑ _u : Fin l.val, S := Finset.sum_le_sum fun u _ => hS _ (a u).property
          _ = l.val*S := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ (by have := l.isLt; omega)
      · rfl
    · simp

end EllipsoidFitting.Roadmap.ChainEnergy
