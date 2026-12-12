import roadmap.critical_row_physical
import roadmap.critical_schur_boundary

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ChainEnergy

open EllipsoidFitting.Graph Quantitative ProperRecursion BipartiteShape RemainingScaffold.FreshQuadraticGate
open private Word frame parts from graph.polynomial.terminal_chain
open private deleted_entry_degree from roadmap.critical_row_fourier

private theorem deleted_entry_misses_boundary {d m : ℕ} (r : Fin (m+1))
    (f : DerivationTree →₀ ℝ) (K : ℕ) (i j : Fin d) (F : FourierIndex d (m+1))
    (hi : F r i ≠ 0) (hj : F r j ≠ 0) : deletedEntryFourier r f K i j F = 0 := by
  classical
  simp only [deletedEntryFourier,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro l hl
  have hlen : 2 ≤ l.val := (Finset.mem_filter.mp hl).2
  split
  · rename_i hpos
    rw [Finsupp.finsetSum_apply]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro w _
    simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.filter_apply,if_pos (show ∃t, F r t ≠ 0 from ⟨i,hi⟩)]
    apply mul_eq_zero_of_right
    by_contra hc
    have hm := RowMoments.matrixFourier_chain_row_misses_boundary (parts w)
      (by simpa only [parts,List.length_ofFn] using hlen)
      (TerminalChain.word_fourier_geometry hpos w).1 i j r F hc
    exact hm.elim hi hj
  · simp

/-- After the other rows are evaluated, every term of the physical
deletion in entry (i,j) has fourth Hermite degree and misses i or j. -/
theorem deleted_row_entry_support {d m : ℕ} (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (i j : Fin d) (G : FourierIndex d 1)
    (h : G ∈ (restrictToRow r v (deletedEntryFourier r f K i j)).support) :
    (∑ t, (G 0 t).val) = 4 ∧ (G 0 i = 0 ∨ G 0 j = 0) := by
  classical
  let C := deletedEntryFourier r f K i j
  obtain ⟨F,hF,hG⟩ : ∃ F ∈ C.support, (fun _ : Fin 1 => F r) = G := by
    by_contra! hn
    apply Finsupp.mem_support_iff.mp h
    change restrictToRow r v C G = 0
    simp only [restrictToRow,Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro F hF
    exact Finsupp.single_eq_of_ne (Ne.symm (hn F hF))
  subst G
  refine ⟨?_,?_⟩
  · by_contra hn
    exact Finsupp.mem_support_iff.mp hF (deleted_entry_degree r f K i j F hn)
  · by_contra! hn
    exact Finsupp.mem_support_iff.mp hF (deleted_entry_misses_boundary r f K i j F hn.1 hn.2)


end EllipsoidFitting.Roadmap.ChainEnergy
