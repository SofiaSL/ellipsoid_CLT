import graph.polynomial.horizontal.fourier_contraction

/-! # Total word cost in a physical Hermite array

An injectively labeled word has one occupied physical row for every row
of its underlying shape. The array therefore records its total child cost. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open BipartiteShape Quantitative ProperRecursion
open private entryKernel from graph.polynomial.horizontal.fourier_contraction

/-- The number of original sample rows is read from the physical Hermite array. -/
noncomputable def rowVolume {d m : ℕ} (F : FourierIndex d m) : ℕ :=
  (Finset.univ.filter (fun r => ∃c,F r c≠0)).card

theorem placed_row_volume {d m : ℕ} (τ : BipartiteShape) (h : ∀x y,τ.index x y≤2)
    (hr : ∀x,∃y,τ.index x y≠0) (L : τ.Labeling d m) :
    rowVolume (τ.placedIndex h L.1 L.2)=τ.squares := by
  have he : Finset.univ.filter (fun r => ∃c,τ.placedIndex h L.1 L.2 r c≠0) = Finset.univ.map L.1 := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · rintro ⟨c,hc⟩
      by_contra! hn
      exact hc (τ.placedIndex_eq_zero_of_not_mem_squareRange h L.1 L.2 (by simpa [Set.mem_range] using hn) c)
    · rintro ⟨a,rfl⟩
      obtain ⟨c,hc⟩ := hr a
      exact ⟨L.2 c,by rw [placedIndex_apply];exact fun he => hc (congrArg Fin.val he)⟩
  simp [rowVolume,he]

/-- A nonzero Fourier coefficient uses exactly all the sample rows of
the underlying shape if each of those rows is incident. -/
theorem matrixFourier_row_volume {d m : ℕ} (τ : BipartiteShape) (h : ∀x y,τ.index x y≤2)
    (hr : ∀x,∃y,τ.index x y≠0) (a b : Fin d) (F : FourierIndex d m)
    (hn : τ.matrixFourier h a b F≠0) : rowVolume F=τ.squares := by
  rw [matrixFourier_coeff] at hn
  obtain ⟨L,hL⟩ := Finset.card_ne_zero.mp (by exact_mod_cast hn : (τ.matchingLabelings h a b F).card≠0)
  rw [←(Finset.mem_filter.mp hL).2.2.2]
  exact placed_row_volume τ h hr L

theorem word_fourier_row_volume {d m j : ℕ} {f : DerivationTree →₀ ℝ} (hj : 0< j)
    (w : Fin j → f.support) (a b : Fin d) (F : FourierIndex d m)
    (hn : (wordShape w).matrixFourier (TerminalChain.word_fourier_geometry hj w).1 a b F≠0) :
    rowVolume F=∑l,(w l).val.cost := by
  have g := TerminalChain.word_fourier_geometry hj w
  exact (matrixFourier_row_volume (wordShape w) g.1 g.2.1 a b F hn).trans g.2.2.2.1

/-- Selecting a whole word by its actual total cost commutes exactly with
the signed Fourier sum. Therefore physical table profiles can impose a
total-cost cutoff after all word coefficients have already been combined. -/
theorem word_cost_filter_commutes {d m j : ℕ} {f : DerivationTree →₀ ℝ} (hj : 0< j)
    (v : (Fin j → f.support) → ℝ) (P : ℕ → Prop) (F : FourierIndex d m) :
    groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1)
      (fun w => if P (∑l,(w l).val.cost) then v w else 0) F =
    if P (rowVolume F) then groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1) v F else 0 := by
  let g := fun w : Fin j → f.support => (TerminalChain.word_fourier_geometry hj w).1
  have term (w : Fin j → f.support) (a b : Fin d) :
      (if P (∑l,(w l).val.cost) then v w else 0)*(wordShape w).matrixFourier (g w) a b F =
      if P (rowVolume F) then v w*(wordShape w).matrixFourier (g w) a b F else 0 := by
    by_cases hz : (wordShape w).matrixFourier (g w) a b F=0
    · simp [hz]
    · rw [word_fourier_row_volume hj w a b F hz]
      split_ifs <;> simp
  unfold groupKernel entryKernel
  simp_rw [term]
  split_ifs with hh <;> simp [hh]

end EllipsoidFitting.Graph.HorizontalPins
