import graph.exact_covariance
import graph.cactus_separator
import graph.polynomial.terminal_chain

/-! # The Hermite degree carried by each occupied row of a graph word -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.RowMoments
open EllipsoidFitting.Graph Graph.BipartiteShape Graph.ProperRecursion Quantitative

theorem placed_row_total {d m : ℕ} (τ : BipartiteShape) (ht : ∀ a b, τ.index a b ≤ 2)
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) (a : Fin τ.squares) :
    (∑ t, ((τ.placedIndex ht s c (s a) t).val)) = ∑ b, τ.index a b := by
  symm
  apply Fintype.sum_of_injective c c.injective
  · intro t hout
    rw [τ.placedIndex_eq_zero_of_not_mem_circleRange ht s c _ hout]
    rfl
  · intro b
    simp only [placedIndex_apply]

/-- For an actual graph Fourier coefficient meeting the fresh row, the
total Hermite degree in that row equals the degree of a single square. -/
theorem matrixFourier_active_row_degree {d m : ℕ} (τ : BipartiteShape) (ht : ∀ a b, τ.index a b ≤ 2)
    {n : ℕ} (hdeg : ∀ a, ∑ b, τ.index a b = n) (i j : Fin d) (r : Fin m) (F : FourierIndex d m)
    (hF : τ.matrixFourier ht i j F ≠ 0) (hr : ∃ t, F r t ≠ 0) :
    ∑ t, (F r t).val = n := by
  classical
  rw [matrixFourier_coeff] at hF
  have hp : 0 < (τ.matchingLabelings ht i j F).card := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hF (by rw [hz,Nat.cast_zero])
  obtain ⟨⟨s,c⟩,hl⟩ := Finset.card_pos.mp hp
  have he : τ.placedIndex ht s c = F := (Finset.mem_filter.mp hl).2.2.2
  subst F
  obtain ⟨t,ht'⟩ := hr
  by_cases h : r ∈ Set.range s
  · obtain ⟨a,rfl⟩ := h
    exact (placed_row_total τ ht s c a).trans (hdeg a)
  · exact (ht' (τ.placedIndex_eq_zero_of_not_mem_squareRange ht s c h t)).elim

/-- Every square of every positive graph word made from encoded trees
has total Hermite degree four. -/
theorem native_word_row_degree {j : ℕ} (f : DerivationTree →₀ ℝ) (w : Fin j → f.support) :
    let T := FramedShape.chain (List.ofFn (fun h => Cactus.encode (w h).val))
    ∀ a : Fin T.toShape.squares, ∑ b, T.toShape.index a b = 4 := by
  intro T a
  have h : T.DegreeFourRows := by
    apply FramedShape.chain_degreeFourRows
    intro τ ht
    obtain ⟨h,rfl⟩ := List.mem_ofFn.mp ht
    exact Cactus.encode_degreeFourRows _
  exact h a a.isLt

end EllipsoidFitting.Roadmap.RowMoments
