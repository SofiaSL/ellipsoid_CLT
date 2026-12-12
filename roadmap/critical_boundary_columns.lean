import graph.exact_covariance
import graph.routes

/-! # Boundary columns of the full deleted-row Fourier coefficients

The two columns of total Hermite degree one determine the unordered pair
of matrix indices in each nonzero Fourier coefficient of a regular framed graph. -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph BipartiteShape
variable {d m : ℕ}

private theorem placed_column_total (τ : BipartiteShape) (ht : ∀ a b, τ.index a b ≤ 2)
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) (b : Fin τ.circles) :
    (∑ r, (τ.placedIndex ht s c r (c b)).val) = ∑ a, τ.index a b := by
  symm
  apply Fintype.sum_of_injective s s.injective
  · intro r hr
    rw [τ.placedIndex_eq_zero_of_not_mem_squareRange ht s c hr (c b)]
    rfl
  · intro a
    simp only [placedIndex_apply]

private theorem regular_column_total (τ : FramedShape) (hτ : τ.RegularColumns)
    (b : Fin τ.toShape.circles) :
    (∑ a, τ.toShape.index a b) = if b.val < 2 then 1 else 2 := by
  have h := hτ b.val
  have hb : b.val < τ.interior + 2 := b.isLt
  simp only [FramedShape.column,FramedShape.value,Fin.isLt,hb,and_self,ite_true] at h
  change (∑ a : Fin τ.squares, τ.edge a.val b.val) = if b.val < 2 then 1 else 2
  convert h using 1

/-- For a regular framed graph, exactly the two labelled boundaries have
total Hermite degree one in a nonzero matrix Fourier coefficient. -/
theorem matrixFourier_unit_columns (τ : FramedShape) (hτ : τ.RegularColumns)
    (ht : ∀ a b, τ.toShape.index a b ≤ 2) (i j t : Fin d) (F : FourierIndex d m)
    (hF : τ.toShape.matrixFourier ht i j F ≠ 0) :
    (∑ r, (F r t).val) = 1 ↔ t=i ∨ t=j := by
  rw [matrixFourier_coeff] at hF
  have hp : 0 < (τ.toShape.matchingLabelings ht i j F).card := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hF (by rw [hz,Nat.cast_zero])
  obtain ⟨⟨s,c⟩,hc⟩ := Finset.card_pos.mp hp
  rcases (Finset.mem_filter.mp hc).2 with ⟨hi,hj,he⟩
  subst F
  rw [←hi,←hj]
  by_cases h : t ∈ Set.range c
  · obtain ⟨b,rfl⟩ := h
    rw [placed_column_total,regular_column_total τ hτ,c.injective.eq_iff,c.injective.eq_iff]
    have h0 : τ.toShape.left.val = 0 := rfl
    have h1 : τ.toShape.right.val = 1 := rfl
    simp only [Fin.ext_iff,h0,h1]
    split_ifs <;> omega
  · have ht0 (r : Fin m) := τ.toShape.placedIndex_eq_zero_of_not_mem_circleRange ht s c r h
    have hl : t ≠ c τ.toShape.left := fun he => h ⟨_,he.symm⟩
    have hr : t ≠ c τ.toShape.right := fun he => h ⟨_,he.symm⟩
    simp [ht0]
    exact ⟨hl,hr⟩

end EllipsoidFitting.Roadmap.ChainEnergy
