import graph.exact_covariance
import graph.cactus

/-! # The two external coordinates of a joined horizontal word

In a proper concatenation the rows of the two factors have disjoint external
boundaries. Injective column labelings preserve this obstruction in every
coefficient of the native matrix. -/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Roadmap.RowMoments

open EllipsoidFitting.Graph BipartiteShape

/-- No row of a word made by joining two nonempty pieces is incident to both
external matrix boundaries. -/
theorem chain_row_misses_boundary (l : List FramedShape) (hl : 2 ≤ l.length)
    (a : Fin (FramedShape.chain l).squares) :
    let τ := (FramedShape.chain l).toShape
    τ.index a τ.left = 0 ∨ τ.index a τ.right = 0 := by
  cases l with
  | nil => simp at hl
  | cons u us =>
    cases us with
    | nil => simp at hl
    | cons t ts =>
      dsimp only
      by_cases hh : (a:ℕ) < u.squares
      · right
        change (FramedShape.join u (FramedShape.chain (t::ts))).edge a 1=0
        simp [FramedShape.join,hh]
      · left
        change (FramedShape.join u (FramedShape.chain (t::ts))).edge a 0=0
        simp [FramedShape.join,hh]

/-- Every supported matrix Fourier index of a proper horizontal chain misses
at least one of the two external coordinates in every sample row. -/
theorem matrixFourier_chain_row_misses_boundary {d m : ℕ} (l : List FramedShape) (hl : 2≤ l.length)
    (ht : ∀a b, (FramedShape.chain l).toShape.index a b≤2) (i j : Fin d) (r : Fin m)
    (F : FourierIndex d m) (hF : (FramedShape.chain l).toShape.matrixFourier ht i j F ≠ 0) :
    F r i = 0 ∨ F r j = 0 := by
  classical
  let τ := (FramedShape.chain l).toShape
  change τ.matrixFourier ht i j F ≠ 0 at hF
  rw [matrixFourier_coeff] at hF
  have hp : 0 < (τ.matchingLabelings ht i j F).card := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hF (by rw [hz,Nat.cast_zero])
  obtain ⟨⟨s,c⟩,hc⟩ := Finset.card_pos.mp hp
  rcases (Finset.mem_filter.mp hc).2 with ⟨hi,hj,eq⟩
  subst F
  by_cases h : r ∈ Set.range s
  · obtain ⟨a,rfl⟩ := h
    have hw := chain_row_misses_boundary l hl a
    change τ.index a τ.left = 0 ∨ τ.index a τ.right = 0 at hw
    rw [←hi,←hj,placedIndex_apply,placedIndex_apply]
    rcases hw with hx|hx
    · exact Or.inl (Fin.ext hx)
    · exact Or.inr (Fin.ext hx)
  · exact Or.inl (τ.placedIndex_eq_zero_of_not_mem_squareRange ht s c h i)

end EllipsoidFitting.Roadmap.RowMoments

namespace EllipsoidFitting.Roadmap.RowMoments
open EllipsoidFitting.Graph Quantitative

private def boundarySimple (τ : FramedShape) (b : ℕ) : Prop :=
  ∀ s, τ.edge s b ≠ 0 → ∀ c, τ.edge s c ≤ 1

private theorem wrap_boundarySimple (τ : FramedShape) {b : ℕ} (hb : b<2) :
    boundarySimple τ.wrap b := by
  intro s hs c
  by_cases h : s=0
  · subst s
    simp only [FramedShape.wrap,ite_true]
    split_ifs <;> omega
  · have h0 : τ.wrap.edge s b=0 := by simp [FramedShape.wrap,h,Nat.not_le.mpr hb]
    exact (hs h0).elim

private theorem encode_boundarySimple {t : DerivationTree} (ht : t ≠ .node 0 []) {b : ℕ} (hb : b<2) :
    boundarySimple (Cactus.encode t) b := by
  cases t with
  | node k l =>
    cases k with
    | succ k =>
      rw [Cactus.encode,FramedShape.stem]
      exact wrap_boundarySimple _ hb
    | zero =>
      cases l with
      | nil => exact (ht rfl).elim
      | cons u us =>
        rw [Cactus.encode,List.map_cons,FramedShape.stem,FramedShape.terminal]
        exact wrap_boundarySimple _ hb

private theorem join_left_boundarySimple (τ σ : FramedShape) (hh : boundarySimple τ 0) :
    boundarySimple (FramedShape.join τ σ) 0 := by
  intro s hs c
  by_cases h : s<τ.squares
  · have hw : τ.edge s 0 ≠ 0 := by
      intro hz
      exact hs (by simp [FramedShape.join,h,FramedShape.value,hz])
    have hval (c) : τ.value s c ≤ 1 := by
      unfold FramedShape.value
      split_ifs
      · exact hh s hw c
      · omega
    simp only [FramedShape.join,h,ite_true]
    split_ifs <;> first | exact hval _ | omega
  · exact (hs (by simp [FramedShape.join,h])).elim

private theorem join_right_boundarySimple (τ σ : FramedShape) (hh : boundarySimple σ 1) :
    boundarySimple (FramedShape.join τ σ) 1 := by
  intro s hs c
  by_cases h : s<τ.squares
  · exact (hs (by simp [FramedShape.join,h])).elim
  · have hw : σ.edge (s-τ.squares) 1 ≠ 0 := by
      intro hz
      exact hs (by simp [FramedShape.join,h,FramedShape.value,hz])
    have hval (c) : σ.value (s-τ.squares) c ≤ 1 := by
      unfold FramedShape.value
      split_ifs
      · exact hh _ hw c
      · omega
    simp only [FramedShape.join,h,ite_false]
    split_ifs <;> first | exact hval _ | omega

private theorem chain_right_boundarySimple (l : List FramedShape) (τ : FramedShape) (h : boundarySimple τ 1) :
    boundarySimple (FramedShape.chain (l++[τ])) 1 := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    cases l with
    | nil => exact join_right_boundarySimple _ _ ih
    | cons b l => exact join_right_boundarySimple _ _ ih

/-- A repeated incidence in a row touching the left exterior coordinate
forces the first native tree to be the single undecorated leaf. -/
theorem left_external_double_forces_leaf (t : DerivationTree) (l : List FramedShape) (s c : ℕ)
    (hb : (FramedShape.chain ((Cactus.encode t)::l)).edge s 0 ≠ 0)
    (hh : 2 ≤ (FramedShape.chain ((Cactus.encode t)::l)).edge s c) : t = .node 0 [] := by
  by_contra ht
  have hleft := encode_boundarySimple ht (by decide : 0<2)
  have h : boundarySimple (FramedShape.chain ((Cactus.encode t)::l)) 0 := by
    cases l with
    | nil => exact hleft
    | cons u us => exact join_left_boundarySimple _ _ hleft
  have := h s hb c
  omega

/-- At the right exterior coordinate a repeated incidence likewise forces
the final native tree to be the single undecorated leaf. -/
theorem right_external_double_forces_leaf (l : List FramedShape) (t : DerivationTree) (s c : ℕ)
    (hb : (FramedShape.chain (l++[Cactus.encode t])).edge s 1 ≠ 0)
    (hh : 2 ≤ (FramedShape.chain (l++[Cactus.encode t])).edge s c) : t = .node 0 [] := by
  by_contra ht
  have h := chain_right_boundarySimple l _ (encode_boundarySimple ht (by decide : 1<2))
  have := h s hb c
  omega

end EllipsoidFitting.Roadmap.RowMoments
