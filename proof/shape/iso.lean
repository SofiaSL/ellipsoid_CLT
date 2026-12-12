import proof.geometric.word_traversal
import graph.compressed.mp_inverse_identity

/-!
# Shape isomorphisms, transposes and the framed renumbering

The traversal-free weight `shapeWeight d γ σ = d^{e(σ)} γ^{sq(σ)/2} √(∏ index!)`. Transposition
exchanges the boundary circles and keeps the graph, so traversals, active degrees, admissibility and
weights carry over to `σᵀ`. A shape with distinct boundary circles is isomorphic to a framed shape
with boundary `0, 1` (`toFramedIso`) and has an off-diagonal matrix; equal boundary columns give a
symmetric matrix. Admissibility, degree and index bounds, sizes and weights are isomorphism
invariants, and an isomorphism transports a traversal without new exceptional vertices or roots.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace GeometricWord

/-- The traversal-free geometric weight `d^{e(σ)} γ^{sq(σ)/2} √(∏ index!)`, with
`2e(σ) = twiceExponent σ`. -/
noncomputable def shapeWeight (d : ℕ) (γ : ℝ) (σ : BipartiteShape) : ℝ :=
  (d : ℝ) ^ ((twiceExponent σ : ℝ) / 2) *
    (γ ^ ((σ.squares : ℝ) / 2) * Real.sqrt (hermiteFactorialWeight σ))

/-- The traversal-free weight is nonnegative for `γ ≥ 0`. -/
theorem shapeWeight_nonneg (d : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (σ : BipartiteShape) :
    0 ≤ shapeWeight d γ σ :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg (Real.rpow_nonneg hγ _) (Real.sqrt_nonneg _))

/-- Transposition does not change the graph. -/
theorem adjacent_transpose_iff (σ : BipartiteShape) (x y : σ.Vertex) :
    σ.transpose.Adjacent x y ↔ σ.Adjacent x y := by
  rcases x with a | c <;> rcases y with b | e <;> exact Iff.rfl

/-- A traversal of `σ` is a traversal of `σᵀ` (same graph, boundary exchanged). -/
def Traversal.transpose {σ : BipartiteShape} (T : Traversal σ) : Traversal σ.transpose where
  roots := T.roots
  rank := T.rank
  rank_injective := T.rank_injective
  parent := T.parent
  parent_adj := fun x hx => (adjacent_transpose_iff σ _ _).2 (T.parent_adj x hx)
  parent_lt := T.parent_lt

/-- Transposition does not change active degrees. -/
theorem activeDegree_transpose (σ : BipartiteShape) (x : σ.Vertex) :
    activeDegree σ.transpose x = activeDegree σ x := by
  unfold activeDegree
  refine Finset.card_equiv (Equiv.refl _) (fun y => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact adjacent_transpose_iff σ x y

/-- The transposed traversal has the same later degrees. -/
private theorem Traversal.laterDegree_transpose {σ : BipartiteShape} (T : Traversal σ)
    (u : σ.Vertex) : T.transpose.laterDegree u = T.laterDegree u := by
  unfold Traversal.laterDegree
  refine Finset.card_equiv (Equiv.refl _) (fun y => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr (adjacent_transpose_iff σ u y) Iff.rfl

/-- The transposed traversal has the same branching factors. -/
private theorem Traversal.branching_transpose {σ : BipartiteShape} (T : Traversal σ)
    (u : σ.Vertex) : T.transpose.branching u = T.branching u := by
  have hc : T.transpose.childCount u = T.childCount u := rfl
  unfold Traversal.branching
  rw [T.laterDegree_transpose, hc]

/-- The transposed traversal has the same exceptional vertices. -/
private theorem Traversal.isExceptional_transpose {σ : BipartiteShape} (T : Traversal σ)
    (u : σ.Vertex) : T.transpose.IsExceptional u ↔ T.IsExceptional u := by
  have h1 := Traversal.isExceptional_iff T.transpose u
  have h2 := Traversal.isExceptional_iff T u
  have hth : Traversal.threshold (τ := σ.transpose) u = Traversal.threshold (τ := σ) u := by
    cases u <;> rfl
  rw [T.branching_transpose, hth] at h1
  exact h1.trans h2.symm

/-- A traversal and its transpose have the same later degrees and child counts, hence the same
number of exceptional vertices. -/
theorem Traversal.exceptionalCount_transpose {σ : BipartiteShape} (T : Traversal σ) :
    T.transpose.exceptionalCount = T.exceptionalCount := by
  unfold Traversal.exceptionalCount
  refine Finset.card_equiv (Equiv.refl _) (fun u => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact T.isExceptional_transpose u

/-- The transpose of an admissible shape is admissible (`Reach` is symmetric). -/
theorem admissible_transpose {σ : BipartiteShape} (hσ : Admissible σ) :
    Admissible σ.transpose := by
  have key : ∀ {c : Fin σ.circles}, Reach σ c → Reach σ.transpose c →
      Reach σ.transpose σ.left := by
    intro c h
    induction h with
    | base => exact id
    | step s _ h1 h2 ih => exact fun h' => ih (Reach.step (τ := σ.transpose) s h' h2 h1)
  exact ⟨hσ.square_active, hσ.circle_active, key hσ.connected (Reach.base (τ := σ.transpose))⟩

/-- The weight does not see the boundary, so transposition keeps it. -/
theorem shapeWeight_transpose (d : ℕ) (γ : ℝ) (σ : BipartiteShape) :
    shapeWeight d γ σ.transpose = shapeWeight d γ σ := rfl

end GeometricWord

namespace BipartiteShape

/-- A shape with distinct boundary circles has at least two circles. -/
theorem two_le_circles (σ : BipartiteShape) (h : σ.left ≠ σ.right) : 2 ≤ σ.circles := by
  have h1 := σ.left.isLt
  have h2 := σ.right.isLt
  have h3 := Fin.val_ne_of_ne h
  omega

/-- A circle permutation sending the boundary to `0, 1` (the identity if `left = right`). -/
noncomputable def framePerm (σ : BipartiteShape) : Equiv.Perm (Fin σ.circles) :=
  if h : σ.left ≠ σ.right then
    (Equiv.swap σ.left ⟨0, by have := σ.two_le_circles h; omega⟩).trans
      (Equiv.swap (Equiv.swap σ.left ⟨0, by have := σ.two_le_circles h; omega⟩ σ.right)
        ⟨1, by have := σ.two_le_circles h; omega⟩)
  else Equiv.refl _

/-- The renumbering sends the left boundary circle to `0`. -/
theorem framePerm_left (σ : BipartiteShape) (h : σ.left ≠ σ.right) :
    (σ.framePerm σ.left).val = 0 := by
  have h2 := σ.two_le_circles h
  have hne : Equiv.swap σ.left ⟨0, by omega⟩ σ.right ≠ ⟨0, by omega⟩ := by
    intro he
    apply h
    have := (Equiv.swap σ.left ⟨0, by omega⟩).injective
      (he.trans (Equiv.swap_apply_left σ.left ⟨0, by omega⟩).symm)
    exact this.symm
  simp only [framePerm, ne_eq, h, not_false_eq_true, dite_true, Equiv.trans_apply,
    Equiv.swap_apply_left]
  rw [Equiv.swap_apply_of_ne_of_ne hne.symm (by simp [Fin.ext_iff])]

/-- The renumbering sends the right boundary circle to `1`. -/
theorem framePerm_right (σ : BipartiteShape) (h : σ.left ≠ σ.right) :
    (σ.framePerm σ.right).val = 1 := by
  simp only [framePerm, ne_eq, h, not_false_eq_true, dite_true, Equiv.trans_apply,
    Equiv.swap_apply_left]

/-- The framed shape with the same graph, the boundary renumbered to `0, 1`. -/
noncomputable def toFramed (σ : BipartiteShape) : FramedShape where
  squares := σ.squares
  interior := σ.circles - 2
  edge s c := if hs : s < σ.squares then if hc : c < σ.circles then
      σ.index ⟨s, hs⟩ (σ.framePerm.symm ⟨c, hc⟩) else 0 else 0

/-- With distinct boundary circles the renumbering keeps the number of circles. -/
theorem toFramed_circles (σ : BipartiteShape) (h : σ.left ≠ σ.right) :
    σ.toFramed.toShape.circles = σ.circles := by
  have := σ.two_le_circles h
  show σ.circles - 2 + 2 = σ.circles
  omega

/-- The renumbering is a boundary-preserving isomorphism. -/
noncomputable def toFramedIso (σ : BipartiteShape) (h : σ.left ≠ σ.right) :
    Iso σ.toFramed.toShape σ where
  square := Equiv.refl _
  circle := (finCongr (σ.toFramed_circles h)).trans σ.framePerm.symm
  left := by
    rw [Equiv.trans_apply, Equiv.symm_apply_eq]
    exact Fin.ext (σ.framePerm_left h).symm
  right := by
    rw [Equiv.trans_apply, Equiv.symm_apply_eq]
    exact Fin.ext (σ.framePerm_right h).symm
  edge a b := by
    show σ.index a (σ.framePerm.symm (finCongr (σ.toFramed_circles h) b)) =
      σ.toFramed.edge a.val b.val
    have hb : b.val < σ.circles := (σ.toFramed_circles h) ▸ b.isLt
    have ha : a.val < σ.squares := a.isLt
    simp only [toFramed, ha, hb, dite_true]
    rfl

/-- A shape whose two boundary circles have the same incidences has a symmetric matrix. -/
theorem matrix_isSymm_of_index_left_eq (σ : BipartiteShape)
    (h : ∀ s, σ.index s σ.left = σ.index s σ.right) {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    (σ.matrix v).IsSymm := by
  refine σ.matrix_isSymm
    { square := Equiv.refl _, circle := Equiv.swap σ.left σ.right,
      left := Equiv.swap_apply_left _ _, right := Equiv.swap_apply_right _ _,
      edge := fun s c => ?_ } v
  change σ.index s (Equiv.swap σ.left σ.right c) = σ.index s c
  by_cases h0 : c = σ.left
  · rw [h0, Equiv.swap_apply_left]
    exact (h s).symm
  by_cases h1 : c = σ.right
  · rw [h1, Equiv.swap_apply_right]
    exact h s
  · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]

/-- A shape with distinct boundary circles has an off-diagonal matrix (labelings are injective). -/
theorem offdiagProjection_matrix (σ : BipartiteShape) (h : σ.left ≠ σ.right) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    CompressedLiftGram.offdiagProjection d (σ.matrix v) = σ.matrix v := by
  ext i j
  rw [CompressedLiftGram.offdiagProjection_apply]
  show (if i = j then 0 else σ.matrix v i j) = σ.matrix v i j
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    subst hij
    symm
    unfold BipartiteShape.matrix
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro c _
    apply ite_eq_right
    intro hc
    exact absurd (c.injective (hc.1.trans hc.2.symm)) h
  · rw [ite_eq_right hij]

namespace Iso

/-- The vertex bijection of an isomorphism. -/
def vertexEquiv {τ σ : BipartiteShape} (e : Iso τ σ) : τ.Vertex ≃ σ.Vertex :=
  Equiv.sumCongr e.square e.circle

/-- An isomorphism preserves adjacency. -/
theorem adjacent_vertexEquiv {τ σ : BipartiteShape} (e : Iso τ σ) (x y : τ.Vertex) :
    σ.Adjacent (e.vertexEquiv x) (e.vertexEquiv y) ↔ τ.Adjacent x y := by
  rcases x with a | b <;> rcases y with a' | b'
  · exact Iff.rfl
  · show σ.index (e.square a) (e.circle b') ≠ 0 ↔ τ.index a b' ≠ 0
    rw [e.edge]
  · show σ.index (e.square a') (e.circle b) ≠ 0 ↔ τ.index a' b ≠ 0
    rw [e.edge]
  · exact Iff.rfl

/-- Admissibility is an isomorphism invariant. -/
theorem admissible {τ σ : BipartiteShape} (e : Iso τ σ) (hτ : GeometricWord.Admissible τ) :
    GeometricWord.Admissible σ := by
  have hreach : ∀ {c : Fin τ.circles}, GeometricWord.Reach τ c →
      GeometricWord.Reach σ (e.circle c) := by
    intro c h
    induction h with
    | base => rw [e.left]; exact .base
    | step s _ h1 h2 ih =>
      refine .step (e.square s) ih ?_ ?_
      · rw [e.edge]; exact h1
      · rw [e.edge]; exact h2
  refine ⟨fun s => ?_, fun c => ?_, e.right ▸ hreach hτ.connected⟩
  · obtain ⟨c, hc⟩ := hτ.square_active (e.square.symm s)
    refine ⟨e.circle c, ?_⟩
    have h := e.edge (e.square.symm s) c
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    exact hc
  · obtain ⟨s, hs⟩ := hτ.circle_active (e.circle.symm c)
    refine ⟨e.square s, ?_⟩
    have h := e.edge s (e.circle.symm c)
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    exact hs

/-- A bound on the active degrees is an isomorphism invariant. -/
theorem activeDegree_le {τ σ : BipartiteShape} (e : Iso τ σ) {Δ : ℕ}
    (h : ∀ x, GeometricWord.activeDegree τ x ≤ Δ) : ∀ y, GeometricWord.activeDegree σ y ≤ Δ := by
  intro y
  have key : GeometricWord.activeDegree σ y =
      GeometricWord.activeDegree τ (e.vertexEquiv.symm y) := by
    unfold GeometricWord.activeDegree
    refine Finset.card_equiv e.vertexEquiv.symm (fun z => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← e.adjacent_vertexEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [key]
  exact h _

/-- A bound on the indices is an isomorphism invariant. -/
theorem index_le {τ σ : BipartiteShape} (e : Iso τ σ) {I : ℕ} (h : ∀ s c, τ.index s c ≤ I) :
    ∀ s c, σ.index s c ≤ I := by
  intro s c
  have he := e.edge (e.square.symm s) (e.circle.symm c)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
  rw [he]
  exact h _ _

/-- Isomorphic shapes have the same number of squares. -/
private theorem squares_eq {τ σ : BipartiteShape} (e : Iso τ σ) : τ.squares = σ.squares := by
  simpa using Fintype.card_congr e.square

/-- Isomorphic shapes have the same number of circles. -/
private theorem circles_eq {τ σ : BipartiteShape} (e : Iso τ σ) : τ.circles = σ.circles := by
  simpa using Fintype.card_congr e.circle

/-- Isomorphic shapes have the same weight. -/
theorem shapeWeight_eq {τ σ : BipartiteShape} (e : Iso τ σ) (d : ℕ) (γ : ℝ) :
    GeometricWord.shapeWeight d γ τ = GeometricWord.shapeWeight d γ σ := by
  have htot : GeometricWord.totalIndex τ = GeometricWord.totalIndex σ := by
    unfold GeometricWord.totalIndex
    apply Fintype.sum_equiv e.square
    intro a
    apply Fintype.sum_equiv e.circle
    intro b
    exact (e.edge a b).symm
  have hherm : GeometricWord.hermiteFactorialWeight τ =
      GeometricWord.hermiteFactorialWeight σ := by
    unfold GeometricWord.hermiteFactorialWeight
    apply Fintype.prod_equiv e.square
    intro a
    apply Fintype.prod_equiv e.circle
    intro b
    rw [e.edge a b]
  have htw : GeometricWord.twiceExponent τ = GeometricWord.twiceExponent σ := by
    unfold GeometricWord.twiceExponent
    rw [e.squares_eq, e.circles_eq, htot]
  unfold GeometricWord.shapeWeight
  rw [htw, hherm, e.squares_eq]

end Iso

end BipartiteShape

namespace GeometricWord

/-- An isomorphism as a transfer: every vertex is old and no edge changes. -/
def isoTransfer {τ σ : BipartiteShape} (e : BipartiteShape.Iso τ σ) : Transfer τ σ where
  old w := some (e.vertexEquiv.symm w)
  old_inj := by
    intro w w' v h h'
    exact e.vertexEquiv.symm.injective ((Option.some.inj h).trans (Option.some.inj h').symm)
  old_kind := by
    intro w v h
    obtain rfl := Option.some.inj h
    rcases w with a | b <;> exact Iff.rfl

/-- There are no new vertices. -/
def isoNewData {τ σ : BipartiteShape} (e : BipartiteShape.Iso τ σ) :
    (isoTransfer e).NewData where
  rank _ := 0
  parent _ := none
  rank_inj := fun _ _ hw => absurd hw (Option.some_ne_none _)
  parent_adj := fun _ _ _ h => absurd h (Option.some_ne_none _).symm
  parent_lt := fun _ _ _ h => absurd h (Option.some_ne_none _).symm

/-- A traversal transported along an isomorphism. -/
noncomputable def Traversal.ofIso {τ σ : BipartiteShape} (T : Traversal τ)
    (e : BipartiteShape.Iso τ σ) : Traversal σ :=
  T.transfer (isoTransfer e) (isoNewData e)

/-- Transport along an isomorphism changes no vertex, so the exceptional count does not grow. -/
theorem Traversal.ofIso_exceptionalCount_le {τ σ : BipartiteShape} (T : Traversal τ)
    (e : BipartiteShape.Iso τ σ) : (T.ofIso e).exceptionalCount ≤ T.exceptionalCount := by
  have hc : (isoTransfer e).changed = ∅ := by
    rw [Transfer.changed, Finset.filter_eq_empty_iff]
    rintro w - (h | ⟨u, hadj, hno⟩)
    · exact Option.some_ne_none _ h
    · apply hno
      refine ⟨e.vertexEquiv.symm w, e.vertexEquiv.symm u, rfl, rfl, ?_⟩
      rw [← e.adjacent_vertexEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hadj
  have h := (isoTransfer e).transfer_exceptionalCount_le T (isoNewData e)
  rw [hc, Finset.filter_empty, Finset.card_empty, Nat.add_zero] at h
  exact h

/-- Transport along an isomorphism orphans no vertex, so the number of roots does not grow. -/
theorem Traversal.ofIso_roots_card_le {τ σ : BipartiteShape} (T : Traversal τ)
    (e : BipartiteShape.Iso τ σ) : (T.ofIso e).roots.card ≤ T.roots.card := by
  have h := (isoTransfer e).transfer_roots_card_le T (isoNewData e)
  have h1 : (isoTransfer e).orphans T = ∅ := by
    rw [Transfer.orphans, Finset.filter_eq_empty_iff]
    rintro w - ⟨v, hv, hvr, hk⟩
    apply hk
    obtain rfl := Option.some.inj hv
    refine ⟨e.vertexEquiv.symm w, e.vertexEquiv (T.parent (e.vertexEquiv.symm w)), rfl, hvr,
      ?_, ?_⟩
    · show some (e.vertexEquiv.symm (e.vertexEquiv _)) = some _
      rw [Equiv.symm_apply_apply]
    · have hadj := T.parent_adj _ hvr
      rw [← e.adjacent_vertexEquiv, Equiv.apply_symm_apply] at hadj
      exact hadj
  have h2 : Finset.univ.filter (fun w => (isoTransfer e).old w = none ∧
      (isoNewData e).parent w = none) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro w - ⟨hw, -⟩
    exact Option.some_ne_none _ hw
  rw [h1, h2, Finset.card_empty, Nat.add_zero] at h
  exact h

end GeometricWord

end EllipsoidFitting.Graph
