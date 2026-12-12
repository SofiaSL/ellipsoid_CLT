import proof.shape.surgery
import proof.geometric.word_branch

/-!
# Extension transfer

This module collects the following parts, each in its own section:

- `isolated_extension`: Isolated extensions of a Fourier shape
- `extension_transfer`: Local row surgery after an isolated extension
-/

/-! ## `isolated_extension` -/

section

/-! # Isolated extensions of a Fourier shape

An isolated extension embeds all old vertices and all old indices exactly.
Every other vertex has no incident edge. The boundary may be redesignated.
This separates the unchanged source graph from later local row surgery.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BipartiteShape

structure IsolatedExtension (τ ρ : BipartiteShape) where
  square : Fin τ.squares ↪ Fin ρ.squares
  circle : Fin τ.circles ↪ Fin ρ.circles
  index_eq : ∀ u w, ρ.index (square u) (circle w) = τ.index u w
  edge_origin : ∀ u w, ρ.index u w ≠ 0 →
    ∃ a c, square a = u ∧ circle c = w

namespace IsolatedExtension

variable {τ ρ : BipartiteShape}

def refl (τ : BipartiteShape) : IsolatedExtension τ τ where
  square := Function.Embedding.refl _
  circle := Function.Embedding.refl _
  index_eq _ _ := rfl
  edge_origin u w _ := ⟨u, w, rfl, rfl⟩

/-- Postcomposing with a new isolated square preserves the old graph. -/
def addSquare (e : IsolatedExtension τ ρ) : IsolatedExtension τ ρ.addSquare where
  square := e.square.trans ⟨Fin.succ, Fin.succ_injective _⟩
  circle := e.circle
  index_eq u w := e.index_eq u w
  edge_origin u w hu := by
    have hne : u ≠ (0 : Fin (ρ.squares + 1)) := by
      intro h
      subst u
      exact hu rfl
    obtain ⟨u, rfl⟩ := (Fin.exists_succ_eq (n := ρ.squares)).mpr hne
    obtain ⟨a, c, ha, hc⟩ := e.edge_origin u w hu
    exact ⟨a, c, congrArg Fin.succ ha, hc⟩

/-- Postcomposing with a new isolated circle preserves the old graph. -/
def addCircle (e : IsolatedExtension τ ρ) : IsolatedExtension τ ρ.addCircle where
  square := e.square
  circle := e.circle.trans ⟨Fin.succ, Fin.succ_injective _⟩
  index_eq u w := e.index_eq u w
  edge_origin u w hu := by
    have hne : w ≠ (0 : Fin (ρ.circles + 1)) := by
      intro h
      subst w
      exact hu rfl
    obtain ⟨w, rfl⟩ := (Fin.exists_succ_eq (n := ρ.circles)).mpr hne
    obtain ⟨a, c, ha, hc⟩ := e.edge_origin u w hu
    exact ⟨a, c, ha, congrArg Fin.succ hc⟩

def withBoundary (e : IsolatedExtension τ ρ) (L R : Fin ρ.circles) :
    IsolatedExtension τ (ρ.withBoundary L R) where
  square := e.square
  circle := e.circle
  index_eq := e.index_eq
  edge_origin := e.edge_origin

def vertex (e : IsolatedExtension τ ρ) : τ.Vertex ↪ ρ.Vertex :=
  e.square.sumMap e.circle

@[simp] theorem vertex_inl (e : IsolatedExtension τ ρ) (u : Fin τ.squares) :
    e.vertex (.inl u) = .inl (e.square u) := rfl
@[simp] theorem vertex_inr (e : IsolatedExtension τ ρ) (w : Fin τ.circles) :
    e.vertex (.inr w) = .inr (e.circle w) := rfl
@[simp] theorem vertex_isLeft (e : IsolatedExtension τ ρ) (v : τ.Vertex) :
    (e.vertex v).isLeft = v.isLeft := by cases v <;> rfl

/-- The partial inverse marks exactly the added vertices as new. -/
noncomputable def old (e : IsolatedExtension τ ρ) : ρ.Vertex → Option τ.Vertex :=
  Function.partialInv e.vertex

theorem old_eq_some_iff (e : IsolatedExtension τ ρ) (x : ρ.Vertex) (v : τ.Vertex) :
    e.old x = some v ↔ e.vertex v = x := e.vertex.injective.isPartialInv v x

@[simp] theorem old_vertex (e : IsolatedExtension τ ρ) (v : τ.Vertex) :
    e.old (e.vertex v) = some v := (e.old_eq_some_iff _ _).mpr rfl

theorem old_eq_none_iff (e : IsolatedExtension τ ρ) (x : ρ.Vertex) :
    e.old x = none ↔ x ∉ Set.range e.vertex := by
  constructor
  · intro hx ⟨v, hv⟩
    rw [← hv, old_vertex] at hx
    cases hx
  · intro hx
    cases ho : e.old x with
    | none => rfl
    | some v => exact (hx ⟨v, (e.old_eq_some_iff x v).mp ho⟩).elim

theorem adjacent_vertex_iff (e : IsolatedExtension τ ρ) (v w : τ.Vertex) :
    ρ.Adjacent (e.vertex v) (e.vertex w) ↔ τ.Adjacent v w := by
  rcases v with a | c <;> rcases w with b | d
  · exact Iff.rfl
  · change ρ.index (e.square a) (e.circle d) ≠ 0 ↔ τ.index a d ≠ 0
    rw [e.index_eq]
  · change ρ.index (e.square b) (e.circle c) ≠ 0 ↔ τ.index b c ≠ 0
    rw [e.index_eq]
  · exact Iff.rfl

/-- Every edge of the extension is the image of an old edge. -/
theorem exists_old_of_adjacent (e : IsolatedExtension τ ρ) (x y : ρ.Vertex)
    (hxy : ρ.Adjacent x y) :
    ∃ v w, e.old x = some v ∧ e.old y = some w ∧ τ.Adjacent v w := by
  rcases x with a | c <;> rcases y with b | d
  · exact hxy.elim
  · obtain ⟨a', d', ha, hd⟩ := e.edge_origin a d hxy
    subst a
    subst d
    exact ⟨.inl a', .inr d', e.old_vertex (.inl a'), e.old_vertex (.inr d'),
      (e.adjacent_vertex_iff _ _).mp hxy⟩
  · obtain ⟨b', c', hb, hc⟩ := e.edge_origin b c hxy
    subst b
    subst c
    exact ⟨.inr c', .inl b', e.old_vertex (.inr c'), e.old_vertex (.inl b'),
      (e.adjacent_vertex_iff _ _).mp hxy⟩
  · exact hxy.elim

/-- The number of new vertices is precisely the increase in the vertex count. -/
theorem card_new (e : IsolatedExtension τ ρ) :
    (Finset.univ.filter fun x => e.old x = none).card = ρ.vertexCount - τ.vertexCount := by
  have he : (Finset.univ.filter fun x => e.old x = none) =
      Finset.univ \ (Finset.univ.map e.vertex) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, old_eq_none_iff,
      Finset.mem_sdiff, Finset.mem_map]
    simp only [Set.mem_range ]
  rw [he, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map]
  simp only [Finset.card_univ, Vertex, Fintype.card_sum, Fintype.card_fin, vertexCount]

end IsolatedExtension
end EllipsoidFitting.Graph.BipartiteShape

end

/-! ## `extension_transfer` -/

section

/-!
# Local row surgery after an isolated extension

Only the replaced square and the finite support of the row change are touched.
Boundary coverage is explicit: an isolated fresh boundary survives pruning, so
both target boundaries are included in the support used for the cost bound.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BipartiteShape.IsolatedExtension

open GeometricWord GeometricWord.BranchWeighted

variable {τ ρ : BipartiteShape}

noncomputable def rowSurgeryTransfer (e : IsolatedExtension τ ρ)
    (u : Fin ρ.squares) (r : Fin ρ.circles → ℕ) : Transfer τ (ρ.setRow u r).prune where
  old w := e.old (pruneVertexEquiv (ρ.setRow u r) w).1
  old_inj := by
    intro w w' v hw hw'
    apply (pruneVertexEquiv (ρ.setRow u r)).injective
    exact Subtype.ext (((e.old_eq_some_iff _ _).mp hw).symm.trans
      ((e.old_eq_some_iff _ _).mp hw'))
  old_kind := by
    intro w v hw
    have h1 := (e.old_eq_some_iff _ _).mp hw
    have hk : v.isLeft = w.isLeft := by
      rw [← e.vertex_isLeft v, h1]
      exact pruneVertexEquiv_isLeft _ _
    exact Iff.of_eq (congrArg (· = true) hk)

def rawTouched (ρ : BipartiteShape) (u : Fin ρ.squares) (S : Finset (Fin ρ.circles)) :
    Finset ρ.Vertex := insert (.inl u) (S.image Sum.inr)

noncomputable def rowTouched (ρ : BipartiteShape) (u : Fin ρ.squares)
    (r : Fin ρ.circles → ℕ) (S : Finset (Fin ρ.circles)) : Finset (ρ.setRow u r).prune.Vertex :=
  Finset.univ.filter fun w => (pruneVertexEquiv (ρ.setRow u r) w).1 ∈ rawTouched ρ u S

theorem card_rowTouched_le (ρ : BipartiteShape) (u : Fin ρ.squares)
    (r : Fin ρ.circles → ℕ) (S : Finset (Fin ρ.circles)) :
    (rowTouched ρ u r S).card ≤ 1 + S.card := by
  have hc : (rawTouched ρ u S).card ≤ 1 + S.card := by
    unfold rawTouched
    have h1 := Finset.card_insert_le (Sum.inl u : ρ.Vertex) (S.image Sum.inr)
    have h2 := Finset.card_image_le (s := S) (f := (Sum.inr : Fin ρ.circles → ρ.Vertex))
    omega
  apply le_trans ?_ hc
  refine Finset.card_le_card_of_injOn (fun w => (pruneVertexEquiv (ρ.setRow u r) w).1) ?_ ?_
  · intro w hw
    exact (Finset.mem_filter.mp hw).2
  · intro w _ w' _ h
    exact (pruneVertexEquiv (ρ.setRow u r)).injective (Subtype.ext h)

theorem not_rawTouched_inl (ρ : BipartiteShape) (u a : Fin ρ.squares)
    (S : Finset (Fin ρ.circles)) (h : Sum.inl a ∉ rawTouched ρ u S) : a ≠ u := by
  intro ha
  apply h
  exact Finset.mem_insert.mpr (Or.inl (congrArg Sum.inl ha))

theorem not_rawTouched_inr (ρ : BipartiteShape) (u : Fin ρ.squares)
    (S : Finset (Fin ρ.circles)) (c : Fin ρ.circles)
    (h : Sum.inr c ∉ rawTouched ρ u S) : c ∉ S := by
  intro hc
  apply h
  exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨c, hc, rfl⟩))

/-- Outside the touched set, the full adjacency relation is unchanged. -/
theorem rowSurgery_adjacent_iff (ρ : BipartiteShape) (u : Fin ρ.squares)
    (r : Fin ρ.circles → ℕ) (S : Finset (Fin ρ.circles))
    (hr : ∀ c, c ∉ S → r c = ρ.index u c) (x y : ρ.Vertex)
    (hx : x ∉ rawTouched ρ u S) :
    (ρ.setRow u r).Adjacent x y ↔ ρ.Adjacent x y := by
  rcases x with a | c <;> rcases y with b | d
  · exact Iff.rfl
  · have ha := not_rawTouched_inl ρ u a S hx
    change (if a = u then r d else ρ.index a d) ≠ 0 ↔ ρ.index a d ≠ 0
    rw [ite_eq_right ha]
  · have hc := not_rawTouched_inr ρ u S c hx
    change (if b = u then r c else ρ.index b c) ≠ 0 ↔ ρ.index b c ≠ 0
    by_cases hb : b = u
    · rw [ite_eq_left hb, hr c hc, hb]
    · rw [ite_eq_right hb]
  · exact Iff.rfl

/-- A retained untouched vertex is old. Boundary coverage rules out a fresh isolated exception. -/
theorem exists_old_of_kept_notTouched (e : IsolatedExtension τ ρ)
    (u : Fin ρ.squares) (r : Fin ρ.circles → ℕ) (S : Finset (Fin ρ.circles))
    (hr : ∀ c, c ∉ S → r c = ρ.index u c) (hL : ρ.left ∈ S) (hR : ρ.right ∈ S)
    (x : ρ.Vertex) (hk : IsKept (ρ.setRow u r) x) (hx : x ∉ rawTouched ρ u S) :
    ∃ v, e.old x = some v := by
  have he : ∃ y, (ρ.setRow u r).Adjacent x y := by
    rcases x with a | c
    · obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hk).2
      exact ⟨.inr w, hw⟩
    · rcases (Finset.mem_filter.mp hk).2 with ⟨a, ha⟩ | hc | hc
      · exact ⟨.inl a, ha⟩
      · exact (not_rawTouched_inr ρ u S c hx (hc.symm ▸ hL)).elim
      · exact (not_rawTouched_inr ρ u S c hx (hc.symm ▸ hR)).elim
  obtain ⟨y, hy⟩ := he
  obtain ⟨v, w, hv, _, _⟩ := e.exists_old_of_adjacent x y
    ((rowSurgery_adjacent_iff ρ u r S hr x y hx).mp hy)
  exact ⟨v, hv⟩

theorem rowSurgeryTransfer_changed_subset (e : IsolatedExtension τ ρ)
    (u : Fin ρ.squares) (r : Fin ρ.circles → ℕ) (S : Finset (Fin ρ.circles))
    (hr : ∀ c, c ∉ S → r c = ρ.index u c) (hL : ρ.left ∈ S) (hR : ρ.right ∈ S) :
    (e.rowSurgeryTransfer u r).changed ⊆ rowTouched ρ u r S := by
  intro w hw
  simp only [Transfer.changed, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  by_contra hn
  simp only [rowTouched, Finset.mem_filter, Finset.mem_univ, true_and] at hn
  rcases hw with hnew | ⟨w', hadj, hno⟩
  · obtain ⟨v, hv⟩ := e.exists_old_of_kept_notTouched u r S hr hL hR
      (pruneVertexEquiv (ρ.setRow u r) w).1 (pruneVertexEquiv (ρ.setRow u r) w).2 hn
    have h : some v = (none : Option τ.Vertex) := hv.symm.trans hnew
    cases h
  · apply hno
    have hraw := (prune_adjacent_iff (ρ.setRow u r) w w').mp hadj
    exact e.exists_old_of_adjacent _ _
      ((rowSurgery_adjacent_iff ρ u r S hr _ _ hn).mp hraw)

theorem rowSurgeryTransfer_orphans_subset (e : IsolatedExtension τ ρ)
    (u : Fin ρ.squares) (r : Fin ρ.circles → ℕ) (S : Finset (Fin ρ.circles))
    (hr : ∀ c, c ∉ S → r c = ρ.index u c) (T : Traversal τ) :
    (e.rowSurgeryTransfer u r).orphans T ⊆ rowTouched ρ u r S := by
  intro w hw
  simp only [Transfer.orphans, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨v, hv, hvr, hkeep⟩ := hw
  by_contra hn
  simp only [rowTouched, Finset.mem_filter, Finset.mem_univ, true_and] at hn
  apply hkeep
  have hx : (pruneVertexEquiv (ρ.setRow u r) w).1 = e.vertex v :=
    ((e.old_eq_some_iff _ _).mp hv).symm
  have hraw : (ρ.setRow u r).Adjacent (e.vertex (T.parent v))
      (pruneVertexEquiv (ρ.setRow u r) w).1 :=
    ((rowSurgery_adjacent_iff ρ u r S hr _ _ hn).mpr
      (hx ▸ (e.adjacent_vertex_iff _ _).mpr (T.parent_adj v hvr).symm)).symm
  have hk : IsKept (ρ.setRow u r) (e.vertex (T.parent v)) :=
    isKept_of_adjacent _ _ _ hraw
  have he := congrArg Subtype.val
    (Equiv.apply_symm_apply (pruneVertexEquiv (ρ.setRow u r)) ⟨_, hk⟩)
  refine ⟨v, (pruneVertexEquiv (ρ.setRow u r)).symm ⟨_, hk⟩, hv, hvr, ?_, ?_⟩
  · exact (congrArg e.old he).trans (e.old_vertex _)
  · exact (prune_adjacent_iff (ρ.setRow u r) _ w).mpr
      ((congrArg (fun z => (ρ.setRow u r).Adjacent z
        (pruneVertexEquiv (ρ.setRow u r) w).1) he).mpr hraw)

theorem card_rowSurgeryTransfer_new_le (e : IsolatedExtension τ ρ)
    (u : Fin ρ.squares) (r : Fin ρ.circles → ℕ) :
    (Finset.univ.filter fun w => (e.rowSurgeryTransfer u r).old w = none).card ≤
      ρ.vertexCount - τ.vertexCount := by
  rw [← e.card_new]
  refine Finset.card_le_card_of_injOn (fun w => (pruneVertexEquiv (ρ.setRow u r) w).1) ?_ ?_
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
  · intro w _ w' _ h
    exact (pruneVertexEquiv (ρ.setRow u r)).injective (Subtype.ext h)

noncomputable def rowSurgeryNewData (e : IsolatedExtension τ ρ)
    (u : Fin ρ.squares) (r : Fin ρ.circles → ℕ) : (e.rowSurgeryTransfer u r).NewData :=
  Transfer.NewData.greedy (e.rowSurgeryTransfer u r)
    (fun w => (Fintype.equivFin (ρ.setRow u r).prune.Vertex w : ℕ))
    (fun _ _ _ _ h => (Fintype.equivFin _).injective (Fin.ext h))

noncomputable def rowSurgeryTraversal (e : IsolatedExtension τ ρ)
    (T : Traversal τ) (u : Fin ρ.squares) (r : Fin ρ.circles → ℕ) :
    Traversal (ρ.setRow u r).prune :=
  T.transfer (e.rowSurgeryTransfer u r) (e.rowSurgeryNewData u r)

theorem rowSurgeryTraversal_roots_card_le (e : IsolatedExtension τ ρ)
    (T : Traversal τ) (u : Fin ρ.squares) (r : Fin ρ.circles → ℕ)
    (S : Finset (Fin ρ.circles)) (hr : ∀ c, c ∉ S → r c = ρ.index u c) :
    (e.rowSurgeryTraversal T u r).roots.card ≤
      T.roots.card + (1 + S.card) + (ρ.vertexCount - τ.vertexCount) := by
  have h1 := Transfer.transfer_roots_card_le (e.rowSurgeryTransfer u r) T (e.rowSurgeryNewData u r)
  have h2 := Finset.card_le_card (e.rowSurgeryTransfer_orphans_subset u r S hr T)
  have h3 := card_rowTouched_le ρ u r S
  have h4 := e.card_rowSurgeryTransfer_new_le u r
  have h5 : (Finset.univ.filter (fun w => (e.rowSurgeryTransfer u r).old w = none ∧
      (e.rowSurgeryNewData u r).parent w = none)).card ≤
      (Finset.univ.filter fun w => (e.rowSurgeryTransfer u r).old w = none).card := by
    apply Finset.card_le_card
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
  change (T.transfer _ _).roots.card ≤ _
  omega

theorem rowSurgeryTraversal_exceptionalCount_le (e : IsolatedExtension τ ρ)
    (T : Traversal τ) (u : Fin ρ.squares) (r : Fin ρ.circles → ℕ)
    (S : Finset (Fin ρ.circles)) (hr : ∀ c, c ∉ S → r c = ρ.index u c)
    (hL : ρ.left ∈ S) (hR : ρ.right ∈ S) :
    (e.rowSurgeryTraversal T u r).exceptionalCount ≤ T.exceptionalCount + (1 + S.card) := by
  have h1 := (Transfer.transfer_exceptionalCount_le (e.rowSurgeryTransfer u r) T
    (e.rowSurgeryNewData u r)).trans (Nat.add_le_add_left (Finset.card_filter_le _ _) _)
  have h2 := Finset.card_le_card (e.rowSurgeryTransfer_changed_subset u r S hr hL hR)
  have h3 := card_rowTouched_le ρ u r S
  change (T.transfer _ _).exceptionalCount ≤ _
  omega

noncomputable def rowSurgeryWeights (e : IsolatedExtension τ ρ)
    {T : Traversal τ} (W : BranchWeights T) (u : Fin ρ.squares) (r : Fin ρ.circles → ℕ)
    {D : ℕ} (hD : ∀ x, activeDegree (ρ.setRow u r).prune x ≤ D) :
    BranchWeights (e.rowSurgeryTraversal T u r) :=
  W.transfer (e.rowSurgeryTransfer u r) (e.rowSurgeryNewData u r) hD

theorem rowSurgeryWeights_factor_le (e : IsolatedExtension τ ρ)
    {T : Traversal τ} (W : BranchWeights T) (u : Fin ρ.squares) (r : Fin ρ.circles → ℕ)
    (S : Finset (Fin ρ.circles)) (hr : ∀ c, c ∉ S → r c = ρ.index u c)
    (hL : ρ.left ∈ S) (hR : ρ.right ∈ S)
    {D : ℕ} (hD : ∀ x, activeDegree (ρ.setRow u r).prune x ≤ D) :
    (e.rowSurgeryWeights W u r hD).factor ≤ W.factor * D.factorial^(1 + S.card) := by
  unfold rowSurgeryWeights
  apply (BranchWeights.factor_transfer_le _ _ _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.factorial_pos _)
  exact (Finset.card_filter_le _ _).trans
    ((Finset.card_le_card (e.rowSurgeryTransfer_changed_subset u r S hr hL hR)).trans
      (card_rowTouched_le ρ u r S))

end EllipsoidFitting.Graph.BipartiteShape.IsolatedExtension

end
