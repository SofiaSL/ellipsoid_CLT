import proof.lift.pattern_expansion
import proof.geometric.word_traversal

/-!
# Traversals of the pattern terms

In all eight cases of `decorated` the fresh vertices come first, so every vertex of the decorated
shape carries an old vertex of `σ` or none (`decoratedOld`). Through `pruneVertexEquiv` this gives
a `Transfer` from `σ` to every term shape (`termTransfer`). Only the decorated square and the four
decorated circles are touched, so a traversal `T` of `σ` transfers to a traversal of the term
shape with at most `5` more exceptional vertices and `8` more roots (`termTraversal`). This holds
for any shape `σ` and any traversal `T`.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.PatternExpansion

open BipartiteShape GeometricWord

variable {d m : ℕ}

/-- The vertex of `σ` carried by a vertex of the decorated shape (`none`: fresh). In all eight
cases of `decorated` the fresh vertices come first and old vertices are shifted past them. -/
def decoratedOld (σ : BipartiteShape) (π : Pattern σ) :
    (decorated σ π).shape.Vertex → Option σ.Vertex
  | .inl u => if h : freshSquares π ≤ u.val then
      some (.inl ⟨u.val - freshSquares π, by
        have hu := lt_of_lt_of_eq u.isLt (decorated_squares σ π)
        omega⟩)
    else none
  | .inr w => if h : freshCircles π ≤ w.val then
      some (.inr ⟨w.val - freshCircles π, by
        have hw := lt_of_lt_of_eq w.isLt (decorated_circles σ π)
        omega⟩)
    else none

/-! ## The transfer from `σ` to a term shape -/

/-- The square of the decorated shape carrying an old square. -/
def liftSquare (σ : BipartiteShape) (π : Pattern σ) (a : Fin σ.squares) :
    Fin (decorated σ π).shape.squares :=
  ⟨a.val + freshSquares π, by
    have h1 := a.isLt
    have h2 := decorated_squares σ π
    omega⟩

/-- The circle of the decorated shape carrying an old circle. -/
def liftCircle (σ : BipartiteShape) (π : Pattern σ) (c : Fin σ.circles) :
    Fin (decorated σ π).shape.circles :=
  ⟨c.val + freshCircles π, by
    have h1 := c.isLt
    have h2 := decorated_circles σ π
    omega⟩

/-- The vertex of the decorated shape carrying an old vertex. -/
private def liftVertex (σ : BipartiteShape) (π : Pattern σ) :
    σ.Vertex → (decorated σ π).shape.Vertex
  | .inl a => .inl (liftSquare σ π a)
  | .inr c => .inr (liftCircle σ π c)

/-- A square of the decorated shape is fresh or a lifted old square. -/
theorem lt_freshSquares_or_eq_liftSquare (σ : BipartiteShape) (π : Pattern σ)
    (a : Fin (decorated σ π).shape.squares) :
    a.val < freshSquares π ∨ ∃ a', a = liftSquare σ π a' := by
  by_cases h : a.val < freshSquares π
  · exact Or.inl h
  · refine Or.inr ⟨⟨a.val - freshSquares π, ?_⟩, ?_⟩
    · have h1 := lt_of_lt_of_eq a.isLt (decorated_squares σ π)
      omega
    · apply Fin.ext
      show a.val = a.val - freshSquares π + freshSquares π
      omega

/-- A circle of the decorated shape is fresh or a lifted old circle. -/
theorem lt_freshCircles_or_eq_liftCircle (σ : BipartiteShape) (π : Pattern σ)
    (c : Fin (decorated σ π).shape.circles) :
    c.val < freshCircles π ∨ ∃ c', c = liftCircle σ π c' := by
  by_cases h : c.val < freshCircles π
  · exact Or.inl h
  · refine Or.inr ⟨⟨c.val - freshCircles π, ?_⟩, ?_⟩
    · have h1 := lt_of_lt_of_eq c.isLt (decorated_circles σ π)
      omega
    · apply Fin.ext
      show c.val = c.val - freshCircles π + freshCircles π
      omega

private theorem decoratedOld_liftSquare (σ : BipartiteShape) (π : Pattern σ)
    (a : Fin σ.squares) : decoratedOld σ π (.inl (liftSquare σ π a)) = some (.inl a) := by
  have h : freshSquares π ≤ (liftSquare σ π a).val := Nat.le_add_left _ _
  rw [decoratedOld, dite_eq_left h]
  congr 2
  apply Fin.ext
  show a.val + freshSquares π - freshSquares π = a.val
  omega

private theorem decoratedOld_liftCircle (σ : BipartiteShape) (π : Pattern σ)
    (c : Fin σ.circles) : decoratedOld σ π (.inr (liftCircle σ π c)) = some (.inr c) := by
  have h : freshCircles π ≤ (liftCircle σ π c).val := Nat.le_add_left _ _
  rw [decoratedOld, dite_eq_left h]
  congr 2
  apply Fin.ext
  show c.val + freshCircles π - freshCircles π = c.val
  omega

private theorem decoratedOld_liftVertex (σ : BipartiteShape) (π : Pattern σ) (v : σ.Vertex) :
    decoratedOld σ π (liftVertex σ π v) = some v := by
  rcases v with a | c
  · exact decoratedOld_liftSquare σ π a
  · exact decoratedOld_liftCircle σ π c

/-- A decorated vertex carrying the old vertex `v` is the lift of `v`. -/
private theorem eq_liftVertex_of_decoratedOld_eq_some (σ : BipartiteShape) (π : Pattern σ)
    (x : (decorated σ π).shape.Vertex) (v : σ.Vertex) (h : decoratedOld σ π x = some v) :
    x = liftVertex σ π v := by
  rcases x with a | c
  · rcases lt_freshSquares_or_eq_liftSquare σ π a with ha | ⟨a', rfl⟩
    · rw [decoratedOld, dite_eq_right (not_le.mpr ha)] at h
      cases h
    · rw [decoratedOld_liftSquare] at h
      cases h
      rfl
  · rcases lt_freshCircles_or_eq_liftCircle σ π c with hc | ⟨c', rfl⟩
    · rw [decoratedOld, dite_eq_right (not_le.mpr hc)] at h
      cases h
    · rw [decoratedOld_liftCircle] at h
      cases h
      rfl

/-- A decorated square without an old vertex is fresh. -/
private theorem lt_freshSquares_of_decoratedOld_eq_none {σ : BipartiteShape} {π : Pattern σ}
    {u : Fin (decorated σ π).shape.squares} (h : decoratedOld σ π (.inl u) = none) :
    (u : ℕ) < freshSquares π := by
  simp only [decoratedOld] at h
  split_ifs at h with h'
  omega

/-- A decorated circle without an old vertex is fresh. -/
private theorem lt_freshCircles_of_decoratedOld_eq_none {σ : BipartiteShape} {π : Pattern σ}
    {w : Fin (decorated σ π).shape.circles} (h : decoratedOld σ π (.inr w) = none) :
    (w : ℕ) < freshCircles π := by
  simp only [decoratedOld] at h
  split_ifs at h with h'
  omega

/-- `decoratedOld` preserves the kind of a vertex. -/
private theorem decoratedOld_isLeft (σ : BipartiteShape) (π : Pattern σ)
    {x : (decorated σ π).shape.Vertex} {v : σ.Vertex} (h : decoratedOld σ π x = some v) :
    v.isLeft = x.isLeft := by
  obtain rfl := eq_liftVertex_of_decoratedOld_eq_some σ π x v h
  rcases v with a | c <;> rfl

/-- The transfer from `σ` to a term shape: a kept vertex of `termRaw` carries its old vertex. -/
noncomputable def termTransfer (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) :
    Transfer σ (termShape σ π b) where
  old w := decoratedOld σ π (pruneVertexEquiv (termRaw σ π b) w).1
  old_inj := by
    intro w w' v hw hw'
    exact (pruneVertexEquiv (termRaw σ π b)).injective (Subtype.ext
      ((eq_liftVertex_of_decoratedOld_eq_some σ π _ v hw).trans
        (eq_liftVertex_of_decoratedOld_eq_some σ π _ v hw').symm))
  old_kind := by
    intro w v hw
    have h1 := decoratedOld_isLeft σ π hw
    have h2 := pruneVertexEquiv_isLeft (termRaw σ π b) w
    exact Iff.of_eq (congrArg (· = true) (h1.trans h2))

/-- The touched vertices of a term shape: the decorated square and the four decorated circles
(at most five; only the decorated row of `termRaw` differs from `σ`). -/
noncomputable def touched (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) :
    Finset (termShape σ π b).Vertex :=
  Finset.univ.filter fun w =>
    (pruneVertexEquiv (termRaw σ π b) w).1 = .inl (decorated σ π).sq ∨
      ∃ t, (pruneVertexEquiv (termRaw σ π b) w).1 = .inr ((decorated σ π).dec t)

theorem card_touched_le (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) :
    (touched σ π b).card ≤ 5 := by
  have hS : (insert (Sum.inl (decorated σ π).sq : (termRaw σ π b).Vertex)
      (Finset.univ.image fun t : Fin 4 =>
        (Sum.inr ((decorated σ π).dec t) : (termRaw σ π b).Vertex))).card ≤ 5 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have h4 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 4)))
      (f := fun t : Fin 4 => (Sum.inr ((decorated σ π).dec t) : (termRaw σ π b).Vertex))
    simp only [Finset.card_univ, Fintype.card_fin] at h4
    omega
  have key : (touched σ π b).card ≤ (insert (Sum.inl (decorated σ π).sq : (termRaw σ π b).Vertex)
      (Finset.univ.image fun t : Fin 4 =>
        (Sum.inr ((decorated σ π).dec t) : (termRaw σ π b).Vertex))).card := by
    refine Finset.card_le_card_of_injOn (fun w => (pruneVertexEquiv (termRaw σ π b) w).1) ?_ ?_
    · intro w hw
      have hw' := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image]
      rcases hw' with h | ⟨t, ht⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, Finset.mem_univ t, ht.symm⟩
    · intro w _ w' _ h
      exact (pruneVertexEquiv (termRaw σ π b)).injective (Subtype.ext h)
  exact key.trans hS

/-! ## Changed vertices and orphans are touched -/

/-- Old entries of the decorated shape are the entries of `σ`. -/
theorem decorated_index_lift (σ : BipartiteShape) (π : Pattern σ) (a : Fin σ.squares)
    (c : Fin σ.circles) :
    (decorated σ π).shape.index (liftSquare σ π a) (liftCircle σ π c) = σ.index a c := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩ <;> rfl

/-- The fresh square of the decorated shape is isolated. -/
theorem decorated_index_eq_zero_of_fresh_square (σ : BipartiteShape) (π : Pattern σ)
    (a : Fin (decorated σ π).shape.squares) (c : Fin (decorated σ π).shape.circles)
    (h : a.val < freshSquares π) : (decorated σ π).shape.index a c = 0 := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩ <;> rcases a with ⟨_ | i, hi⟩ <;>
    rcases c with ⟨_ | _ | j, hj⟩ <;> first | rfl | (simp [freshSquares] at h)

/-- The fresh circles of the decorated shape are isolated. -/
theorem decorated_index_eq_zero_of_fresh_circle (σ : BipartiteShape) (π : Pattern σ)
    (a : Fin (decorated σ π).shape.squares) (c : Fin (decorated σ π).shape.circles)
    (h : c.val < freshCircles π) : (decorated σ π).shape.index a c = 0 := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩ <;> rcases c with ⟨_ | _ | j, hj⟩ <;>
    first | rfl | (simp [freshCircles] at h)

/-- The fresh square is the decorated square. -/
theorem eq_sq_of_lt_freshSquares (σ : BipartiteShape) (π : Pattern σ)
    (a : Fin (decorated σ π).shape.squares) (h : a.val < freshSquares π) :
    a = (decorated σ π).sq := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩ <;> rcases a with ⟨_ | i, hi⟩ <;>
    first | rfl | (simp [freshSquares] at h)

/-- The fresh circles are decorated circles. -/
theorem exists_eq_dec_of_lt_freshCircles (σ : BipartiteShape) (π : Pattern σ)
    (c : Fin (decorated σ π).shape.circles) (h : c.val < freshCircles π) :
    ∃ t, c = (decorated σ π).dec t := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩ <;> rcases c with ⟨_ | _ | j, hj⟩ <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | (simp [freshCircles] at h)

/-- A vertex of the decorated shape without an old vertex is the decorated square or a
decorated circle. -/
private theorem eq_sq_or_dec_of_decoratedOld_eq_none (σ : BipartiteShape) (π : Pattern σ)
    (x : (decorated σ π).shape.Vertex) (h : decoratedOld σ π x = none) :
    x = .inl (decorated σ π).sq ∨ ∃ t, x = .inr ((decorated σ π).dec t) := by
  rcases x with a | c
  · exact Or.inl (congrArg Sum.inl
      (eq_sq_of_lt_freshSquares σ π a (lt_freshSquares_of_decoratedOld_eq_none h)))
  · obtain ⟨t, ht⟩ :=
      exists_eq_dec_of_lt_freshCircles σ π c (lt_freshCircles_of_decoratedOld_eq_none h)
    exact Or.inr ⟨t, congrArg Sum.inr ht⟩

/-- Every edge of the decorated shape is an old edge of `σ`. -/
private theorem exists_decoratedOld_of_adjacent (σ : BipartiteShape) (π : Pattern σ)
    (x y : (decorated σ π).shape.Vertex) (h : (decorated σ π).shape.Adjacent x y) :
    ∃ v v', decoratedOld σ π x = some v ∧ decoratedOld σ π y = some v' ∧ σ.Adjacent v v' := by
  rcases x with a | c <;> rcases y with a' | c'
  · exact False.elim h
  · have h' : (decorated σ π).shape.index a c' ≠ 0 := h
    rcases lt_freshSquares_or_eq_liftSquare σ π a with ha | ⟨a, rfl⟩
    · exact absurd (decorated_index_eq_zero_of_fresh_square σ π _ c' ha) h'
    rcases lt_freshCircles_or_eq_liftCircle σ π c' with hc | ⟨c', rfl⟩
    · exact absurd (decorated_index_eq_zero_of_fresh_circle σ π _ _ hc) h'
    refine ⟨.inl a, .inr c', decoratedOld_liftSquare σ π a, decoratedOld_liftCircle σ π c', ?_⟩
    show σ.index a c' ≠ 0
    rwa [← decorated_index_lift σ π a c']
  · have h' : (decorated σ π).shape.index a' c ≠ 0 := h
    rcases lt_freshSquares_or_eq_liftSquare σ π a' with ha | ⟨a', rfl⟩
    · exact absurd (decorated_index_eq_zero_of_fresh_square σ π _ c ha) h'
    rcases lt_freshCircles_or_eq_liftCircle σ π c with hc | ⟨c, rfl⟩
    · exact absurd (decorated_index_eq_zero_of_fresh_circle σ π _ _ hc) h'
    refine ⟨.inr c, .inl a', decoratedOld_liftCircle σ π c, decoratedOld_liftSquare σ π a', ?_⟩
    show σ.index a' c ≠ 0
    rwa [← decorated_index_lift σ π a' c]
  · exact False.elim h

/-- At an untouched vertex, `termRaw` and the decorated shape have the same edges. -/
private theorem termRaw_adjacent_iff (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool)
    (x y : (termRaw σ π b).Vertex) (h1 : x ≠ .inl (decorated σ π).sq)
    (h2 : ∀ t, x ≠ .inr ((decorated σ π).dec t)) :
    (termRaw σ π b).Adjacent x y ↔ (decorated σ π).shape.Adjacent x y := by
  rcases x with a | c <;> rcases y with a' | c'
  · exact Iff.rfl
  · have ha : a ≠ (decorated σ π).sq := fun h => h1 (congrArg Sum.inl h)
    show (termRaw σ π b).index a c' ≠ 0 ↔ (decorated σ π).shape.index a c' ≠ 0
    rw [termRaw_index_of_ne σ π b a c' ha]
  · have hc : ∀ t, (decorated σ π).dec t ≠ c := fun t h => h2 t (congrArg Sum.inr h.symm)
    show (termRaw σ π b).index a' c ≠ 0 ↔ (decorated σ π).shape.index a' c ≠ 0
    by_cases ha : a' = (decorated σ π).sq
    · have e : termRow σ π b c = (decorated σ π).shape.index (decorated σ π).sq c :=
        linIndex_of_forall_ne 4 _ _ b c hc
      rw [termRaw_index_of_eq σ π b ha, e, ha]
    · rw [termRaw_index_of_ne σ π b a' c ha]
  · exact Iff.rfl

theorem termTransfer_changed_subset (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) :
    (termTransfer σ π b).changed ⊆ touched σ π b := by
  intro w hw
  simp only [Transfer.changed, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  simp only [touched, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hnt
  push Not at hnt
  rcases hw with h | ⟨u, hadj, hno⟩
  · rcases eq_sq_or_dec_of_decoratedOld_eq_none σ π (pruneVertexEquiv (termRaw σ π b) w).1 h
      with h1 | ⟨t, h1⟩
    · exact hnt.1 h1
    · exact hnt.2 t h1
  · apply hno
    have h1 := (prune_adjacent_iff (termRaw σ π b) w u).mp hadj
    rw [termRaw_adjacent_iff σ π b _ _ hnt.1 hnt.2] at h1
    exact exists_decoratedOld_of_adjacent σ π _ _ h1

private theorem adjacent_liftVertex (σ : BipartiteShape) (π : Pattern σ) (v v' : σ.Vertex)
    (h : σ.Adjacent v v') :
    (decorated σ π).shape.Adjacent (liftVertex σ π v) (liftVertex σ π v') := by
  rcases v with a | c <;> rcases v' with a' | c'
  · exact False.elim h
  · show (decorated σ π).shape.index (liftSquare σ π a) (liftCircle σ π c') ≠ 0
    rw [decorated_index_lift]
    exact h
  · show (decorated σ π).shape.index (liftSquare σ π a') (liftCircle σ π c) ≠ 0
    rw [decorated_index_lift]
    exact h
  · exact False.elim h

theorem termTransfer_orphans_subset (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool)
    (T : Traversal σ) : (termTransfer σ π b).orphans T ⊆ touched σ π b := by
  intro w hw
  simp only [Transfer.orphans, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨v, hv, hvr, hk⟩ := hw
  simp only [touched, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hnt
  push Not at hnt
  apply hk
  have hx : (pruneVertexEquiv (termRaw σ π b) w).1 = liftVertex σ π v :=
    eq_liftVertex_of_decoratedOld_eq_some σ π _ v hv
  -- the untouched copy of `v` stays adjacent to the copy of the parent of `v`
  have hR : (termRaw σ π b).Adjacent (liftVertex σ π (T.parent v))
      (pruneVertexEquiv (termRaw σ π b) w).1 :=
    ((termRaw_adjacent_iff σ π b _ _ hnt.1 hnt.2).mpr
      (hx ▸ adjacent_liftVertex σ π _ _ (T.parent_adj v hvr).symm)).symm
  have hkept : IsKept (termRaw σ π b) (liftVertex σ π (T.parent v)) :=
    isKept_of_adjacent _ _ _ hR
  have e := congrArg Subtype.val
    (Equiv.apply_symm_apply (pruneVertexEquiv (termRaw σ π b)) ⟨_, hkept⟩)
  unfold Transfer.Keeps
  refine ⟨v, (pruneVertexEquiv (termRaw σ π b)).symm ⟨_, hkept⟩, hv, hvr, ?_, ?_⟩
  · exact (congrArg (decoratedOld σ π) e).trans (decoratedOld_liftVertex σ π _)
  · exact (prune_adjacent_iff (termRaw σ π b) _ w).mpr
      ((congrArg (fun z => (termRaw σ π b).Adjacent z (pruneVertexEquiv (termRaw σ π b) w).1)
        e).mpr hR)

/-! ## New vertices -/

/-- Fresh decorated vertices are coded below `freshSquares π + freshCircles π`. -/
private theorem code_lt_of_decoratedOld_eq_none (σ : BipartiteShape) (π : Pattern σ)
    (x : (decorated σ π).shape.Vertex) (h : decoratedOld σ π x = none) :
    Sum.elim (fun u : Fin (decorated σ π).shape.squares => (u : ℕ))
      (fun c : Fin (decorated σ π).shape.circles => freshSquares π + (c : ℕ)) x <
      freshSquares π + freshCircles π := by
  rcases x with u | c
  · have h1 := lt_freshSquares_of_decoratedOld_eq_none h
    simp only [Sum.elim_inl]
    omega
  · have h1 := lt_freshCircles_of_decoratedOld_eq_none h
    simp only [Sum.elim_inr]
    omega

/-- The code of fresh decorated vertices is injective. -/
private theorem code_inj_of_decoratedOld_eq_none (σ : BipartiteShape) (π : Pattern σ)
    (x x' : (decorated σ π).shape.Vertex) (h : decoratedOld σ π x = none)
    (h' : decoratedOld σ π x' = none)
    (he : Sum.elim (fun u : Fin (decorated σ π).shape.squares => (u : ℕ))
        (fun c : Fin (decorated σ π).shape.circles => freshSquares π + (c : ℕ)) x =
      Sum.elim (fun u : Fin (decorated σ π).shape.squares => (u : ℕ))
        (fun c : Fin (decorated σ π).shape.circles => freshSquares π + (c : ℕ)) x') :
    x = x' := by
  rcases x with u | c <;> rcases x' with u' | c'
  · simp only [Sum.elim_inl] at he
    exact congrArg Sum.inl (Fin.ext he)
  · have h1 := lt_freshSquares_of_decoratedOld_eq_none h
    simp only [Sum.elim_inl, Sum.elim_inr] at he
    omega
  · have h1 := lt_freshSquares_of_decoratedOld_eq_none h'
    simp only [Sum.elim_inl, Sum.elim_inr] at he
    omega
  · simp only [Sum.elim_inr] at he
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem card_termTransfer_new_le (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) :
    (Finset.univ.filter fun w => (termTransfer σ π b).old w = none).card ≤ 3 := by
  have hfresh : freshSquares π + freshCircles π ≤ 3 := by
    unfold freshSquares freshCircles
    split_ifs <;> omega
  have key : (Finset.univ.filter fun w => (termTransfer σ π b).old w = none).card ≤
      (Finset.range (freshSquares π + freshCircles π)).card := by
    refine Finset.card_le_card_of_injOn
      (fun w => Sum.elim (fun u : Fin (decorated σ π).shape.squares => (u : ℕ))
        (fun c : Fin (decorated σ π).shape.circles => freshSquares π + (c : ℕ))
        (pruneVertexEquiv (termRaw σ π b) w).1) ?_ ?_
    · intro w hw
      have hw' := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      rw [Finset.mem_coe, Finset.mem_range]
      exact code_lt_of_decoratedOld_eq_none σ π (pruneVertexEquiv (termRaw σ π b) w).1 hw'
    · intro w hw w' hw' h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw')).2
      exact (pruneVertexEquiv (termRaw σ π b)).injective
        (Subtype.ext (code_inj_of_decoratedOld_eq_none σ π (pruneVertexEquiv (termRaw σ π b) w).1
          (pruneVertexEquiv (termRaw σ π b) w').1 h1 h2 h))
  rw [Finset.card_range] at key
  exact key.trans hfresh

/-- The transferred traversal of a term shape (new vertices ranked by `Fintype.equivFin`,
greedy parents). -/
noncomputable def termTraversal (σ : BipartiteShape) (T : Traversal σ) (π : Pattern σ)
    (b : Fin 4 → Bool) : Traversal (termShape σ π b) :=
  T.transfer (termTransfer σ π b)
    (Transfer.NewData.greedy (termTransfer σ π b)
      (fun w => (Fintype.equivFin (termShape σ π b).Vertex w : ℕ))
      (fun _ _ _ _ h => (Fintype.equivFin _).injective (Fin.ext h)))

theorem termTraversal_exceptionalCount_le (σ : BipartiteShape) (T : Traversal σ)
    (π : Pattern σ) (b : Fin 4 → Bool) :
    (termTraversal σ T π b).exceptionalCount ≤ T.exceptionalCount + 5 := by
  obtain ⟨N, hN⟩ : ∃ N, termTraversal σ T π b = T.transfer (termTransfer σ π b) N := ⟨_, rfl⟩
  rw [hN]
  have h1 := (Transfer.transfer_exceptionalCount_le (termTransfer σ π b) T N).trans
    (Nat.add_le_add_left (Finset.card_filter_le _ _) _)
  have h2 := Finset.card_le_card (termTransfer_changed_subset σ π b)
  have h3 := card_touched_le σ π b
  omega

theorem termTraversal_roots_card_le (σ : BipartiteShape) (T : Traversal σ)
    (π : Pattern σ) (b : Fin 4 → Bool) :
    (termTraversal σ T π b).roots.card ≤ T.roots.card + 8 := by
  obtain ⟨N, hN⟩ : ∃ N, termTraversal σ T π b = T.transfer (termTransfer σ π b) N := ⟨_, rfl⟩
  rw [hN]
  have h1 := Transfer.transfer_roots_card_le (termTransfer σ π b) T N
  have h2 := Finset.card_le_card (termTransfer_orphans_subset σ π b T)
  have h3 := card_touched_le σ π b
  have h4 := card_termTransfer_new_le σ π b
  have h5 : (Finset.univ.filter
      (fun w => (termTransfer σ π b).old w = none ∧ N.parent w = none)).card ≤
      (Finset.univ.filter fun w => (termTransfer σ π b).old w = none).card := by
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.1
  omega

end EllipsoidFitting.Graph.PatternExpansion
