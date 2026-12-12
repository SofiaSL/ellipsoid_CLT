import proof.beta.insertion
import proof.beta.insertion_isolated

/-!
# Traversals of the `𝒟₀` term shapes

In all four cases of `d0Decorated` the fresh vertices come first (the fresh lift sample is square
`0`, the fresh output circle is circle `0`), so every vertex of the decorated shape carries an old
vertex of `σ` or none. Through `pruneVertexEquiv` this gives a `Transfer` from `σ` to every term
shape `d0Shape σ π β b` (`d0Transfer`). Only the decorated row changes (at the decorations
`L, R` and at the output circle), so the touched vertices are the copies of the decorated square,
`dec 0`, `dec 1` and `out` that survive pruning (`d0Touched`, at most four). For any shape `σ`
and any traversal `T` of `σ`:

* `d0Traversal σ T π β b` is a traversal of the term shape with at most `4` more exceptional
  vertices (`d0Traversal_exceptionalCount_le`) and at most `6` more roots
  (`d0Traversal_roots_card_le`): at most four orphans, all touched, and at most two new vertices;
* `d0Weights` transfers branch weights, at the cost `D!^4` for an active-degree bound `D` of the
  term shape (`d0Weights_factor_le`);
* a term shape whose (diagonal) boundary circle is active in the raw term shape is admissible
  (`admissible_d0Shape`), with no hypothesis on `σ`.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

/-! ## Old vertices of the decorated shape -/

/-- Number of fresh squares of a pattern (the fresh lift sample, numbered first). -/
private def freshSq {σ : BipartiteShape} (π : D0Pattern σ) : ℕ := if π.1 = none then 1 else 0

/-- Number of fresh circles of a pattern (the fresh output circle, numbered first). -/
private def freshCi {σ : BipartiteShape} (π : D0Pattern σ) : ℕ := if π.2 = none then 1 else 0

private theorem d0Decorated_squares' (σ : BipartiteShape) (π : D0Pattern σ) :
    (d0Decorated σ π).shape.squares = σ.squares + freshSq π :=
  d0Decorated_squares σ π

private theorem d0Decorated_circles' (σ : BipartiteShape) (π : D0Pattern σ) :
    (d0Decorated σ π).shape.circles = σ.circles + freshCi π :=
  d0Decorated_circles σ π

/-- The vertex of `σ` carried by a vertex of the decorated shape (`none`: fresh). In all four
cases of `d0Decorated` the fresh vertices come first and old vertices are shifted past them. -/
private def d0Old (σ : BipartiteShape) (π : D0Pattern σ) :
    (d0Decorated σ π).shape.Vertex → Option σ.Vertex
  | .inl u => if h : freshSq π ≤ u.val then
      some (.inl ⟨u.val - freshSq π, by
        have hu := lt_of_lt_of_eq u.isLt (d0Decorated_squares' σ π)
        omega⟩)
    else none
  | .inr w => if h : freshCi π ≤ w.val then
      some (.inr ⟨w.val - freshCi π, by
        have hw := lt_of_lt_of_eq w.isLt (d0Decorated_circles' σ π)
        omega⟩)
    else none

/-- The square of the decorated shape carrying an old square. -/
private def liftSquare (σ : BipartiteShape) (π : D0Pattern σ) (a : Fin σ.squares) :
    Fin (d0Decorated σ π).shape.squares :=
  ⟨a.val + freshSq π, by
    have h1 := a.isLt
    have h2 := d0Decorated_squares' σ π
    omega⟩

/-- The circle of the decorated shape carrying an old circle. -/
private def liftCircle (σ : BipartiteShape) (π : D0Pattern σ) (c : Fin σ.circles) :
    Fin (d0Decorated σ π).shape.circles :=
  ⟨c.val + freshCi π, by
    have h1 := c.isLt
    have h2 := d0Decorated_circles' σ π
    omega⟩

/-- The vertex of the decorated shape carrying an old vertex. -/
private def liftVertex (σ : BipartiteShape) (π : D0Pattern σ) :
    σ.Vertex → (d0Decorated σ π).shape.Vertex
  | .inl a => .inl (liftSquare σ π a)
  | .inr c => .inr (liftCircle σ π c)

/-- A square of the decorated shape is fresh or a lifted old square. -/
private theorem lt_freshSq_or_eq_liftSquare (σ : BipartiteShape) (π : D0Pattern σ)
    (a : Fin (d0Decorated σ π).shape.squares) :
    a.val < freshSq π ∨ ∃ a', a = liftSquare σ π a' := by
  by_cases h : a.val < freshSq π
  · exact Or.inl h
  · refine Or.inr ⟨⟨a.val - freshSq π, ?_⟩, ?_⟩
    · have h1 := lt_of_lt_of_eq a.isLt (d0Decorated_squares' σ π)
      omega
    · apply Fin.ext
      show a.val = a.val - freshSq π + freshSq π
      omega

/-- A circle of the decorated shape is fresh or a lifted old circle. -/
private theorem lt_freshCi_or_eq_liftCircle (σ : BipartiteShape) (π : D0Pattern σ)
    (c : Fin (d0Decorated σ π).shape.circles) :
    c.val < freshCi π ∨ ∃ c', c = liftCircle σ π c' := by
  by_cases h : c.val < freshCi π
  · exact Or.inl h
  · refine Or.inr ⟨⟨c.val - freshCi π, ?_⟩, ?_⟩
    · have h1 := lt_of_lt_of_eq c.isLt (d0Decorated_circles' σ π)
      omega
    · apply Fin.ext
      show c.val = c.val - freshCi π + freshCi π
      omega

private theorem d0Old_liftSquare (σ : BipartiteShape) (π : D0Pattern σ) (a : Fin σ.squares) :
    d0Old σ π (.inl (liftSquare σ π a)) = some (.inl a) := by
  have h : freshSq π ≤ (liftSquare σ π a).val := Nat.le_add_left _ _
  rw [d0Old, dite_eq_left h]
  congr 2
  apply Fin.ext
  show a.val + freshSq π - freshSq π = a.val
  omega

private theorem d0Old_liftCircle (σ : BipartiteShape) (π : D0Pattern σ) (c : Fin σ.circles) :
    d0Old σ π (.inr (liftCircle σ π c)) = some (.inr c) := by
  have h : freshCi π ≤ (liftCircle σ π c).val := Nat.le_add_left _ _
  rw [d0Old, dite_eq_left h]
  congr 2
  apply Fin.ext
  show c.val + freshCi π - freshCi π = c.val
  omega

private theorem d0Old_liftVertex (σ : BipartiteShape) (π : D0Pattern σ) (v : σ.Vertex) :
    d0Old σ π (liftVertex σ π v) = some v := by
  rcases v with a | c
  · exact d0Old_liftSquare σ π a
  · exact d0Old_liftCircle σ π c

/-- A decorated vertex carrying the old vertex `v` is the lift of `v`. -/
private theorem eq_liftVertex_of_d0Old_eq_some (σ : BipartiteShape) (π : D0Pattern σ)
    (x : (d0Decorated σ π).shape.Vertex) (v : σ.Vertex) (h : d0Old σ π x = some v) :
    x = liftVertex σ π v := by
  rcases x with a | c
  · rcases lt_freshSq_or_eq_liftSquare σ π a with ha | ⟨a', rfl⟩
    · rw [d0Old, dite_eq_right (not_le.mpr ha)] at h
      cases h
    · rw [d0Old_liftSquare] at h
      cases h
      rfl
  · rcases lt_freshCi_or_eq_liftCircle σ π c with hc | ⟨c', rfl⟩
    · rw [d0Old, dite_eq_right (not_le.mpr hc)] at h
      cases h
    · rw [d0Old_liftCircle] at h
      cases h
      rfl

/-- A decorated square without an old vertex is fresh. -/
private theorem lt_freshSq_of_d0Old_eq_none {σ : BipartiteShape} {π : D0Pattern σ}
    {u : Fin (d0Decorated σ π).shape.squares} (h : d0Old σ π (.inl u) = none) :
    (u : ℕ) < freshSq π := by
  simp only [d0Old] at h
  split_ifs at h with h'
  omega

/-- A decorated circle without an old vertex is fresh. -/
private theorem lt_freshCi_of_d0Old_eq_none {σ : BipartiteShape} {π : D0Pattern σ}
    {w : Fin (d0Decorated σ π).shape.circles} (h : d0Old σ π (.inr w) = none) :
    (w : ℕ) < freshCi π := by
  simp only [d0Old] at h
  split_ifs at h with h'
  omega

/-- `d0Old` preserves the kind of a vertex. -/
private theorem d0Old_isLeft (σ : BipartiteShape) (π : D0Pattern σ)
    {x : (d0Decorated σ π).shape.Vertex} {v : σ.Vertex} (h : d0Old σ π x = some v) :
    v.isLeft = x.isLeft := by
  obtain rfl := eq_liftVertex_of_d0Old_eq_some σ π x v h
  rcases v with a | c <;> rfl

/-! ## The transfer from `σ` to a term shape -/

/-- The transfer from `σ` to a `𝒟₀` term shape: a kept vertex of the raw term shape `d0Raw`
carries its old vertex of `σ` (none for the fresh lift sample and the fresh output circle). -/
noncomputable def d0Transfer (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : GeometricWord.Transfer σ (d0Shape σ π β b) where
  old w := d0Old σ π (pruneVertexEquiv (d0Raw σ π β b) w).1
  old_inj := by
    intro w w' v hw hw'
    exact (pruneVertexEquiv (d0Raw σ π β b)).injective (Subtype.ext
      ((eq_liftVertex_of_d0Old_eq_some σ π _ v hw).trans
        (eq_liftVertex_of_d0Old_eq_some σ π _ v hw').symm))
  old_kind := by
    intro w v hw
    have h1 := d0Old_isLeft σ π hw
    have h2 := pruneVertexEquiv_isLeft (d0Raw σ π β b) w
    exact Iff.of_eq (congrArg (· = true) (h1.trans h2))

/-- The touched vertices of a `𝒟₀` term shape: the copies of the decorated square, of the two
degree-one decorations `dec 0, dec 1` (the old boundary `L, R`) and of the output circle `out`
that survive pruning (at most four; only the decorated row of `d0Raw` differs from the decorated
shape). -/
noncomputable def d0Touched (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : Finset (d0Shape σ π β b).Vertex :=
  Finset.univ.filter fun w =>
    (pruneVertexEquiv (d0Raw σ π β b) w).1 = .inl (d0Decorated σ π).sq ∨
      (pruneVertexEquiv (d0Raw σ π β b) w).1 = .inr (d0Decorated σ π).out ∨
        ∃ t, (pruneVertexEquiv (d0Raw σ π β b) w).1 = .inr ((d0Decorated σ π).dec t)

/-- At most four vertices are touched. -/
theorem card_d0Touched_le (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : (d0Touched σ π β b).card ≤ 4 := by
  have hS : (insert (Sum.inl (d0Decorated σ π).sq : (d0Raw σ π β b).Vertex)
      (insert (Sum.inr (d0Decorated σ π).out : (d0Raw σ π β b).Vertex)
        (Finset.univ.image fun t : Fin 2 =>
          (Sum.inr ((d0Decorated σ π).dec t) : (d0Raw σ π β b).Vertex)))).card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have h1 := Finset.card_insert_le (Sum.inr (d0Decorated σ π).out : (d0Raw σ π β b).Vertex)
      (Finset.univ.image fun t : Fin 2 =>
        (Sum.inr ((d0Decorated σ π).dec t) : (d0Raw σ π β b).Vertex))
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2)))
      (f := fun t : Fin 2 => (Sum.inr ((d0Decorated σ π).dec t) : (d0Raw σ π β b).Vertex))
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    omega
  have key : (d0Touched σ π β b).card ≤
      (insert (Sum.inl (d0Decorated σ π).sq : (d0Raw σ π β b).Vertex)
        (insert (Sum.inr (d0Decorated σ π).out : (d0Raw σ π β b).Vertex)
          (Finset.univ.image fun t : Fin 2 =>
            (Sum.inr ((d0Decorated σ π).dec t) : (d0Raw σ π β b).Vertex)))).card := by
    refine Finset.card_le_card_of_injOn (fun w => (pruneVertexEquiv (d0Raw σ π β b) w).1) ?_ ?_
    · intro w hw
      have hw' := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_image]
      rcases hw' with h | h | ⟨t, ht⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨t, Finset.mem_univ t, ht.symm⟩)
    · intro w _ w' _ h
      exact (pruneVertexEquiv (d0Raw σ π β b)).injective (Subtype.ext h)
  exact key.trans hS

/-! ## Changed vertices and orphans are touched -/

/-- Old entries of the decorated shape are the entries of `σ`. -/
private theorem d0Decorated_index_lift (σ : BipartiteShape) (π : D0Pattern σ)
    (a : Fin σ.squares) (c : Fin σ.circles) :
    (d0Decorated σ π).shape.index (liftSquare σ π a) (liftCircle σ π c) = σ.index a c := by
  rcases π with ⟨_ | t, _ | x⟩ <;> rfl

/-- The fresh square of the decorated shape is isolated. -/
private theorem d0Decorated_index_eq_zero_of_fresh_square (σ : BipartiteShape)
    (π : D0Pattern σ) (a : Fin (d0Decorated σ π).shape.squares)
    (c : Fin (d0Decorated σ π).shape.circles) (h : a.val < freshSq π) :
    (d0Decorated σ π).shape.index a c = 0 := by
  rcases π with ⟨_ | t, _ | x⟩ <;> rcases a with ⟨_ | i, hi⟩ <;>
    rcases c with ⟨_ | j, hj⟩ <;> first | rfl | (simp [freshSq] at h)

/-- The fresh circle of the decorated shape is isolated. -/
private theorem d0Decorated_index_eq_zero_of_fresh_circle (σ : BipartiteShape)
    (π : D0Pattern σ) (a : Fin (d0Decorated σ π).shape.squares)
    (c : Fin (d0Decorated σ π).shape.circles) (h : c.val < freshCi π) :
    (d0Decorated σ π).shape.index a c = 0 := by
  rcases π with ⟨_ | t, _ | x⟩ <;> rcases c with ⟨_ | j, hj⟩ <;>
    first | rfl | (simp [freshCi] at h)

/-- The fresh square is the decorated square. -/
private theorem eq_sq_of_lt_freshSq (σ : BipartiteShape) (π : D0Pattern σ)
    (a : Fin (d0Decorated σ π).shape.squares) (h : a.val < freshSq π) :
    a = (d0Decorated σ π).sq := by
  rcases π with ⟨_ | t, _ | x⟩ <;> rcases a with ⟨_ | i, hi⟩ <;>
    first | rfl | (simp [freshSq] at h)

/-- The fresh circle is the output circle. -/
private theorem eq_out_of_lt_freshCi (σ : BipartiteShape) (π : D0Pattern σ)
    (c : Fin (d0Decorated σ π).shape.circles) (h : c.val < freshCi π) :
    c = (d0Decorated σ π).out := by
  rcases π with ⟨_ | t, _ | x⟩ <;> rcases c with ⟨_ | j, hj⟩ <;>
    first | rfl | (simp [freshCi] at h)

/-- A vertex of the decorated shape without an old vertex is the decorated square or the output
circle. -/
private theorem eq_sq_or_out_of_d0Old_eq_none (σ : BipartiteShape) (π : D0Pattern σ)
    (x : (d0Decorated σ π).shape.Vertex) (h : d0Old σ π x = none) :
    x = .inl (d0Decorated σ π).sq ∨ x = .inr (d0Decorated σ π).out := by
  rcases x with a | c
  · exact Or.inl (congrArg Sum.inl
      (eq_sq_of_lt_freshSq σ π a (lt_freshSq_of_d0Old_eq_none h)))
  · exact Or.inr (congrArg Sum.inr
      (eq_out_of_lt_freshCi σ π c (lt_freshCi_of_d0Old_eq_none h)))

/-- Every edge of the decorated shape is an old edge of `σ`. -/
private theorem exists_d0Old_of_adjacent (σ : BipartiteShape) (π : D0Pattern σ)
    (x y : (d0Decorated σ π).shape.Vertex) (h : (d0Decorated σ π).shape.Adjacent x y) :
    ∃ v v', d0Old σ π x = some v ∧ d0Old σ π y = some v' ∧ σ.Adjacent v v' := by
  rcases x with a | c <;> rcases y with a' | c'
  · exact False.elim h
  · have h' : (d0Decorated σ π).shape.index a c' ≠ 0 := h
    rcases lt_freshSq_or_eq_liftSquare σ π a with ha | ⟨a, rfl⟩
    · exact absurd (d0Decorated_index_eq_zero_of_fresh_square σ π _ c' ha) h'
    rcases lt_freshCi_or_eq_liftCircle σ π c' with hc | ⟨c', rfl⟩
    · exact absurd (d0Decorated_index_eq_zero_of_fresh_circle σ π _ _ hc) h'
    refine ⟨.inl a, .inr c', d0Old_liftSquare σ π a, d0Old_liftCircle σ π c', ?_⟩
    show σ.index a c' ≠ 0
    rwa [← d0Decorated_index_lift σ π a c']
  · have h' : (d0Decorated σ π).shape.index a' c ≠ 0 := h
    rcases lt_freshSq_or_eq_liftSquare σ π a' with ha | ⟨a', rfl⟩
    · exact absurd (d0Decorated_index_eq_zero_of_fresh_square σ π _ c ha) h'
    rcases lt_freshCi_or_eq_liftCircle σ π c with hc | ⟨c, rfl⟩
    · exact absurd (d0Decorated_index_eq_zero_of_fresh_circle σ π _ _ hc) h'
    refine ⟨.inr c, .inl a', d0Old_liftCircle σ π c, d0Old_liftSquare σ π a', ?_⟩
    show σ.index a' c ≠ 0
    rwa [← d0Decorated_index_lift σ π a' c]
  · exact False.elim h

/-- At an untouched vertex, `d0Raw` and the decorated shape have the same edges. -/
private theorem d0Raw_adjacent_iff (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (x y : (d0Raw σ π β b).Vertex) (h1 : x ≠ .inl (d0Decorated σ π).sq)
    (h2 : x ≠ .inr (d0Decorated σ π).out) (h3 : ∀ t, x ≠ .inr ((d0Decorated σ π).dec t)) :
    (d0Raw σ π β b).Adjacent x y ↔ (d0Decorated σ π).shape.Adjacent x y := by
  rcases x with a | c <;> rcases y with a' | c'
  · exact Iff.rfl
  · have ha : a ≠ (d0Decorated σ π).sq := fun h => h1 (congrArg Sum.inl h)
    show (d0Raw σ π β b).index a c' ≠ 0 ↔ (d0Decorated σ π).shape.index a c' ≠ 0
    rw [d0Raw_index_of_ne σ π β b a c' ha]
  · have hout : c ≠ (d0Decorated σ π).out := fun h => h2 (congrArg Sum.inr h)
    have hc : ∀ t, (d0Decorated σ π).dec t ≠ c := fun t h => h3 t (congrArg Sum.inr h.symm)
    show (d0Raw σ π β b).index a' c ≠ 0 ↔ (d0Decorated σ π).shape.index a' c ≠ 0
    by_cases ha : a' = (d0Decorated σ π).sq
    · rw [d0Raw_index_of_eq σ π β b ha, d0Row_of_ne σ π β b c hout hc, ha]
    · rw [d0Raw_index_of_ne σ π β b a' c ha]
  · exact Iff.rfl

/-- Changed vertices are touched: a new vertex is the fresh lift sample (the decorated square) or
the fresh output circle, and a new edge lies in the decorated row, at `L`, `R` or `out`. -/
theorem d0Transfer_changed_subset (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : (d0Transfer σ π β b).changed ⊆ d0Touched σ π β b := by
  intro w hw
  simp only [Transfer.changed, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  simp only [d0Touched, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hnt
  push Not at hnt
  rcases hw with h | ⟨u, hadj, hno⟩
  · rcases eq_sq_or_out_of_d0Old_eq_none σ π (pruneVertexEquiv (d0Raw σ π β b) w).1 h
      with h1 | h1
    · exact hnt.1 h1
    · exact hnt.2.1 h1
  · apply hno
    have h1 := (prune_adjacent_iff (d0Raw σ π β b) w u).mp hadj
    rw [d0Raw_adjacent_iff σ π β b _ _ hnt.1 hnt.2.1 hnt.2.2] at h1
    exact exists_d0Old_of_adjacent σ π _ _ h1

private theorem adjacent_liftVertex (σ : BipartiteShape) (π : D0Pattern σ) (v v' : σ.Vertex)
    (h : σ.Adjacent v v') :
    (d0Decorated σ π).shape.Adjacent (liftVertex σ π v) (liftVertex σ π v') := by
  rcases v with a | c <;> rcases v' with a' | c'
  · exact False.elim h
  · show (d0Decorated σ π).shape.index (liftSquare σ π a) (liftCircle σ π c') ≠ 0
    rw [d0Decorated_index_lift]
    exact h
  · show (d0Decorated σ π).shape.index (liftSquare σ π a') (liftCircle σ π c) ≠ 0
    rw [d0Decorated_index_lift]
    exact h
  · exact False.elim h

/-- Orphans are touched: an untouched vertex keeps all its edges, so it stays adjacent to the copy
of its parent, which is therefore kept. -/
theorem d0Transfer_orphans_subset (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (T : GeometricWord.Traversal σ) :
    (d0Transfer σ π β b).orphans T ⊆ d0Touched σ π β b := by
  intro w hw
  simp only [Transfer.orphans, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨v, hv, hvr, hk⟩ := hw
  simp only [d0Touched, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hnt
  push Not at hnt
  apply hk
  have hx : (pruneVertexEquiv (d0Raw σ π β b) w).1 = liftVertex σ π v :=
    eq_liftVertex_of_d0Old_eq_some σ π _ v hv
  -- the untouched copy of `v` stays adjacent to the copy of the parent of `v`
  have hR : (d0Raw σ π β b).Adjacent (liftVertex σ π (T.parent v))
      (pruneVertexEquiv (d0Raw σ π β b) w).1 :=
    ((d0Raw_adjacent_iff σ π β b _ _ hnt.1 hnt.2.1 hnt.2.2).mpr
      (hx ▸ adjacent_liftVertex σ π _ _ (T.parent_adj v hvr).symm)).symm
  have hkept : IsKept (d0Raw σ π β b) (liftVertex σ π (T.parent v)) :=
    isKept_of_adjacent _ _ _ hR
  have e := congrArg Subtype.val
    (Equiv.apply_symm_apply (pruneVertexEquiv (d0Raw σ π β b)) ⟨_, hkept⟩)
  unfold Transfer.Keeps
  refine ⟨v, (pruneVertexEquiv (d0Raw σ π β b)).symm ⟨_, hkept⟩, hv, hvr, ?_, ?_⟩
  · exact (congrArg (d0Old σ π) e).trans (d0Old_liftVertex σ π _)
  · exact (prune_adjacent_iff (d0Raw σ π β b) _ w).mpr
      ((congrArg (fun z => (d0Raw σ π β b).Adjacent z (pruneVertexEquiv (d0Raw σ π β b) w).1)
        e).mpr hR)

/-! ## New vertices -/

/-- Fresh decorated vertices are coded below `freshSq π + freshCi π`. -/
private theorem code_lt_of_d0Old_eq_none (σ : BipartiteShape) (π : D0Pattern σ)
    (x : (d0Decorated σ π).shape.Vertex) (h : d0Old σ π x = none) :
    Sum.elim (fun u : Fin (d0Decorated σ π).shape.squares => (u : ℕ))
      (fun c : Fin (d0Decorated σ π).shape.circles => freshSq π + (c : ℕ)) x <
      freshSq π + freshCi π := by
  rcases x with u | c
  · have h1 := lt_freshSq_of_d0Old_eq_none h
    simp only [Sum.elim_inl]
    omega
  · have h1 := lt_freshCi_of_d0Old_eq_none h
    simp only [Sum.elim_inr]
    omega

/-- The code of fresh decorated vertices is injective. -/
private theorem code_inj_of_d0Old_eq_none (σ : BipartiteShape) (π : D0Pattern σ)
    (x x' : (d0Decorated σ π).shape.Vertex) (h : d0Old σ π x = none)
    (h' : d0Old σ π x' = none)
    (he : Sum.elim (fun u : Fin (d0Decorated σ π).shape.squares => (u : ℕ))
        (fun c : Fin (d0Decorated σ π).shape.circles => freshSq π + (c : ℕ)) x =
      Sum.elim (fun u : Fin (d0Decorated σ π).shape.squares => (u : ℕ))
        (fun c : Fin (d0Decorated σ π).shape.circles => freshSq π + (c : ℕ)) x') :
    x = x' := by
  rcases x with u | c <;> rcases x' with u' | c'
  · simp only [Sum.elim_inl] at he
    exact congrArg Sum.inl (Fin.ext he)
  · have h1 := lt_freshSq_of_d0Old_eq_none h
    simp only [Sum.elim_inl, Sum.elim_inr] at he
    omega
  · have h1 := lt_freshSq_of_d0Old_eq_none h'
    simp only [Sum.elim_inl, Sum.elim_inr] at he
    omega
  · simp only [Sum.elim_inr] at he
    exact congrArg Sum.inr (Fin.ext (by omega))

/-- At most two vertices are new: the fresh lift sample and the fresh output circle. -/
theorem card_d0Transfer_new_le (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) :
    (Finset.univ.filter fun w => (d0Transfer σ π β b).old w = none).card ≤ 2 := by
  have hfresh : freshSq π + freshCi π ≤ 2 := by
    unfold freshSq freshCi
    split_ifs <;> omega
  have key : (Finset.univ.filter fun w => (d0Transfer σ π β b).old w = none).card ≤
      (Finset.range (freshSq π + freshCi π)).card := by
    refine Finset.card_le_card_of_injOn
      (fun w => Sum.elim (fun u : Fin (d0Decorated σ π).shape.squares => (u : ℕ))
        (fun c : Fin (d0Decorated σ π).shape.circles => freshSq π + (c : ℕ))
        (pruneVertexEquiv (d0Raw σ π β b) w).1) ?_ ?_
    · intro w hw
      have hw' := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      rw [Finset.mem_coe, Finset.mem_range]
      exact code_lt_of_d0Old_eq_none σ π (pruneVertexEquiv (d0Raw σ π β b) w).1 hw'
    · intro w hw w' hw' h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw')).2
      exact (pruneVertexEquiv (d0Raw σ π β b)).injective
        (Subtype.ext (code_inj_of_d0Old_eq_none σ π (pruneVertexEquiv (d0Raw σ π β b) w).1
          (pruneVertexEquiv (d0Raw σ π β b) w').1 h1 h2 h))
  rw [Finset.card_range] at key
  exact key.trans hfresh

/-! ## The transferred traversal and branch weights -/

/-- The new-vertex data of the transfer: new vertices ranked by `Fintype.equivFin`, greedy
parents. -/
private noncomputable def d0NewData (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : (d0Transfer σ π β b).NewData :=
  Transfer.NewData.greedy (d0Transfer σ π β b)
    (fun w => (Fintype.equivFin (d0Shape σ π β b).Vertex w : ℕ))
    (fun _ _ _ _ h => (Fintype.equivFin _).injective (Fin.ext h))

/-- The traversal of a `𝒟₀` term shape transferred from a traversal `T` of `σ` along
`d0Transfer`. Old vertices keep their rank; old roots stay roots, and every other old vertex keeps
its parent when that parent survives as an active neighbor of it, and becomes a root otherwise.
The (at most two) new vertices are ranked after all old ones, in the order of `Fintype.equivFin`;
each hangs at an active neighbor of smaller rank when there is one, and is a root otherwise. -/
noncomputable def d0Traversal (σ : BipartiteShape) (T : GeometricWord.Traversal σ)
    (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    GeometricWord.Traversal (d0Shape σ π β b) :=
  T.transfer (d0Transfer σ π β b) (d0NewData σ π β b)

/-- The transferred traversal has at most four more exceptional vertices: only changed vertices,
which are touched, can become exceptional. -/
theorem d0Traversal_exceptionalCount_le (σ : BipartiteShape) (T : GeometricWord.Traversal σ)
    (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    (d0Traversal σ T π β b).exceptionalCount ≤ T.exceptionalCount + 4 := by
  have h1 := (Transfer.transfer_exceptionalCount_le (d0Transfer σ π β b) T
    (d0NewData σ π β b)).trans (Nat.add_le_add_left (Finset.card_filter_le _ _) _)
  have h2 := Finset.card_le_card (d0Transfer_changed_subset σ π β b)
  have h3 := card_d0Touched_le σ π β b
  unfold d0Traversal
  omega

/-- The transferred traversal has at most six more roots: at most four orphans (all touched) and
at most two new vertices. -/
theorem d0Traversal_roots_card_le (σ : BipartiteShape) (T : GeometricWord.Traversal σ)
    (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    (d0Traversal σ T π β b).roots.card ≤ T.roots.card + 6 := by
  have h1 := Transfer.transfer_roots_card_le (d0Transfer σ π β b) T (d0NewData σ π β b)
  have h2 := Finset.card_le_card (d0Transfer_orphans_subset σ π β b T)
  have h3 := card_d0Touched_le σ π β b
  have h4 := card_d0Transfer_new_le σ π β b
  have h5 : (Finset.univ.filter (fun w => (d0Transfer σ π β b).old w = none ∧
      (d0NewData σ π β b).parent w = none)).card ≤
      (Finset.univ.filter fun w => (d0Transfer σ π β b).old w = none).card := by
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.1
  unfold d0Traversal
  omega

/-- The transferred branch weights of a `𝒟₀` term shape: unchanged vertices keep the weight of
their old vertex, and changed vertices (all touched) cost `D!` when exceptional and `1`
otherwise, for an active-degree bound `D` of the term shape. -/
noncomputable def d0Weights {σ : BipartiteShape} {T : GeometricWord.Traversal σ}
    (W : GeometricWord.BranchWeighted.BranchWeights T) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) {D : ℕ}
    (hD : ∀ x, GeometricWord.activeDegree (d0Shape σ π β b) x ≤ D) :
    GeometricWord.BranchWeighted.BranchWeights (d0Traversal σ T π β b) :=
  W.transfer (d0Transfer σ π β b) (d0NewData σ π β b) hD

/-- For branch weights `W` of a traversal of `σ` and an active-degree bound `D` of the term shape
`d0Shape σ π β b`, the transferred branch weights cost at most `D!^4` times `W`: the product of
their weights is at most `D!^4` times the product of the weights of `W`. -/
theorem d0Weights_factor_le {σ : BipartiteShape} {T : GeometricWord.Traversal σ}
    (W : GeometricWord.BranchWeighted.BranchWeights T) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) {D : ℕ}
    (hD : ∀ x, GeometricWord.activeDegree (d0Shape σ π β b) x ≤ D) :
    (d0Weights W π β b hD).factor ≤ W.factor * D.factorial ^ 4 := by
  unfold d0Weights
  apply (W.factor_transfer_le _ _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.factorial_pos _)
  exact (Finset.card_filter_le _ _).trans ((Finset.card_le_card
    (d0Transfer_changed_subset σ π β b)).trans (card_d0Touched_le σ π β b))

/-! ## Admissibility -/

/-- **A non-isolated output is admissible** (no hypothesis on `σ`): if the boundary circle of the
raw term shape is active, the term shape is admissible. -/
theorem admissible_d0Shape (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (h : ∃ u, (d0Raw σ π β b).index u (d0Raw σ π β b).left ≠ 0) :
    GeometricWord.Admissible (d0Shape σ π β b) :=
  admissible_prune_of_left_eq_right (d0Raw σ π β b) (d0Raw_left_eq_right σ π β b) h

end BetaInsertion

end EllipsoidFitting.Graph
