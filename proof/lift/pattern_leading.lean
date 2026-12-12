import proof.lift.pattern_wrap
import proof.shape.iso

/-!
# Leading terms of framed shapes

In the pattern expansion of `P M(τ)` for a framed shape `τ`, the fresh term is `M(wrap τ)`, the
boundary pairs `(L, R)` and `(R, L)` are `(m − sq)/d²` times `M(τ)` and `M(τ)ᵀ`, and the root
return at a root `t` (both boundary circles are `h₁`-leaves of `t`) is `(d − circles)^{(2)}/d²`
times `M(τ)`. This gives the exact framed and rooted expansions of `P M(τ)` with an explicit
remainder, the leading terms of non-rooted and of rooted framed shapes, and the leaf instance of
the rooted hypotheses.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace PatternExpansion

open BipartiteShape WrapTelescope

variable {d m : ℕ}

/-! ## Leading sets and the exact expansions -/

/-- Fresh term and the two boundary pairs of a framed shape. -/
noncomputable def framedLeading (τ : FramedShape) :
    Finset (Pattern τ.toShape × (Fin 4 → Bool)) :=
  { ((none, none, none), fun _ => true),
    ((none, some τ.toShape.left, some τ.toShape.right), ![true, true, false, false]),
    ((none, some τ.toShape.right, some τ.toShape.left), ![true, true, false, false]) }

/-- The terms of `framedLeading` and the root return at `t`. -/
noncomputable def rootedLeading (τ : FramedShape) (t : Fin τ.toShape.squares) :
    Finset (Pattern τ.toShape × (Fin 4 → Bool)) :=
  insert ((some t, none, none), ![true, true, false, false]) (framedLeading τ)

/-- The three terms of `framedLeading`. -/
private theorem mem_framedLeading_iff (τ : FramedShape) (p : Pattern τ.toShape × (Fin 4 → Bool)) :
    p ∈ framedLeading τ ↔ p = ((none, none, none), fun _ => true) ∨
      p = ((none, some τ.toShape.left, some τ.toShape.right), ![true, true, false, false]) ∨
      p = ((none, some τ.toShape.right, some τ.toShape.left), ![true, true, false, false]) := by
  simp only [framedLeading, Finset.mem_insert, Finset.mem_singleton]

/-- The terms of `framedLeading` sum to the wrap plus the two boundary pairs. -/
private theorem sum_framedLeading (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    ∑ j ∈ framedLeading τ,
        termCoeff τ.toShape d m j.1 j.2 • (termShape τ.toShape j.1 j.2).matrix v =
      τ.wrap.toShape.matrix v +
        (((m - τ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2) •
          (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) := by
  have hLR : τ.toShape.left ≠ τ.toShape.right := FramedShape.boundary_distinct τ
  have e1 := termCoeff_smul_fresh (d := d) (m := m) τ v
  have e2 := termCoeff_smul_boundaryPair (d := d) (m := m) τ.toShape hLR v
  have e3 := termCoeff_smul_boundaryPair_swap (d := d) (m := m) τ.toShape hLR v
  have h1 : (((none, none, none), fun _ => true) : Pattern τ.toShape × (Fin 4 → Bool)) ∉
      ({((none, some τ.toShape.left, some τ.toShape.right), ![true, true, false, false]),
        ((none, some τ.toShape.right, some τ.toShape.left), ![true, true, false, false])} :
        Finset (Pattern τ.toShape × (Fin 4 → Bool))) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => absurd (congrArg (fun j => j.1.2.1) h).symm (Option.some_ne_none _),
      fun h => absurd (congrArg (fun j => j.1.2.1) h).symm (Option.some_ne_none _)⟩
  have h2 : (((none, some τ.toShape.left, some τ.toShape.right), ![true, true, false, false]) :
      Pattern τ.toShape × (Fin 4 → Bool)) ∉
      ({((none, some τ.toShape.right, some τ.toShape.left), ![true, true, false, false])} :
        Finset (Pattern τ.toShape × (Fin 4 → Bool))) := by
    rw [Finset.mem_singleton]
    intro h
    exact hLR (Option.some.inj (congrArg (fun j => j.1.2.1) h))
  rw [framedLeading, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, e1, e2, e3]
  have hs : (τ.toShape.squares : ℕ) = τ.squares := rfl
  rw [hs, smul_add]

/-- **Framed expansion (exact, any framed shape).** `P M(τ)` is the wrap, plus the two boundary
pairs `(m − sq)/d² · (M(τ) + M(τ)ᵀ)`, plus every other term. -/
theorem offdiagLiftConstraint_framed_eq (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    offdiagLiftConstraint v (τ.toShape.matrix v) =
      τ.wrap.toShape.matrix v +
        (((m - τ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2) •
          (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) +
        ∑ j ∈ Finset.univ \ framedLeading τ,
          termCoeff τ.toShape d m j.1 j.2 • (termShape τ.toShape j.1 j.2).matrix v := by
  rw [offdiagLiftConstraint_eq_terms, ← Fintype.sum_prod_type',
    ← Finset.sum_sdiff (Finset.subset_univ (framedLeading τ)), sum_framedLeading τ v]
  abel

/-- **Rooted expansion (exact).** For a root `t` the boundary pairs merge (the matrix is
symmetric) and the root return adds `(d − circles)^{(2)}/d²`. The leaf is the case `τ = leaf`,
`t = 0`, with coefficient `((d − 3)^{(2)} + 2(m − 1))/d²`. -/
theorem offdiagLiftConstraint_rooted_eq (τ : FramedShape) (t : Fin τ.toShape.squares)
    (hL : τ.toShape.index t τ.toShape.left = 1) (hR : τ.toShape.index t τ.toShape.right = 1)
    (hu : ∀ u, u ≠ t → τ.toShape.index u τ.toShape.left = 0 ∧
      τ.toShape.index u τ.toShape.right = 0)
    (v : Fin m → Fin d → ℝ) :
    offdiagLiftConstraint v (τ.toShape.matrix v) =
      τ.wrap.toShape.matrix v +
        ((((d - (τ.interior + 2)).descFactorial 2 : ℕ) + 2 * ((m - τ.squares : ℕ) : ℝ)) /
          (d : ℝ) ^ 2) • τ.toShape.matrix v +
        ∑ j ∈ Finset.univ \ rootedLeading τ t,
          termCoeff τ.toShape d m j.1 j.2 • (termShape τ.toShape j.1 j.2).matrix v := by
  have hsymm : (τ.toShape.matrix v)ᵀ = τ.toShape.matrix v :=
    matrix_isSymm_of_index_left_eq τ.toShape (fun s => by
      by_cases hs : s = t
      · rw [hs, hL, hR]
      · rw [(hu s hs).1, (hu s hs).2]) v
  have hrr := termCoeff_smul_rootReturn (d := d) (m := m) τ.toShape t
    (FramedShape.boundary_distinct τ) hL hR hu v
  have hmem : ((some t, none, none), ![true, true, false, false]) ∉ framedLeading τ := fun h => by
    rcases (mem_framedLeading_iff τ _).1 h with e | e | e <;> cases e
  rw [offdiagLiftConstraint_eq_terms, ← Fintype.sum_prod_type',
    ← Finset.sum_sdiff (Finset.subset_univ (rootedLeading τ t)), rootedLeading,
    Finset.sum_insert hmem, sum_framedLeading τ v, hrr, hsymm]
  have hcd : (((d - τ.toShape.circles).descFactorial 2 : ℕ) : ℝ) =
      (((d - (τ.interior + 2)).descFactorial 2 : ℕ) : ℝ) := rfl
  rw [hcd]
  module

/-! ## The leading criteria

A valid term of an admissible framed shape is leading iff it is a term of `framedLeading`, the root
return at a root, or an inner pair at a root that removes one square and two circles. Without a
root only `framedLeading` remains; at the unique root of a rooted shape whose root row is not four
`h₁` edges, only `rootedLeading` remains among the off-diagonal terms. -/

/-! ### The leading kinds -/

/-- Inner pair `(t, x, y)` with `x ≠ y`: one removed square and two removed circles force the row
of `t` to be four `h₁` edges (its entries are at most `1` and sum to `4`). -/
private theorem sum_index_eq_four_and_index_le_one_of_innerPair (τ : FramedShape)
    (hσ : GeometricWord.Admissible τ.toShape) (t : Fin τ.toShape.squares)
    (x y : Fin τ.toShape.circles) (b : Fin 4 → Bool)
    (hv : TermValid τ.toShape (some t, some x, some y) b) (hxy : x ≠ y)
    (hs : removedSquares τ.toShape (some t, some x, some y) b = 1)
    (hc : removedCircles τ.toShape (some t, some x, some y) b = 2) :
    (∑ w, τ.toShape.index t w) = 4 ∧ ∀ w, τ.toShape.index t w ≤ 1 := by
  -- the old boundary `L, R` avoids the new boundary `x, y`, and both are lowered
  obtain ⟨⟨-, h20, h21, h30, h31⟩, -, hb2, hb3⟩ :=
    (removedCircles_eq_two_iff_of_valid _ hσ _ b hv).1 hc
  have hx0 : (x : ℕ) ≠ 0 := Ne.symm h20
  have hy0 : (y : ℕ) ≠ 0 := Ne.symm h21
  have hx1 : (x : ℕ) ≠ 1 := Ne.symm h30
  have hy1 : (y : ℕ) ≠ 1 := Ne.symm h31
  have hrow := (removedSquares_eq_one_iff _ hσ _ b).1 hs
  have hD0 : ((decorated τ.toShape (some t, some x, some y)).dec 0 : ℕ) = (x : ℕ) := rfl
  have hD1 : ((decorated τ.toShape (some t, some x, some y)).dec 1 : ℕ) = (y : ℕ) := rfl
  have hD2 : ((decorated τ.toShape (some t, some x, some y)).dec 2 : ℕ) = 0 := rfl
  have hD3 : ((decorated τ.toShape (some t, some x, some y)).dec 3 : ℕ) = 1 := rfl
  have hr : ∀ w : Fin τ.toShape.circles,
      (decorated τ.toShape (some t, some x, some y)).shape.index
        (decorated τ.toShape (some t, some x, some y)).sq w = τ.toShape.index t w := fun w => rfl
  have hxy' : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
  have hT : ∀ w : Fin τ.toShape.circles, (0 : ℤ) = (τ.toShape.index t w : ℤ) +
      ((if (x : ℕ) = (w : ℕ) then choiceSign (b 0) else 0) +
        (if (y : ℕ) = (w : ℕ) then choiceSign (b 1) else 0) +
        (if 0 = (w : ℕ) then -1 else 0) + (if 1 = (w : ℕ) then -1 else 0)) := by
    intro w
    have h := termRow_eq_add_of_valid _ _ b hv w
    rw [hrow w, Nat.cast_zero, hr w, hD0, hD1, hD2, hD3, hb2, hb3] at h
    exact h
  have hb0 : b 0 = false := by
    have h := hT x
    rcases choiceSign_eq_one_or_eq_neg_one (b 0) with e | ⟨-, e⟩
    · rw [e] at h
      split_ifs at h <;> omega
    · exact e
  have hb1 : b 1 = false := by
    have h := hT y
    rcases choiceSign_eq_one_or_eq_neg_one (b 1) with e | ⟨-, e⟩
    · rw [e] at h
      split_ifs at h <;> omega
    · exact e
  constructor
  · -- the total row: four lowerings take it from `∑ w, index t w` to `0`
    have hsum := sum_linIndex _ _ b hv
    have h0 : (∑ w, linIndex 4 ((decorated τ.toShape (some t, some x, some y)).shape.index
        (decorated τ.toShape (some t, some x, some y)).sq)
        (decorated τ.toShape (some t, some x, some y)).dec b w) = 0 :=
      Finset.sum_eq_zero (fun w _ => hrow w)
    have e : (∑ w, (decorated τ.toShape (some t, some x, some y)).shape.index
        (decorated τ.toShape (some t, some x, some y)).sq w) = ∑ w, τ.toShape.index t w := rfl
    rw [h0, e, Finset.card_filter, Finset.card_filter, Fin.sum_univ_four, Fin.sum_univ_four, hb0,
      hb1, hb2, hb3] at hsum
    norm_num at hsum
    have h4 : ((∑ w, τ.toShape.index t w : ℕ) : ℤ) = 4 := by
      push_cast
      linarith
    exact_mod_cast h4
  · intro w
    have h := hT w
    rw [hb0, hb1] at h
    simp only [choiceSign, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h <;> omega

/-! ### The classification -/

/-- A valid term of a framed shape is leading iff it is a term of `framedLeading`, or its sample `t`
is a root and it is the root return at `t` or an inner pair at `t` that removes one square and two
circles. -/
private theorem isLeading_iff_mem_framedLeading_or_root (τ : FramedShape)
    (hσ : GeometricWord.Admissible τ.toShape) (π : Pattern τ.toShape) (b : Fin 4 → Bool)
    (hv : TermValid τ.toShape π b) :
    IsLeading τ.toShape π b ↔ (π, b) ∈ framedLeading τ ∨
      ∃ t, (τ.toShape.index t τ.toShape.left = 1 ∧ τ.toShape.index t τ.toShape.right = 1 ∧
          ∀ u, u ≠ t → τ.toShape.index u τ.toShape.left = 0 ∧
            τ.toShape.index u τ.toShape.right = 0) ∧
        ((π, b) = ((some t, none, none), ![true, true, false, false]) ∨
          ∃ x y, π = (some t, some x, some y) ∧ removedSquares τ.toShape π b = 1 ∧
            removedCircles τ.toShape π b = 2) := by
  rw [mem_framedLeading_iff]
  rcases π with ⟨_ | t, _ | x, _ | y⟩
  · -- the fresh term
    obtain rfl := eq_all_true_of_termValid_fresh τ b hv
    exact iff_of_true (Or.inl rfl) (Or.inl (Or.inl rfl))
  · -- mixed kind: neither side holds
    refine iff_of_false ?_ ?_
    · rintro (h | ⟨-, h2, -, -⟩ | ⟨h1, -, -, -⟩ | ⟨h1, -, -, -, -⟩)
      · cases h
      · exact h2 rfl
      · exact h1 rfl
      · exact h1 rfl
    · rintro ((h | h | h) | ⟨t', -, h | ⟨x', y', h, -⟩⟩) <;> cases h
  · -- mixed kind
    refine iff_of_false ?_ ?_
    · rintro (h | ⟨-, -, h3, -⟩ | ⟨h1, -, -, -⟩ | ⟨h1, -, -, -, -⟩)
      · cases h
      · exact h3 rfl
      · exact h1 rfl
      · exact h1 rfl
    · rintro ((h | h | h) | ⟨t', -, h | ⟨x', y', h, -⟩⟩) <;> cases h
  · -- boundary pair: the fresh square is removed
    have hlead : IsLeading τ.toShape (none, some x, some y) b ↔
        removedSquares τ.toShape (none, some x, some y) b = 1 := by
      refine ⟨?_, fun h => Or.inr (Or.inl ⟨rfl, Option.some_ne_none x, Option.some_ne_none y, h⟩)⟩
      rintro (h | ⟨-, -, -, h⟩ | ⟨h1, -, -, -⟩ | ⟨h1, -, -, -, -⟩)
      · cases h
      · exact h
      · exact absurd rfl h1
      · exact absurd rfl h1
    rw [hlead, removedSquares_eq_one_iff _ hσ, termRow_eq_zero_iff_boundaryPair τ x y b hv]
    constructor
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
    · rintro ((h | h | h) | ⟨t', -, h | ⟨x', y', h, -⟩⟩) <;> cases h
      · exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
  · -- root return: two circles are removed
    have hlead : IsLeading τ.toShape (some t, none, none) b ↔
        removedCircles τ.toShape (some t, none, none) b = 2 := by
      refine ⟨?_, fun h => Or.inr (Or.inr (Or.inl ⟨Option.some_ne_none t, rfl, rfl, h⟩))⟩
      rintro (h | ⟨h1, -, -, -⟩ | ⟨-, -, -, h⟩ | ⟨-, h2, -, -, -⟩)
      · cases h
      · cases h1
      · exact h
      · exact absurd rfl h2
    rw [hlead, removedCircles_rootReturn_eq_two_iff τ hσ t b hv]
    constructor
    · rintro ⟨hroot, rfl⟩
      exact Or.inr ⟨t, hroot, Or.inl rfl⟩
    · rintro ((h | h | h) | ⟨t', hroot, h | ⟨x', y', h, -⟩⟩) <;> cases h
      exact ⟨hroot, rfl⟩
  · -- mixed kind
    refine iff_of_false ?_ ?_
    · rintro (h | ⟨h1, -, -, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, h2, -, -, -⟩)
      · cases h
      · cases h1
      · cases h3
      · exact h2 rfl
    · rintro ((h | h | h) | ⟨t', -, h | ⟨x', y', h, -⟩⟩) <;> cases h
  · -- mixed kind
    refine iff_of_false ?_ ?_
    · rintro (h | ⟨h1, -, -, -⟩ | ⟨-, h2, -, -⟩ | ⟨-, -, h3, -, -⟩)
      · cases h
      · cases h1
      · cases h2
      · exact h3 rfl
    · rintro ((h | h | h) | ⟨t', -, h | ⟨x', y', h, -⟩⟩) <;> cases h
  · -- inner pair: one square and two circles are removed, so `t` is a root
    have hlead : IsLeading τ.toShape (some t, some x, some y) b ↔
        removedSquares τ.toShape (some t, some x, some y) b = 1 ∧
          removedCircles τ.toShape (some t, some x, some y) b = 2 := by
      refine ⟨?_, fun ⟨hs, hc⟩ => Or.inr (Or.inr (Or.inr ⟨Option.some_ne_none t,
        Option.some_ne_none x, Option.some_ne_none y, hs, hc⟩))⟩
      rintro (h | ⟨h1, -, -, -⟩ | ⟨-, h2, -, -⟩ | ⟨-, -, -, hs, hc⟩)
      · cases h
      · cases h1
      · cases h2
      · exact ⟨hs, hc⟩
    rw [hlead]
    constructor
    · rintro ⟨hs, hc⟩
      obtain ⟨-, hroot, -⟩ := (removedCircles_eq_two_iff_of_valid _ hσ _ b hv).1 hc
      exact Or.inr ⟨t, hroot, Or.inr ⟨x, y, rfl, hs, hc⟩⟩
    · rintro ((h | h | h) | ⟨t', -, h | ⟨x', y', h, hs, hc⟩⟩) <;> cases h
      exact ⟨hs, hc⟩

/-- **Non-rooted framed shapes:** exactly the three terms of `framedLeading` are leading. No
off-diagonality hypothesis: a diagonal pattern is never leading here (the root return and the inner
pair need a root, a boundary pair needs `{x, y} = {L, R}`). -/
theorem isLeading_framed_iff (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (hroot : ∀ t, τ.toShape.index t τ.toShape.left = 1 → τ.toShape.index t τ.toShape.right = 1 →
      ∃ u, u ≠ t ∧ (τ.toShape.index u τ.toShape.left ≠ 0 ∨ τ.toShape.index u τ.toShape.right ≠ 0))
    (π : Pattern τ.toShape) (b : Fin 4 → Bool) (hv : TermValid τ.toShape π b) :
    IsLeading τ.toShape π b ↔ (π, b) ∈ framedLeading τ := by
  refine (isLeading_iff_mem_framedLeading_or_root τ hσ π b hv).trans (or_iff_left ?_)
  -- a root contradicts `hroot`
  rintro ⟨t, ⟨hL, hR, hu⟩, -⟩
  obtain ⟨u, hut, hne | hne⟩ := hroot t hL hR
  · exact hne (hu u hut).1
  · exact hne (hu u hut).2

/-- **Rooted framed shapes without an inner pair** (the root row is not four `h₁` edges): a valid
off-diagonal term is leading iff it is one of the four terms of `rootedLeading`. -/
theorem isLeading_rooted_iff (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (t : Fin τ.toShape.squares)
    (hL : τ.toShape.index t τ.toShape.left = 1) (hR : τ.toShape.index t τ.toShape.right = 1)
    (hu : ∀ u, u ≠ t → τ.toShape.index u τ.toShape.left = 0 ∧
      τ.toShape.index u τ.toShape.right = 0)
    (hinner : (∑ w, τ.toShape.index t w) ≠ 4 ∨ ∃ w, 1 < τ.toShape.index t w)
    (π : Pattern τ.toShape) (b : Fin 4 → Bool) (hv : TermValid τ.toShape π b)
    (hnd : (decorated τ.toShape π).shape.left ≠ (decorated τ.toShape π).shape.right) :
    IsLeading τ.toShape π b ↔ (π, b) ∈ rootedLeading τ t := by
  -- `t` is the only root
  have huniq : ∀ t' : Fin τ.toShape.squares, τ.toShape.index t' τ.toShape.left = 1 → t' = t := by
    intro t' h'
    by_contra hne
    have h0 := (hu t' hne).1
    omega
  rw [isLeading_iff_mem_framedLeading_or_root τ hσ π b hv, rootedLeading, Finset.mem_insert]
  constructor
  · rintro (h | ⟨t', ⟨hL', -, -⟩, h | ⟨x, y, rfl, hs, hc⟩⟩)
    · exact Or.inr h
    · obtain rfl := huniq t' hL'
      exact Or.inl h
    · -- an inner pair at the root is excluded by `hinner`
      obtain rfl := huniq t' hL'
      obtain ⟨hsum, hle⟩ :=
        sum_index_eq_four_and_index_le_one_of_innerPair τ hσ _ x y b hv hnd hs hc
      rcases hinner with h | ⟨w, hw⟩
      · exact absurd hsum h
      · exact absurd (hle w) (by omega)
  · rintro (h | h)
    · exact Or.inr ⟨t, ⟨hL, hR, hu⟩, Or.inl h⟩
    · exact Or.inl h

/-! ## The leaf instance

The hypotheses of the rooted expansion and of the rooted criterion hold for the leaf at its unique
square `0`. -/

/-- The unique square of the leaf meets the left boundary circle once. -/
theorem leaf_index_left : FramedShape.leaf.toShape.index ⟨0, by decide⟩
    FramedShape.leaf.toShape.left = 1 := rfl

/-- The unique square of the leaf meets the right boundary circle once. -/
theorem leaf_index_right : FramedShape.leaf.toShape.index ⟨0, by decide⟩
    FramedShape.leaf.toShape.right = 1 := rfl

/-- No other square of the leaf meets a boundary circle (vacuously: the leaf has one square). -/
theorem leaf_index_other (u : Fin FramedShape.leaf.toShape.squares) (hu : u ≠ ⟨0, by decide⟩) :
    FramedShape.leaf.toShape.index u FramedShape.leaf.toShape.left = 0 ∧
      FramedShape.leaf.toShape.index u FramedShape.leaf.toShape.right = 0 :=
  absurd (Fin.ext (by have h1 : u.val < 1 := u.isLt; show u.val = 0; omega)) hu

/-- The row of the leaf's square is not the indicator of four circles (it has an entry `2`). -/
theorem leaf_inner : (∑ w, FramedShape.leaf.toShape.index ⟨0, by decide⟩ w) ≠ 4 ∨
    ∃ w, 1 < FramedShape.leaf.toShape.index ⟨0, by decide⟩ w :=
  Or.inr ⟨⟨2, by decide⟩, by decide⟩

end PatternExpansion

end EllipsoidFitting.Graph
