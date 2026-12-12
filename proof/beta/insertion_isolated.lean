import proof.geometric.word_branch
import proof.lift.pattern_expansion
import graph.offdiag.graph_terminal_decay

/-!
# Isolated boundary circles: redesignation, and facts on diagonal and pruned shapes

Notation: `M(σ) = σ.matrix v` is the matrix of a shape `σ` at the samples `v`, `Tr` the trace,
`1` the identity matrix and `‖Z‖_F` the Frobenius norm of a `d × d` matrix,
`‖Z‖_F² = frobInner Z Z`. A square or circle is *active* if it carries an edge (a nonzero index)
and *isolated* otherwise. The *left boundary column* of `σ` is `u ↦ σ.index u σ.left`; it is zero
iff the left boundary circle is isolated. A shape is *diagonal* if `left = right`.

A diagonal shape `ρ` whose boundary circle is isolated is not admissible, so the geometric word
bound does not apply to it. Its matrix is rewritten through the shapes `withoutLeft ρ w`: `ρ`
without its left boundary circle, with both boundary circles at a remaining circle `w`
(*redesignation*). For every remaining circle `w₀`, with `w` running over the remaining circles,

  `M(ρ) = Tr M(withoutLeft ρ w₀) • 1 − Σ_w M(withoutLeft ρ w)`
  (`matrix_eq_trace_smul_sub_of_isolated`):

both sides are diagonal; the boundary column is zero, so the weight of a labeling does not see the
label of the boundary circle, and the entry `(i, i)` of `M(ρ)` is the sum over the labelings of
the other circles that avoid `i`: the sum over all of them, which is `Tr M(withoutLeft ρ w₀)`,
minus those hitting `i` at some circle `w`.

If the left boundary column of a shape `ρ` is zero, then `withoutLeft ρ w` has the squares and the
Hermite factorial weight of `ρ`, and the doubled exponent `GeometricWord.twiceExponent` of `ρ`
minus one (`twiceExponent_withoutLeft`); hence, for `d ≥ 1` and every `γ`, its shape weight
`GeometricWord.shapeWeight d γ` is `d^{-1/2}` times that of `ρ` (`shapeWeight_withoutLeft`). It is
admissible as soon as every square of `ρ` and every circle of `ρ` other than the left boundary
circle is active (`admissible_withoutLeft`), and some circle remains as soon as `ρ` has an edge
(`card_erase_left_pos`). A traversal `T` of `ρ` restricts to a traversal `withoutLeftTraversal T w`
of `withoutLeft ρ w` with at most as many roots, since the deleted circle is the parent of no
vertex (`withoutLeftTraversal_roots_card_le`). For every shape `ρ`, `withoutLeft ρ w` has one
vertex less than `ρ`, and the index and active degree bounds of `ρ` hold for it
(`withoutLeft_size`, `withoutLeft_index_le`, `withoutLeft_activeDegree_le`); branch weights of `T`
restrict to branch weights of `withoutLeftTraversal T w` with no larger factor, since no vertex
changes (`withoutLeftWeights_factor_le`).

Generic facts used with it: the left boundary circle of `ρ.prune` is isolated iff that of `ρ` is,
and `ρ.prune` has an edge iff `ρ` has one (`prune_left_column_eq_zero_iff`,
`prune_exists_index_ne_zero_iff`); every square of a pruned shape, and every circle of it other
than its boundary circles, is active (`prune_square_active`, `prune_circle_active`); diagonal
shapes have diagonal matrices, real combinations of them have symmetric matrices, and a diagonal
shape whose boundary circle is active prunes to an admissible shape
(`matrix_apply_eq_zero_of_left_eq_right`, `combination_isSymm_of_left_eq_right`,
`admissible_prune_of_left_eq_right`); and for `d × d` matrices with `‖Z_k‖_F ≤ r_k` and
`r_k ≥ 0` (`k = 0, 1, 2`), `‖Z₀ + Tr(Z₁)·1 − Z₂‖_F ≤ r₀ + d r₁ + r₂`
(`frobInner_add_trace_smul_sub_le`).
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion

variable {d m : ℕ}

/-! ## Diagonal shapes -/

/-- A shape with `left = right` has a diagonal matrix. -/
theorem matrix_apply_eq_zero_of_left_eq_right (τ : BipartiteShape) (h : τ.left = τ.right)
    (v : Fin m → Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) : τ.matrix v i j = 0 := by
  unfold BipartiteShape.matrix
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun c _ => ?_
  exact ite_eq_right_iff.mpr fun hc => absurd (hc.1.symm.trans ((congrArg c h).trans hc.2)) hij

/-- Every real combination of diagonal shapes has a symmetric matrix (the `IsSymm` hypothesis of
the combination events). -/
theorem combination_isSymm_of_left_eq_right {J : Type*} [Fintype J] (σ : J → BipartiteShape)
    (hσ : ∀ j, (σ j).left = (σ j).right) (w : J → ℝ) (v : Fin m → Fin d → ℝ) :
    (∑ j, w j • (σ j).matrix v).IsSymm := by
  unfold Matrix.IsSymm
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul,
    ((σ j).matrix_isSymm_of_index_left_eq (fun _ => by rw [hσ j]) v).eq]

/-- Pruning a diagonal shape whose boundary circle carries an edge gives an admissible shape
(`GeometricWord.Reach` is free when `left = right`). -/
theorem admissible_prune_of_left_eq_right (τ : BipartiteShape) (h : τ.left = τ.right)
    (ha : ∃ u, τ.index u τ.left ≠ 0) : GeometricWord.Admissible τ.prune :=
  BipartiteShape.admissible_prune τ ha (h ▸ ha) (h ▸ GeometricWord.Reach.base)

/-! ## Pruned shapes -/

/-- Every square of a pruned shape is active. -/
theorem prune_square_active (ρ : BipartiteShape) : ∀ u, ∃ c, ρ.prune.index u c ≠ 0 := by
  intro s
  have hs : ρ.keptSquares.orderEmbOfFin rfl s ∈ ρ.keptSquares := Finset.orderEmbOfFin_mem _ _ _
  obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hs).2
  have hwk : w ∈ ρ.keptCircles :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨_, hw⟩⟩
  obtain ⟨c, hc⟩ := (Finset.range_orderEmbOfFin _ rfl).ge hwk
  refine ⟨c, ?_⟩
  change ρ.index (ρ.keptSquares.orderEmbOfFin rfl s) (ρ.keptCircles.orderEmbOfFin rfl c) ≠ 0
  rw [hc]
  exact hw

/-- Every circle of a pruned shape off the boundary is active. -/
theorem prune_circle_active (ρ : BipartiteShape) :
    ∀ c, c ≠ ρ.prune.left → c ≠ ρ.prune.right → ∃ u, ρ.prune.index u c ≠ 0 := by
  intro c hL hR
  have hc : ρ.keptCircles.orderEmbOfFin rfl c ∈ ρ.keptCircles := Finset.orderEmbOfFin_mem _ _ _
  have hact : ∃ u, ρ.index u (ρ.keptCircles.orderEmbOfFin rfl c) ≠ 0 := by
    rcases (Finset.mem_filter.mp hc).2 with h | h | h
    · exact h
    · refine absurd ((ρ.keptCircles.orderEmbOfFin rfl).injective ?_) hL
      rw [h, orderEmbOfFin_keptCircles_prune_left]
    · refine absurd ((ρ.keptCircles.orderEmbOfFin rfl).injective ?_) hR
      rw [h, orderEmbOfFin_keptCircles_prune_right]
  obtain ⟨u, hu⟩ := hact
  have huk : u ∈ ρ.keptSquares := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hu⟩⟩
  obtain ⟨s, hs⟩ := (Finset.range_orderEmbOfFin _ rfl).ge huk
  refine ⟨s, ?_⟩
  change ρ.index (ρ.keptSquares.orderEmbOfFin rfl s) (ρ.keptCircles.orderEmbOfFin rfl c) ≠ 0
  rw [hs]
  exact hu

/-- The left boundary circle of `ρ.prune` is isolated iff the left boundary circle of `ρ` is. -/
theorem prune_left_column_eq_zero_iff (ρ : BipartiteShape) :
    (∀ u, ρ.prune.index u ρ.prune.left = 0) ↔ ∀ u, ρ.index u ρ.left = 0 := by
  constructor
  · intro h u
    by_cases hu : u ∈ ρ.keptSquares
    · obtain ⟨s, hs⟩ := (Finset.range_orderEmbOfFin _ rfl).ge hu
      have hs0 := h s
      change ρ.index (ρ.keptSquares.orderEmbOfFin rfl s)
        (ρ.keptCircles.orderEmbOfFin rfl ρ.prune.left) = 0 at hs0
      rwa [hs, orderEmbOfFin_keptCircles_prune_left] at hs0
    · exact (notMem_keptSquares_iff ρ u).mp hu _
  · intro h u
    change ρ.index (ρ.keptSquares.orderEmbOfFin rfl u)
      (ρ.keptCircles.orderEmbOfFin rfl ρ.prune.left) = 0
    rw [orderEmbOfFin_keptCircles_prune_left]
    exact h _

/-- A shape has an edge iff its pruned shape has one. -/
theorem prune_exists_index_ne_zero_iff (ρ : BipartiteShape) :
    (∃ u c, ρ.prune.index u c ≠ 0) ↔ ∃ u c, ρ.index u c ≠ 0 := by
  constructor
  · rintro ⟨u, c, h⟩
    exact ⟨ρ.keptSquares.orderEmbOfFin rfl u, ρ.keptCircles.orderEmbOfFin rfl c, h⟩
  · rintro ⟨u, c, h⟩
    have huk : u ∈ ρ.keptSquares := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, h⟩⟩
    have hck : c ∈ ρ.keptCircles :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨u, h⟩⟩
    obtain ⟨s, hs⟩ := (Finset.range_orderEmbOfFin _ rfl).ge huk
    obtain ⟨t, ht⟩ := (Finset.range_orderEmbOfFin _ rfl).ge hck
    refine ⟨s, t, ?_⟩
    change ρ.index (ρ.keptSquares.orderEmbOfFin rfl s) (ρ.keptCircles.orderEmbOfFin rfl t) ≠ 0
    rw [hs, ht]
    exact h

/-! ## The Frobenius bound for `Z₀ + Tr(Z₁)·1 − Z₂` -/

/-- The triangle inequality for the Frobenius norm, with radii. -/
private theorem frobInner_add_le {A B : Mat d} {a b : ℝ} (hA : frobInner A A ≤ a ^ 2)
    (hB : frobInner B B ≤ b ^ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    frobInner (A + B) (A + B) ≤ (a + b) ^ 2 := by
  have hexp : frobInner (A + B) (A + B) =
      frobInner A A + 2 * frobInner A B + frobInner B B := by
    rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, frobInner_comm B A]
    ring
  have hB0 := frobInner_self_nonneg B
  have hsq : frobInner A B ^ 2 ≤ (a * b) ^ 2 :=
    (CompressedLiftGram.frobInner_sq_le_self_mul_self A B).trans (by
      rw [mul_pow]
      exact mul_le_mul hA hB hB0 (sq_nonneg a))
  have hab : frobInner A B ≤ a * b := (abs_le_of_sq_le_sq' hsq (mul_nonneg ha hb)).2
  rw [hexp]
  nlinarith

/-- `‖−A‖_F = ‖A‖_F`. -/
private theorem frobInner_neg_neg (A : Mat d) : frobInner (-A) (-A) = frobInner A A := by
  simp only [frobInner_eq_sum, Matrix.neg_apply, neg_mul_neg]

/-- `‖Tr(Z)·1‖_F ≤ d ‖Z‖_F`: `Tr(Z)² ≤ d Σ_i Z_ii² ≤ d ‖Z‖_F²` and `‖1‖_F² = d`. -/
private theorem frobInner_trace_smul_one_le (Z : Mat d) {r : ℝ} (h : frobInner Z Z ≤ r ^ 2) :
    frobInner (Z.trace • (1 : Mat d)) (Z.trace • (1 : Mat d)) ≤ ((d : ℝ) * r) ^ 2 := by
  have hdiag : ∑ i, Z i i ^ 2 ≤ frobInner Z Z := by
    rw [frobInner_eq_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : Z i i ^ 2 = Z i i * Z i i := pow_two _
    rw [h1]
    exact Finset.single_le_sum (f := fun j => Z i j * Z i j)
      (fun j _ => mul_self_nonneg (Z i j)) (Finset.mem_univ i)
  have htr : Z.trace ^ 2 ≤ (d : ℝ) * frobInner Z Z := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun i => Z i i) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hcs
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc Z.trace ^ 2 = (∑ i, Z i i) ^ 2 := rfl
      _ ≤ (∑ i, Z i i ^ 2) * d := hcs
      _ ≤ frobInner Z Z * d := mul_le_mul_of_nonneg_right hdiag hd0
      _ = (d : ℝ) * frobInner Z Z := mul_comm _ _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [frobInner_smul_left, frobInner_comm, frobInner_smul_left, frobInner_one_one]
  calc Z.trace * (Z.trace * d) = Z.trace ^ 2 * d := by ring
    _ ≤ ((d : ℝ) * frobInner Z Z) * d := mul_le_mul_of_nonneg_right htr hd0
    _ ≤ ((d : ℝ) * r ^ 2) * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hd0) hd0
    _ = ((d : ℝ) * r) ^ 2 := by ring

/-- If `‖Z_k‖_F ≤ r_k` and `r_k ≥ 0` for `k = 0, 1, 2`, then
`‖Z₀ + Tr(Z₁)·1 − Z₂‖_F ≤ r₀ + d r₁ + r₂` (in squared form, `‖Z‖_F² = frobInner Z Z`). -/
theorem frobInner_add_trace_smul_sub_le (Z₀ Z₁ Z₂ : Mat d) {r₀ r₁ r₂ : ℝ}
    (h₀ : frobInner Z₀ Z₀ ≤ r₀ ^ 2) (h₁ : frobInner Z₁ Z₁ ≤ r₁ ^ 2)
    (h₂ : frobInner Z₂ Z₂ ≤ r₂ ^ 2) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    frobInner (Z₀ + Z₁.trace • (1 : Mat d) - Z₂) (Z₀ + Z₁.trace • (1 : Mat d) - Z₂) ≤
      (r₀ + d * r₁ + r₂) ^ 2 := by
  have hdr : 0 ≤ (d : ℝ) * r₁ := mul_nonneg (Nat.cast_nonneg d) hr₁
  have h01 := frobInner_add_le h₀ (frobInner_trace_smul_one_le Z₁ h₁) hr₀ hdr
  have h2' : frobInner (-Z₂) (-Z₂) ≤ r₂ ^ 2 := by rwa [frobInner_neg_neg]
  rw [sub_eq_add_neg]
  exact frobInner_add_le h01 h2' (add_nonneg hr₀ hdr) hr₂

/-! ## The shape without its left boundary circle -/

/-- `ρ` without its left boundary circle, with boundary `(w, w)`. -/
noncomputable def withoutLeft (ρ : BipartiteShape) (w : Fin (Finset.univ.erase ρ.left).card) :
    BipartiteShape :=
  ρ.restrict (Function.Embedding.refl _)
    ((Finset.univ.erase ρ.left).orderEmbOfFin rfl).toEmbedding w w

/-- The circles of `ρ` other than the left boundary circle, in increasing order. -/
private noncomputable def eraseEmb (ρ : BipartiteShape) :
    Fin (Finset.univ.erase ρ.left).card ↪o Fin ρ.circles :=
  (Finset.univ.erase ρ.left).orderEmbOfFin rfl

private theorem card_erase_left_add_one (ρ : BipartiteShape) :
    (Finset.univ.erase ρ.left).card + 1 = ρ.circles :=
  (Finset.card_erase_add_one (Finset.mem_univ _)).trans (Finset.card_fin _)

private theorem eraseEmb_ne_left (ρ : BipartiteShape) (c : Fin (Finset.univ.erase ρ.left).card) :
    eraseEmb ρ c ≠ ρ.left :=
  Finset.ne_of_mem_erase (Finset.orderEmbOfFin_mem (Finset.univ.erase ρ.left) rfl c)

private theorem exists_eraseEmb_eq (ρ : BipartiteShape) {b : Fin ρ.circles} (hb : b ≠ ρ.left) :
    ∃ c, eraseEmb ρ c = b :=
  (Finset.range_orderEmbOfFin (Finset.univ.erase ρ.left) rfl).ge
    (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩)

/-- If `f` is `1` at the left boundary circle, its product over the other circles is its product
over all circles. -/
@[to_additive /-- If `f` vanishes at the left boundary circle, its sum over the other circles is
its sum over all circles. -/]
private theorem prod_eraseEmb {M : Type*} [CommMonoid M] (ρ : BipartiteShape)
    (f : Fin ρ.circles → M) (hf : f ρ.left = 1) : ∏ c, f (eraseEmb ρ c) = ∏ b, f b := by
  calc ∏ c, f (eraseEmb ρ c)
      = ∏ b ∈ Finset.univ.map ((Finset.univ.erase ρ.left).orderEmbOfFin rfl).toEmbedding, f b :=
        (Finset.prod_map _ _ _).symm
    _ = ∏ b ∈ Finset.univ.erase ρ.left, f b := by rw [Finset.map_orderEmbOfFin_univ]
    _ = ∏ b, f b := Finset.prod_erase _ hf

/-! ### The redesignation identity -/

private theorem left_notMem_range_eraseEmb (ρ : BipartiteShape) :
    ρ.left ∉ Set.range (eraseEmb ρ).toEmbedding := by
  rintro ⟨c, hc⟩
  exact eraseEmb_ne_left ρ c hc

/-- The left boundary circle first, then the other circles in increasing order. -/
private noncomputable def consEquiv (ρ : BipartiteShape) :
    Fin ((Finset.univ.erase ρ.left).card + 1) ≃ Fin ρ.circles :=
  Equiv.ofBijective (Fin.Embedding.cons (eraseEmb ρ).toEmbedding (left_notMem_range_eraseEmb ρ))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(Fin.Embedding.cons _ _).injective, by
        simp only [Fintype.card_fin]
        exact card_erase_left_add_one ρ⟩)

private theorem consEquiv_zero (ρ : BipartiteShape) : consEquiv ρ 0 = ρ.left := by
  simp only [consEquiv, Equiv.ofBijective_apply, Fin.Embedding.coe_cons, Fin.cons_zero]

private theorem consEquiv_succ (ρ : BipartiteShape) (k : Fin (Finset.univ.erase ρ.left).card) :
    consEquiv ρ k.succ = eraseEmb ρ k := by
  simp only [consEquiv, Equiv.ofBijective_apply, Fin.Embedding.coe_cons, Fin.cons_succ]
  rfl

/-- Sums over the labelings of the circles of `ρ`, as sums over labelings with the left boundary
circle first. -/
private theorem sum_left_first (ρ : BipartiteShape) {α : Type*} [Fintype α] [DecidableEq α]
    (F : α → (Fin (Finset.univ.erase ρ.left).card ↪ α) → ℝ) :
    ∑ c : Fin ρ.circles ↪ α, F (c ρ.left) ((eraseEmb ρ).toEmbedding.trans c) =
      ∑ C : Fin ((Finset.univ.erase ρ.left).card + 1) ↪ α, F (C 0) (Fin.Embedding.tail C) := by
  refine Fintype.sum_equiv (Equiv.embeddingCongr (consEquiv ρ).symm (Equiv.refl α)) _ _
    fun c => ?_
  have h0 : Equiv.embeddingCongr (consEquiv ρ).symm (Equiv.refl α) c 0 = c ρ.left := by
    change c (consEquiv ρ 0) = c ρ.left
    rw [consEquiv_zero]
  have ht : Fin.Embedding.tail (Equiv.embeddingCongr (consEquiv ρ).symm (Equiv.refl α) c) =
      (eraseEmb ρ).toEmbedding.trans c := by
    ext k
    change c (consEquiv ρ k.succ) = c (eraseEmb ρ k)
    rw [consEquiv_succ]
  rw [h0, ht]

/-- If the left boundary column of `ρ` is zero, the labeling weight of `ρ` at `s`, `c` is that of
`withoutLeft ρ w` at `s` and the restriction of `c` to the other circles. -/
private theorem labelingWeight_eq_withoutLeft {ρ : BipartiteShape}
    (hiso : ∀ u, ρ.index u ρ.left = 0) (w : Fin (Finset.univ.erase ρ.left).card)
    (v : Fin m → Fin d → ℝ) (s : Fin ρ.squares ↪ Fin m) (c : Fin ρ.circles ↪ Fin d) :
    ρ.labelingWeight v s c =
      (withoutLeft ρ w).labelingWeight v s ((eraseEmb ρ).toEmbedding.trans c) :=
  ρ.labelingWeight_restrict (Function.Embedding.refl _) (eraseEmb ρ).toEmbedding w w
    (fun u hu => absurd ⟨u, rfl⟩ hu)
    (fun _ hb u => by rw [not_not.mp (mt (exists_eraseEmb_eq ρ) hb)]; exact hiso u) v s c

/-- **Redesignation.** If the boundary circle of a diagonal shape `ρ` is isolated, then for every
remaining circle `w₀`, `M(ρ) = Tr M(withoutLeft ρ w₀) • 1 − Σ_w M(withoutLeft ρ w)`: the entry
`(i, i)` sums over the labelings of the other circles avoiding `i`, that is, the closed sum (a
trace) minus the labelings with `c w = i` for some circle `w`. -/
theorem matrix_eq_trace_smul_sub_of_isolated (ρ : BipartiteShape) (hLR : ρ.left = ρ.right)
    (hiso : ∀ u, ρ.index u ρ.left = 0) (w₀ : Fin (Finset.univ.erase ρ.left).card)
    (v : Fin m → Fin d → ℝ) :
    ρ.matrix v =
      ((withoutLeft ρ w₀).matrix v).trace • (1 : Mat d) - ∑ w, (withoutLeft ρ w).matrix v := by
  have hM : ∀ w i, (withoutLeft ρ w).matrix v i i =
      ∑ s : Fin ρ.squares ↪ Fin m, ∑ c : Fin (Finset.univ.erase ρ.left).card ↪ Fin d,
        if c w = i then (withoutLeft ρ w₀).labelingWeight v s c else 0 := by
    intro w i
    change (∑ s : Fin ρ.squares ↪ Fin m, ∑ c : Fin (Finset.univ.erase ρ.left).card ↪ Fin d,
      if c w = i ∧ c w = i then (withoutLeft ρ w).labelingWeight v s c else 0) = _
    simp only [and_self]
    rfl
  have htr : ((withoutLeft ρ w₀).matrix v).trace =
      ∑ s : Fin ρ.squares ↪ Fin m, ∑ c : Fin (Finset.univ.erase ρ.left).card ↪ Fin d,
        (withoutLeft ρ w₀).labelingWeight v s c := by
    have h1 : ((withoutLeft ρ w₀).matrix v).trace = ∑ k : Fin d, ∑ s : Fin ρ.squares ↪ Fin m,
        ∑ c : Fin (Finset.univ.erase ρ.left).card ↪ Fin d,
          if c w₀ = k then (withoutLeft ρ w₀).labelingWeight v s c else 0 :=
      Finset.sum_congr rfl fun k _ => hM w₀ k
    rw [h1]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ => ?_)
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => by simp)
  have hdiag : ∀ i, ρ.matrix v i i = ∑ s : Fin ρ.squares ↪ Fin m,
      ∑ C : Fin ((Finset.univ.erase ρ.left).card + 1) ↪ Fin d,
        if C 0 = i then (withoutLeft ρ w₀).labelingWeight v s (Fin.Embedding.tail C) else 0 := by
    intro i
    change (∑ s : Fin ρ.squares ↪ Fin m, ∑ c : Fin ρ.circles ↪ Fin d,
      if c ρ.left = i ∧ c ρ.right = i then ρ.labelingWeight v s c else 0) = _
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hLR]
    simp only [and_self, labelingWeight_eq_withoutLeft hiso w₀ v s]
    exact sum_left_first ρ
      (fun a c' => if a = i then (withoutLeft ρ w₀).labelingWeight v s c' else 0)
  ext i j
  by_cases hij : i = j
  · subst hij
    have hsum : ∑ w, (withoutLeft ρ w).matrix v i i =
        ∑ s : Fin ρ.squares ↪ Fin m, ∑ w : Fin (Finset.univ.erase ρ.left).card,
          ∑ c : Fin (Finset.univ.erase ρ.left).card ↪ Fin d,
            if c w = i then (withoutLeft ρ w₀).labelingWeight v s c else 0 :=
      (Finset.sum_congr rfl fun w _ => hM w i).trans Finset.sum_comm
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.sum_apply, htr, hsum, hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h : ∑ c : Fin (Finset.univ.erase ρ.left).card ↪ Fin d,
        (withoutLeft ρ w₀).labelingWeight v s c =
          (∑ C : Fin ((Finset.univ.erase ρ.left).card + 1) ↪ Fin d,
            if C 0 = i then (withoutLeft ρ w₀).labelingWeight v s (Fin.Embedding.tail C)
              else 0) +
          ∑ w : Fin (Finset.univ.erase ρ.left).card,
            ∑ c : Fin (Finset.univ.erase ρ.left).card ↪ Fin d,
              if c w = i then (withoutLeft ρ w₀).labelingWeight v s c else 0 :=
      sum_coord_split i
        (fun _ (c : Fin (Finset.univ.erase ρ.left).card ↪ Fin d) =>
          (withoutLeft ρ w₀).labelingWeight v s c)
    linarith
  · rw [matrix_apply_eq_zero_of_left_eq_right ρ hLR v hij, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_zero, Matrix.sum_apply,
      Finset.sum_eq_zero fun w _ => matrix_apply_eq_zero_of_left_eq_right (withoutLeft ρ w) rfl
        v hij, sub_zero]

/-! ### Exponent, weight and admissibility -/

/-- If the left boundary column of `ρ` is zero, the doubled exponent of `withoutLeft ρ w` is that
of `ρ` minus one: `withoutLeft ρ w` has one circle less, and the same squares and total index. -/
theorem twiceExponent_withoutLeft {ρ : BipartiteShape} (hiso : ∀ u, ρ.index u ρ.left = 0)
    (w : Fin (Finset.univ.erase ρ.left).card) :
    GeometricWord.twiceExponent (withoutLeft ρ w) = GeometricWord.twiceExponent ρ - 1 := by
  have ht : GeometricWord.totalIndex (withoutLeft ρ w) = GeometricWord.totalIndex ρ := by
    unfold GeometricWord.totalIndex
    exact Finset.sum_congr rfl fun u _ => sum_eraseEmb ρ (fun b => ρ.index u b) (hiso u)
  have hc := card_erase_left_add_one ρ
  unfold GeometricWord.twiceExponent
  rw [ht]
  change 2 * (ρ.squares : ℤ) + ((Finset.univ.erase ρ.left).card : ℤ) - 1 -
      (GeometricWord.totalIndex ρ : ℤ) = _
  omega

/-- If the left boundary column of `ρ` is zero, `withoutLeft ρ w` has the Hermite factorial weight
of `ρ`. -/
private theorem hermiteFactorialWeight_withoutLeft {ρ : BipartiteShape}
    (hiso : ∀ u, ρ.index u ρ.left = 0) (w : Fin (Finset.univ.erase ρ.left).card) :
    GeometricWord.hermiteFactorialWeight (withoutLeft ρ w) =
      GeometricWord.hermiteFactorialWeight ρ := by
  unfold GeometricWord.hermiteFactorialWeight
  exact Finset.prod_congr rfl fun u _ =>
    prod_eraseEmb ρ (fun b => (ρ.index u b).factorial) (by simp only [hiso u, Nat.factorial_zero])

/-- If the left boundary column of `ρ` is zero and `d ≥ 1`, then for every `γ` the shape weight
`GeometricWord.shapeWeight d γ` of `withoutLeft ρ w` is `d^{-1/2}` times that of `ρ`: the two
shapes have the same squares and Hermite factorial weight, and the doubled exponent of
`withoutLeft ρ w` is that of `ρ` minus one. -/
theorem shapeWeight_withoutLeft {ρ : BipartiteShape} (hiso : ∀ u, ρ.index u ρ.left = 0)
    (w : Fin (Finset.univ.erase ρ.left).card) {γ : ℝ} (hd : 1 ≤ (d : ℝ)) :
    GeometricWord.shapeWeight d γ (withoutLeft ρ w) =
      (d : ℝ) ^ (-(1 / 2 : ℝ)) * GeometricWord.shapeWeight d γ ρ := by
  unfold GeometricWord.shapeWeight
  rw [twiceExponent_withoutLeft hiso w, hermiteFactorialWeight_withoutLeft hiso w]
  have he : ((GeometricWord.twiceExponent ρ - 1 : ℤ) : ℝ) / 2 =
      -(1 / 2 : ℝ) + ((GeometricWord.twiceExponent ρ : ℤ) : ℝ) / 2 := by
    push_cast
    ring
  rw [he, Real.rpow_add (by linarith), mul_assoc]
  rfl

/-- If the left boundary column of `ρ` is zero, every square of `ρ` is active and every circle of
`ρ` other than the left boundary circle is active, then `withoutLeft ρ w` is admissible
(`GeometricWord.Reach` is free: both boundary circles of `withoutLeft ρ w` are `w`). -/
theorem admissible_withoutLeft {ρ : BipartiteShape} (hiso : ∀ u, ρ.index u ρ.left = 0)
    (hs : ∀ u, ∃ c, ρ.index u c ≠ 0) (hc : ∀ c, c ≠ ρ.left → ∃ u, ρ.index u c ≠ 0)
    (w : Fin (Finset.univ.erase ρ.left).card) : GeometricWord.Admissible (withoutLeft ρ w) := by
  refine ⟨fun u => ?_, fun c => hc _ (eraseEmb_ne_left ρ c), GeometricWord.Reach.base⟩
  obtain ⟨b, hb⟩ := hs u
  have hbL : b ≠ ρ.left := fun h => hb (by rw [h]; exact hiso u)
  obtain ⟨c, rfl⟩ := exists_eraseEmb_eq ρ hbL
  exact ⟨c, hb⟩

/-- If the left boundary column of `ρ` is zero and `ρ` has an edge, then `ρ` has a circle other
than its left boundary circle. -/
theorem card_erase_left_pos {ρ : BipartiteShape} (hiso : ∀ u, ρ.index u ρ.left = 0)
    (h : ∃ u c, ρ.index u c ≠ 0) : 0 < (Finset.univ.erase ρ.left).card := by
  obtain ⟨u, c, hc⟩ := h
  have hcL : c ≠ ρ.left := fun e => hc (by rw [e]; exact hiso u)
  exact Finset.card_pos.mpr ⟨c, Finset.mem_erase.mpr ⟨hcL, Finset.mem_univ _⟩⟩

/-! ### Geometric word data: size, indices, active degrees -/

/-- The vertex of `ρ` carried by a vertex of `withoutLeft ρ w`. -/
private noncomputable def vmap (ρ : BipartiteShape) (w : Fin (Finset.univ.erase ρ.left).card) :
    (withoutLeft ρ w).Vertex → ρ.Vertex :=
  Sum.map id (eraseEmb ρ)

private theorem vmap_injective (ρ : BipartiteShape) (w : Fin (Finset.univ.erase ρ.left).card) :
    Function.Injective (vmap ρ w) :=
  Sum.map_injective.mpr ⟨Function.injective_id, (eraseEmb ρ).injective⟩

/-- `withoutLeft ρ w` is the induced subgraph of `ρ` on the vertices off the left boundary. -/
private theorem adjacent_vmap_iff (ρ : BipartiteShape) (w : Fin (Finset.univ.erase ρ.left).card)
    (x y : (withoutLeft ρ w).Vertex) :
    ρ.Adjacent (vmap ρ w x) (vmap ρ w y) ↔ (withoutLeft ρ w).Adjacent x y := by
  rcases x with a | a <;> rcases y with b | b <;> exact Iff.rfl

/-- `withoutLeft ρ w` has one vertex less than `ρ`. -/
theorem withoutLeft_size (ρ : BipartiteShape) (w : Fin (Finset.univ.erase ρ.left).card) :
    (withoutLeft ρ w).squares + (withoutLeft ρ w).circles + 1 = ρ.squares + ρ.circles := by
  have := card_erase_left_add_one ρ
  change ρ.squares + (Finset.univ.erase ρ.left).card + 1 = _
  omega

/-- The indices of `withoutLeft ρ w` are indices of `ρ`. -/
theorem withoutLeft_index_le {ρ : BipartiteShape} {I : ℕ} (hI : ∀ u c, ρ.index u c ≤ I)
    (w : Fin (Finset.univ.erase ρ.left).card) : ∀ u c, (withoutLeft ρ w).index u c ≤ I :=
  fun u c => hI u (eraseEmb ρ c)

/-- Deleting a circle does not raise active degrees. -/
theorem withoutLeft_activeDegree_le {ρ : BipartiteShape} {Δ : ℕ}
    (hΔ : ∀ x, GeometricWord.activeDegree ρ x ≤ Δ) (w : Fin (Finset.univ.erase ρ.left).card) :
    ∀ x, GeometricWord.activeDegree (withoutLeft ρ w) x ≤ Δ := by
  intro x
  refine le_trans ?_ (hΔ (vmap ρ w x))
  unfold GeometricWord.activeDegree
  calc (Finset.univ.filter fun y => (withoutLeft ρ w).Adjacent x y).card
      = ((Finset.univ.filter fun y => (withoutLeft ρ w).Adjacent x y).map
          ⟨vmap ρ w, vmap_injective ρ w⟩).card := (Finset.card_map _).symm
    _ ≤ (Finset.univ.filter fun y => ρ.Adjacent (vmap ρ w x) y).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (adjacent_vmap_iff ρ w x z).mpr (Finset.mem_filter.mp hz).2⟩

/-! ### Traversals and branch weights -/

/-- The inclusion `withoutLeft ρ w → ρ` as a transfer: every vertex is old. -/
private noncomputable def withoutLeftTransfer (ρ : BipartiteShape)
    (w : Fin (Finset.univ.erase ρ.left).card) : GeometricWord.Transfer ρ (withoutLeft ρ w) where
  old x := some (vmap ρ w x)
  old_inj x x' _ h h' := vmap_injective ρ w ((Option.some.inj h).trans (Option.some.inj h').symm)
  old_kind x v h := by
    obtain rfl := Option.some.inj h
    rcases x with a | a <;> exact Iff.rfl

/-- The new-vertex data of `withoutLeftTransfer ρ w`, which has no new vertices. -/
private noncomputable def withoutLeftNewData (ρ : BipartiteShape)
    (w : Fin (Finset.univ.erase ρ.left).card) : (withoutLeftTransfer ρ w).NewData where
  rank _ := 0
  parent _ := none
  rank_inj := fun _ _ hx => absurd hx (Option.some_ne_none _)
  parent_adj := fun _ _ hx _ => absurd hx (Option.some_ne_none _)
  parent_lt := fun _ _ hx _ _ => absurd hx (Option.some_ne_none _)

/-- No vertex changes: every vertex is old and every edge of `withoutLeft ρ w` is an edge of
`ρ`. -/
private theorem withoutLeftTransfer_changed (ρ : BipartiteShape)
    (w : Fin (Finset.univ.erase ρ.left).card) : (withoutLeftTransfer ρ w).changed = ∅ := by
  rw [GeometricWord.Transfer.changed, Finset.filter_eq_empty_iff]
  rintro x - (h | ⟨u, hadj, hno⟩)
  · exact Option.some_ne_none _ h
  · exact hno ⟨vmap ρ w x, vmap ρ w u, rfl, rfl, (adjacent_vmap_iff ρ w x u).mpr hadj⟩

/-- If the left boundary column of `ρ` is zero, every vertex of `ρ` with an edge is carried by a
vertex of `withoutLeft ρ w`. -/
private theorem exists_vmap_eq_of_adjacent {ρ : BipartiteShape}
    (hiso : ∀ u, ρ.index u ρ.left = 0) (w : Fin (Finset.univ.erase ρ.left).card)
    {p q : ρ.Vertex} (h : ρ.Adjacent p q) : ∃ x, vmap ρ w x = p := by
  rcases p with a | b
  · exact ⟨.inl a, rfl⟩
  · rcases q with a | b'
    · have hab : ρ.index a b ≠ 0 := h
      have hb : b ≠ ρ.left := fun e => hab (by rw [e]; exact hiso a)
      obtain ⟨c, rfl⟩ := exists_eraseEmb_eq ρ hb
      exact ⟨.inr c, rfl⟩
    · exact False.elim h

/-- If the left boundary column of `ρ` is zero, no vertex is orphaned: the deleted circle is then
the parent of no vertex, and every other parent edge survives. -/
private theorem withoutLeftTransfer_orphans {ρ : BipartiteShape}
    (hiso : ∀ u, ρ.index u ρ.left = 0) (w : Fin (Finset.univ.erase ρ.left).card)
    (T : GeometricWord.Traversal ρ) : (withoutLeftTransfer ρ w).orphans T = ∅ := by
  rw [GeometricWord.Transfer.orphans, Finset.filter_eq_empty_iff]
  rintro x - ⟨v, hv, hvr, hk⟩
  apply hk
  obtain rfl := Option.some.inj hv
  obtain ⟨u, hu⟩ := exists_vmap_eq_of_adjacent hiso w (T.parent_adj _ hvr)
  refine ⟨vmap ρ w x, u, rfl, hvr, congrArg some hu, ?_⟩
  rw [← adjacent_vmap_iff, hu]
  exact T.parent_adj _ hvr

/-- The traversal of `ρ` restricted to `withoutLeft ρ w`: every vertex keeps its rank, and its
parent when the parent survives as a neighbor (otherwise it becomes a root). -/
noncomputable def withoutLeftTraversal {ρ : BipartiteShape} (T : GeometricWord.Traversal ρ)
    (w : Fin (Finset.univ.erase ρ.left).card) : GeometricWord.Traversal (withoutLeft ρ w) :=
  T.transfer (withoutLeftTransfer ρ w) (withoutLeftNewData ρ w)

/-- If the left boundary column of `ρ` is zero, the restricted traversal `withoutLeftTraversal T w`
has at most as many roots as `T`: no vertex is orphaned. -/
theorem withoutLeftTraversal_roots_card_le {ρ : BipartiteShape} {T : GeometricWord.Traversal ρ}
    {w : Fin (Finset.univ.erase ρ.left).card} (hiso : ∀ u, ρ.index u ρ.left = 0) :
    (withoutLeftTraversal T w).roots.card ≤ T.roots.card := by
  have h := (withoutLeftTransfer ρ w).transfer_roots_card_le T (withoutLeftNewData ρ w)
  have h2 : Finset.univ.filter (fun x => (withoutLeftTransfer ρ w).old x = none ∧
      (withoutLeftNewData ρ w).parent x = none) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro x - ⟨hx, -⟩
    exact Option.some_ne_none _ hx
  simp only [withoutLeftTransfer_orphans hiso w T, h2, Finset.card_empty, Nat.add_zero] at h
  exact h

/-- Every active degree of `withoutLeft ρ w` is at most its number of vertices. -/
private theorem activeDegree_withoutLeft_le_vertexCount (ρ : BipartiteShape)
    (w : Fin (Finset.univ.erase ρ.left).card) :
    ∀ x, GeometricWord.activeDegree (withoutLeft ρ w) x ≤ (withoutLeft ρ w).vertexCount :=
  fun _ => (Finset.card_filter_le _ _).trans_eq
    (by simp [BipartiteShape.Vertex, BipartiteShape.vertexCount])

/-- The branch weights of `ρ` restricted to `withoutLeft ρ w` (no vertex changes). -/
noncomputable def withoutLeftWeights {ρ : BipartiteShape} {T : GeometricWord.Traversal ρ}
    (W : GeometricWord.BranchWeighted.BranchWeights T) (w : Fin (Finset.univ.erase ρ.left).card) :
    GeometricWord.BranchWeighted.BranchWeights (withoutLeftTraversal T w) :=
  W.transfer (withoutLeftTransfer ρ w) (withoutLeftNewData ρ w)
    (activeDegree_withoutLeft_le_vertexCount ρ w)

/-- The restricted branch weights cost no more than those of `ρ`. -/
theorem withoutLeftWeights_factor_le {ρ : BipartiteShape} {T : GeometricWord.Traversal ρ}
    {W : GeometricWord.BranchWeighted.BranchWeights T}
    {w : Fin (Finset.univ.erase ρ.left).card} : (withoutLeftWeights W w).factor ≤ W.factor := by
  have h := W.factor_transfer_le (withoutLeftTransfer ρ w) (withoutLeftNewData ρ w)
    (activeDegree_withoutLeft_le_vertexCount ρ w)
  rw [withoutLeftTransfer_changed, Finset.filter_empty, Finset.card_empty, pow_zero,
    mul_one] at h
  exact h

end EllipsoidFitting.Graph.BetaInsertion
