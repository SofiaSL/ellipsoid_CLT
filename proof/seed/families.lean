import proof.lift.pattern_admissible
import proof.family_events

/-!
# The seed residuals as first-order families and second-order rests

The first-order terms of `P g_l` (valid, off-diagonal, not MP-leading, `effTwice = −1`) are rooted
or non-rooted; they are admissible and satisfy detachment and (Ci) (so the valid off-diagonal term
shapes of them and of their wraps are admissible), with uniform degree, index, size and traversal
bounds and mass `O(γ^{l/2} d^{-1/2})`. Each seed residual `F_l` is the sum of
these terms through their framed wrap sequences and of an explicit second-order rest, and the
boundary collision is `B = 2 sym M(3,1) + (4/d) M(1,1)`. Hence the seed collision response is
exactly `1 − Π` and `𝓡` applied to four weighted family sequences and to two rests, minus the
inverse-polynomial error; the rests are Frobenius-small except with probability `d^{-5}`.
-/

open Matrix Polynomial MeasureTheory Filter
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace PatternExpansion

open BipartiteShape WrapTelescope JacobiKernel CompressedLiftGram

variable {d m : ℕ}

/-- The shape of the seed term `g_l`: the `l`-fold wrap of the leaf. -/
abbrev seedShape (l : ℕ) : BipartiteShape := (FramedShape.stem l FramedShape.leaf).toShape

/-- The MP-leading terms of `P g_l` (four for the leaf, six for a wrap). -/
noncomputable def seedLeading : (l : ℕ) → Finset (Pattern (seedShape l) × (Fin 4 → Bool))
  | 0 => rootedLeading FramedShape.leaf ⟨0, by decide⟩
  | l + 1 => wrapLeading (FramedShape.stem l FramedShape.leaf)

/-- The first-order terms of `P g_l`: valid, off-diagonal, not MP-leading, `effTwice = −1`. -/
noncomputable def seedFirst (l : ℕ) : Finset (Pattern (seedShape l) × (Fin 4 → Bool)) :=
  (Finset.univ \ seedLeading l).filter fun j => TermValid (seedShape l) j.1 j.2 ∧
    (decorated (seedShape l) j.1).shape.left ≠ (decorated (seedShape l) j.1).shape.right ∧
    effTwice (seedShape l) j.1 j.2 = -1

/-- The framed term shape `τ_j` (boundary renumbered to `0, 1`). -/
noncomputable def termFramed (σ : BipartiteShape) (j : Pattern σ × (Fin 4 → Bool)) :
    FramedShape :=
  (termShape σ j.1 j.2).toFramed

/-- Rooted first-order terms: both boundary circles are `h₁`-leaves of one square and meet no
other square. -/
noncomputable def seedFirstRooted (l : ℕ) : Finset (Pattern (seedShape l) × (Fin 4 → Bool)) :=
  (seedFirst l).filter fun j => ∃ t : Fin (termFramed (seedShape l) j).toShape.squares,
    (termFramed (seedShape l) j).toShape.index t (termFramed (seedShape l) j).toShape.left = 1 ∧
    (termFramed (seedShape l) j).toShape.index t (termFramed (seedShape l) j).toShape.right = 1 ∧
    ∀ u, u ≠ t →
      (termFramed (seedShape l) j).toShape.index u (termFramed (seedShape l) j).toShape.left = 0 ∧
      (termFramed (seedShape l) j).toShape.index u (termFramed (seedShape l) j).toShape.right = 0

/-- Non-rooted first-order terms (type (a)). -/
noncomputable def seedFirstFree (l : ℕ) : Finset (Pattern (seedShape l) × (Fin 4 → Bool)) :=
  seedFirst l \ seedFirstRooted l

/-! ### The seed `g_l`

`g_l` has the squares `0, …, l` and the circles `0, …, 2l + 2`: a square `s < l` meets the
circles `2s, …, 2s + 3` once, and the last square `l` meets `2l, 2l + 1` once and `2l + 2` twice.
The boundary circles `0, 1` meet only the root square `0`. -/

private theorem stem_leaf_interior (l : ℕ) :
    (FramedShape.stem l FramedShape.leaf).interior = 2 * l + 1 := by
  rw [FramedShape.stem_interior]
  show 1 + 2 * l = _
  omega

private theorem seed_squares (l : ℕ) : (seedShape l).squares = l + 1 :=
  FramedShape.stem_squares l FramedShape.leaf

private theorem seed_circles (l : ℕ) : (seedShape l).circles = 2 * l + 3 :=
  RootedStemPayload.stem_circle_count l FramedShape.leaf

private theorem seed_size (l : ℕ) : (seedShape l).squares + (seedShape l).circles = 3 * l + 4 := by
  rw [seed_squares, seed_circles]
  ring

/-- The edges of the `l`-fold wrap of the leaf. -/
private theorem stem_leaf_edge (l s c : ℕ) :
    (FramedShape.stem l FramedShape.leaf).edge s c =
      if s < l then (if 2 * s ≤ c ∧ c < 2 * s + 4 then 1 else 0)
      else if s = l then
        (if c = 2 * l ∨ c = 2 * l + 1 then 1 else if c = 2 * l + 2 then 2 else 0)
      else 0 := by
  induction l generalizing s c with
  | zero =>
    simp only [FramedShape.stem, FramedShape.leaf]
    split_ifs <;> omega
  | succ l ih =>
    have hsq : (FramedShape.stem l FramedShape.leaf).squares = l + 1 :=
      FramedShape.stem_squares l FramedShape.leaf
    simp only [FramedShape.stem, FramedShape.wrap, FramedShape.value, hsq, stem_leaf_interior, ih]
    split_ifs <;> omega

/-- The index of `g_l`. -/
private theorem seed_index (l : ℕ) (s : Fin (seedShape l).squares)
    (c : Fin (seedShape l).circles) :
    (seedShape l).index s c =
      if s.val < l then (if 2 * s.val ≤ c.val ∧ c.val < 2 * s.val + 4 then 1 else 0)
      else if c.val = 2 * l ∨ c.val = 2 * l + 1 then 1
      else if c.val = 2 * l + 2 then 2 else 0 := by
  have hs : s.val < l + 1 := seed_squares l ▸ s.isLt
  show (FramedShape.stem l FramedShape.leaf).edge s.val c.val = _
  rw [stem_leaf_edge]
  by_cases h : s.val < l
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega)]

private theorem seed_index_left (l : ℕ) (u : Fin (seedShape l).squares) :
    (seedShape l).index u (seedShape l).left = if u.val = 0 then 1 else 0 :=
  (FramedShape.stem_rootedBoundary l FramedShape.leaf_rootedBoundary u.val).1

private theorem seed_index_right (l : ℕ) (u : Fin (seedShape l).squares) :
    (seedShape l).index u (seedShape l).right = if u.val = 0 then 1 else 0 :=
  (FramedShape.stem_rootedBoundary l FramedShape.leaf_rootedBoundary u.val).2

/-- `g_l` is rooted: its boundary circles meet one square, once each, and no other square. -/
private theorem seed_rooted (l : ℕ) : ∃ s₀ : Fin (seedShape l).squares,
    (seedShape l).index s₀ (seedShape l).left = 1 ∧
      (seedShape l).index s₀ (seedShape l).right = 1 ∧
      ∀ s, s ≠ s₀ → (seedShape l).index s (seedShape l).left = 0 ∧
        (seedShape l).index s (seedShape l).right = 0 := by
  refine ⟨⟨0, by rw [seed_squares]; omega⟩, (seed_index_left l _).trans (ite_eq_left rfl),
    (seed_index_right l _).trans (ite_eq_left rfl), fun s hs => ?_⟩
  have h : s.val ≠ 0 := fun h => hs (Fin.ext h)
  exact ⟨(seed_index_left l s).trans (ite_eq_right h),
    (seed_index_right l s).trans (ite_eq_right h)⟩

/-- Every square of `g_l` has row sum four. -/
private theorem seed_rowSum (l : ℕ) (s : Fin (seedShape l).squares) :
    ∑ c, (seedShape l).index s c = 4 :=
  FramedShape.stem_degreeFourRows l FramedShape.leaf_degreeFourRows s.val s.isLt

private theorem seed_index_le (l : ℕ) (s : Fin (seedShape l).squares)
    (c : Fin (seedShape l).circles) : (seedShape l).index s c ≤ 2 :=
  (FramedShape.index_stem_le l FramedShape.leaf FramedShape.leaf_index_le s c).trans (by decide)

private theorem seed_activeDegree_le (l : ℕ) (x : (seedShape l).Vertex) :
    GeometricWord.activeDegree (seedShape l) x ≤ 4 :=
  (FramedShape.activeDegree_stem_le l FramedShape.leaf FramedShape.leaf_activeDegree_le x).trans
    (by decide)

private theorem seed_admissible (l : ℕ) : GeometricWord.Admissible (seedShape l) :=
  FramedShape.admissible_stem l FramedShape.leaf_admissible

private theorem seed_twiceExponent (l : ℕ) : GeometricWord.twiceExponent (seedShape l) = 0 :=
  (FramedShape.twiceExponent_stem l FramedShape.leaf).trans FramedShape.leaf_twiceExponent

private theorem seed_hermiteFactorialWeight (l : ℕ) :
    GeometricWord.hermiteFactorialWeight (seedShape l) = 2 :=
  (FramedShape.hermiteFactorialWeight_stem l FramedShape.leaf).trans
    FramedShape.leaf_hermiteFactorialWeight

/-- `w(g_l) = γ^{(l+1)/2} √2` (exponent zero, Hermite factorial weight two). -/
private theorem seed_shapeWeight (d : ℕ) (γ : ℝ) (l : ℕ) :
    GeometricWord.shapeWeight d γ (seedShape l) = γ ^ (((l : ℝ) + 1) / 2) * Real.sqrt 2 := by
  unfold GeometricWord.shapeWeight
  rw [seed_twiceExponent, seed_hermiteFactorialWeight, seed_squares]
  push_cast
  rw [zero_div, Real.rpow_zero, one_mul]

/-! ### Detachment, local (Ci) and the root condition

The three conditions on the first-order terms are proved on their raw term shapes and pulled back
along embeddings: the renumbered term shape `τ_j` is isomorphic to the pruned shape, which embeds
into the raw shape. -/

/-- Detachment: for every square `t` and circle `x`, some circle `w` reachable from `x` avoiding
`t` keeps an edge at `t` in every linearization: with `k` the number of the decorations `x, L, R`
at `w`, `index t w + k` is odd or `k < index t w`. -/
private def Detached (ρ : BipartiteShape) : Prop :=
  ∀ (t : Fin ρ.squares) (x : Fin ρ.circles), ∃ w : Fin ρ.circles,
    ρ.ReachAvoid (.inl t) (.inr x) (.inr w) ∧
      (Odd (ρ.index t w + ((if w = x then 1 else 0) + (if w = ρ.left then 1 else 0) +
          (if w = ρ.right then 1 else 0))) ∨
        (if w = x then 1 else 0) + (if w = ρ.left then 1 else 0) +
          (if w = ρ.right then 1 else 0) < ρ.index t w)

/-- Local (Ci): every index-one edge `(s, c)` off the boundary has a second edge `(s', c)`,
`s' ≠ s`, whose square also meets the boundary or another neighbor of `s`. -/
private def LocalCi (ρ : BipartiteShape) : Prop :=
  ∀ s c, ρ.index s c = 1 → c = ρ.left ∨ c = ρ.right ∨ ∃ s', s' ≠ s ∧ ∃ w,
    ρ.index s' c ≠ 0 ∧ ρ.index s' w ≠ 0 ∧ (w = ρ.left ∨ w = ρ.right ∨ (w ≠ c ∧ ρ.index s w ≠ 0))

/-- No inner pair at a root: a square meeting each boundary circle once, the only square meeting
them, has row sum other than four or an entry above one. -/
private def RootInner (ρ : BipartiteShape) : Prop :=
  ∀ u : Fin ρ.squares, ρ.index u ρ.left = 1 → ρ.index u ρ.right = 1 →
    (∀ u', u' ≠ u → ρ.index u' ρ.left = 0 ∧ ρ.index u' ρ.right = 0) →
    (∑ w, ρ.index u w) ≠ 4 ∨ ∃ w, 1 < ρ.index u w

/-- A map of `A` into `B`, injective on circles, that preserves the indices and the boundary and
whose image contains both ends of every edge of `B` (the square map need not be injective). -/
private structure ShapeEmbedding (A B : BipartiteShape) where
  square : Fin A.squares → Fin B.squares
  circle : Fin A.circles → Fin B.circles
  circle_injective : Function.Injective circle
  index : ∀ u w, B.index (square u) (circle w) = A.index u w
  left : circle A.left = B.left
  right : circle A.right = B.right
  mem_range : ∀ u c, B.index u c ≠ 0 → (∃ u', square u' = u) ∧ ∃ c', circle c' = c

private def ShapeEmbedding.ofIso {A B : BipartiteShape} (e : Iso A B) : ShapeEmbedding A B where
  square := e.square
  circle := e.circle
  circle_injective := e.circle.injective
  index := e.edge
  left := e.left
  right := e.right
  mem_range u c _ :=
    ⟨⟨e.square.symm u, e.square.apply_symm_apply u⟩, ⟨e.circle.symm c, e.circle.apply_symm_apply c⟩⟩

/-- The pruned shape embeds into the shape by its kept vertices. -/
private noncomputable def ShapeEmbedding.prune (ρ : BipartiteShape) :
    ShapeEmbedding ρ.prune ρ where
  square := ρ.keptSquares.orderEmbOfFin rfl
  circle := ρ.keptCircles.orderEmbOfFin rfl
  circle_injective := (ρ.keptCircles.orderEmbOfFin rfl).injective
  index _ _ := rfl
  left := orderEmbOfFin_keptCircles_prune_left ρ
  right := orderEmbOfFin_keptCircles_prune_right ρ
  mem_range u c hc :=
    ⟨(Finset.range_orderEmbOfFin ρ.keptSquares rfl).ge
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc⟩),
      (Finset.range_orderEmbOfFin ρ.keptCircles rfl).ge
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨u, hc⟩⟩)⟩

private def ShapeEmbedding.trans {A B C : BipartiteShape} (e : ShapeEmbedding A B)
    (f : ShapeEmbedding B C) : ShapeEmbedding A C where
  square := f.square ∘ e.square
  circle := f.circle ∘ e.circle
  circle_injective := f.circle_injective.comp e.circle_injective
  index u w := (f.index (e.square u) (e.circle w)).trans (e.index u w)
  left := (congrArg f.circle e.left).trans f.left
  right := (congrArg f.circle e.right).trans f.right
  mem_range u c hc := by
    obtain ⟨⟨u', rfl⟩, c', rfl⟩ := f.mem_range u c hc
    obtain ⟨⟨u'', rfl⟩, c'', rfl⟩ := e.mem_range u' c' (by rwa [f.index] at hc)
    exact ⟨⟨u'', rfl⟩, c'', rfl⟩

/-- The renumbered term shape `τ_j` embeds into the raw term shape. -/
private noncomputable def termFramedEmbedding (σ : BipartiteShape) (π : Pattern σ)
    (b : Fin 4 → Bool) (hnd : (decorated σ π).shape.left ≠ (decorated σ π).shape.right) :
    ShapeEmbedding (termFramed σ (π, b)).toShape (termRaw σ π b) :=
  (ShapeEmbedding.ofIso ((termShape σ π b).toFramedIso (termShape_left_ne_right σ π b hnd))).trans
    (ShapeEmbedding.prune (termRaw σ π b))

/-- Detachment pulls back along embeddings: paths avoiding a square lift to the smaller shape. -/
private theorem ShapeEmbedding.detached {A B : BipartiteShape} (e : ShapeEmbedding A B)
    (h : Detached B) : Detached A := by
  intro t x
  have lift : ∀ z : B.Vertex, B.ReachAvoid (.inl (e.square t)) (.inr (e.circle x)) z →
      ∃ z' : A.Vertex, Sum.map e.square e.circle z' = z ∧ A.ReachAvoid (.inl t) (.inr x) z' := by
    intro z hz
    induction hz with
    | refl => exact ⟨.inr x, rfl, .refl⟩
    | @tail z₁ z₂ _ hstep ih =>
      obtain ⟨z₁', rfl, hz₁'⟩ := ih
      obtain ⟨hne1, hne2, hadj⟩ := hstep
      have hne1' : z₁' ≠ .inl t := fun h => hne1 (by rw [h]; rfl)
      rcases z₁' with u | c <;> rcases z₂ with u₂ | c₂
      · exact hadj.elim
      · obtain ⟨-, c', rfl⟩ := e.mem_range _ _ hadj
        refine ⟨.inr c', rfl, hz₁'.tail ⟨hne1', Sum.inr_ne_inl, ?_⟩⟩
        show A.index u c' ≠ 0
        rw [← e.index]
        exact hadj
      · obtain ⟨⟨u', rfl⟩, -⟩ := e.mem_range _ _ hadj
        have hne2' : (Sum.inl u' : A.Vertex) ≠ .inl t := fun h => hne2 (by rw [Sum.inl_injective h])
        refine ⟨.inl u', rfl, hz₁'.tail ⟨Sum.inr_ne_inl, hne2', ?_⟩⟩
        show A.index u' c ≠ 0
        rw [← e.index]
        exact hadj
      · exact hadj.elim
  obtain ⟨w, hw, hgood⟩ := h (e.square t) (e.circle x)
  obtain ⟨z', hz', hpath⟩ := lift _ hw
  rcases z' with u | w'
  · exact absurd hz' (by simp)
  · have hw' : e.circle w' = w := Sum.inr_injective hz'
    subst hw'
    refine ⟨w', hpath, ?_⟩
    have e1 : (if e.circle w' = e.circle x then 1 else 0) = (if w' = x then 1 else 0) :=
      if_congr e.circle_injective.eq_iff rfl rfl
    have e2 : (if e.circle w' = B.left then 1 else 0) = (if w' = A.left then 1 else 0) :=
      if_congr (by rw [← e.left, e.circle_injective.eq_iff]) rfl rfl
    have e3 : (if e.circle w' = B.right then 1 else 0) = (if w' = A.right then 1 else 0) :=
      if_congr (by rw [← e.right, e.circle_injective.eq_iff]) rfl rfl
    rw [e1, e2, e3, e.index] at hgood
    exact hgood

/-- Local (Ci) pulls back along embeddings. -/
private theorem ShapeEmbedding.localCi {A B : BipartiteShape} (e : ShapeEmbedding A B)
    (h : LocalCi B) : LocalCi A := by
  intro s c hsc
  rcases h (e.square s) (e.circle c) (by rw [e.index]; exact hsc) with
    hc | hc | ⟨s', hs', w, h1, h2, h3⟩
  · exact Or.inl (e.circle_injective (hc.trans e.left.symm))
  · exact Or.inr (Or.inl (e.circle_injective (hc.trans e.right.symm)))
  · obtain ⟨⟨s'', rfl⟩, -⟩ := e.mem_range _ _ h1
    obtain ⟨-, w', rfl⟩ := e.mem_range _ _ h2
    refine Or.inr (Or.inr ⟨s'', fun h => hs' (by rw [h]), w', by rw [← e.index]; exact h1,
      by rw [← e.index]; exact h2, ?_⟩)
    rcases h3 with h | h | ⟨h4, h5⟩
    · exact Or.inl (e.circle_injective (h.trans e.left.symm))
    · exact Or.inr (Or.inl (e.circle_injective (h.trans e.right.symm)))
    · exact Or.inr (Or.inr ⟨fun h => h4 (by rw [h]), by rw [← e.index]; exact h5⟩)

/-- The root condition pulls back along embeddings. -/
private theorem ShapeEmbedding.rootInner {A B : BipartiteShape} (e : ShapeEmbedding A B)
    (h : RootInner B) : RootInner A := by
  intro t hL hR hu
  have hL' : B.index (e.square t) B.left = 1 := by rw [← e.left, e.index]; exact hL
  have hR' : B.index (e.square t) B.right = 1 := by rw [← e.right, e.index]; exact hR
  have hu' : ∀ u', u' ≠ e.square t → B.index u' B.left = 0 ∧ B.index u' B.right = 0 := by
    intro u' hne
    have key : ∀ c, (∀ s, s ≠ t → A.index s c = 0) → B.index u' (e.circle c) = 0 := by
      intro c hc
      by_contra h0
      obtain ⟨⟨s, rfl⟩, -⟩ := e.mem_range _ _ h0
      rw [e.index] at h0
      exact h0 (hc s fun h' => hne (by rw [h']))
    rw [← e.left, ← e.right]
    exact ⟨key _ fun s hs => (hu s hs).1, key _ fun s hs => (hu s hs).2⟩
  have hsum : (∑ w, B.index (e.square t) w) = ∑ c, A.index t c :=
    (Fintype.sum_of_injective e.circle e.circle_injective _ _
      (fun w hw => by
        by_contra h0
        exact hw (e.mem_range _ _ h0).2)
      fun c => (e.index t c).symm).symm
  rcases h (e.square t) hL' hR' hu' with h1 | ⟨w, hw⟩
  · exact Or.inl (hsum ▸ h1)
  · obtain ⟨-, c, rfl⟩ := e.mem_range (e.square t) w (by omega)
    exact Or.inr ⟨c, by rw [← e.index]; exact hw⟩

/-! ### Terms of the pattern expansion -/

/-- The linearized row at `w`: `index + 2·(lowerings at w) = initial + (decorations at w)`. -/
private theorem exists_row_add_two_mul_eq {ρ : BipartiteShape} {Q : Fin ρ.squares}
    {r : Fin ρ.circles → ℕ} {D : Fin 4 → Fin ρ.circles} {b : Fin 4 → Bool}
    (hrowQ : ∀ w, ρ.index Q w = linIndex 4 r D b w) (hv : LinValid 4 r D b) (w : Fin ρ.circles) :
    ∃ low : ℕ, low ≤ (if D 0 = w then 1 else 0) + (if D 1 = w then 1 else 0) +
        (if D 2 = w then 1 else 0) + (if D 3 = w then 1 else 0) ∧
      ρ.index Q w + 2 * low = r w + ((if D 0 = w then 1 else 0) + (if D 1 = w then 1 else 0) +
        (if D 2 = w then 1 else 0) + (if D 3 = w then 1 else 0)) := by
  obtain ⟨low, hlow, hl⟩ := exists_linIndex_add_two_mul_eq_of_valid 4 r D b hv w
  simp only [Fin.sum_univ_four] at hlow hl
  exact ⟨low, hlow, by rw [hrowQ]; exact hl⟩

/-- Two edges at a square `q ≠ s` join their circles avoiding `s`. -/
private theorem reachAvoid_of_index_ne_zero {ρ : BipartiteShape} {s q : Fin ρ.squares}
    {c c' : Fin ρ.circles} (hq : q ≠ s) (h1 : ρ.index q c ≠ 0) (h2 : ρ.index q c' ≠ 0) :
    ρ.ReachAvoid (.inl s) (.inr c) (.inr c') := by
  have hq' : (Sum.inl q : ρ.Vertex) ≠ Sum.inl s := fun h => hq (Sum.inl_injective h)
  exact (Relation.ReflTransGen.single ⟨Sum.inr_ne_inl, hq', h1⟩).tail ⟨hq', Sum.inr_ne_inl, h2⟩

/-! ### First-order patterns -/

/-- **The first-order patterns.** For an admissible shape of exponent zero, a valid term with
`effTwice = −1` decorates a fresh square with one fresh and one old boundary circle (`F1`), an
old square with two fresh boundary circles and one removed circle (`F2`), an old square with one
fresh boundary circle and two removed circles (`F3`), or an old square with two old boundary
circles, one removed square and one removed circle (`F4`). -/
private theorem pattern_cases_of_effTwice_eq_neg_one (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (h2e : GeometricWord.twiceExponent σ = 0) (π : Pattern σ)
    (b : Fin 4 → Bool) (hv : TermValid σ π b) (he : effTwice σ π b = -1) :
    (∃ x, π = (none, some x, none) ∨ π = (none, none, some x)) ∨
      (∃ t, π = (some t, none, none) ∧ removedCircles σ π b = 1) ∨
      (∃ t x, (π = (some t, some x, none) ∨ π = (some t, none, some x)) ∧
        removedCircles σ π b = 2) ∨
      ∃ t x y, π = (some t, some x, some y) ∧ removedSquares σ π b = 1 ∧
        removedCircles σ π b = 1 := by
  have heq := effTwice_eq σ π b hv
  rw [he, h2e] at heq
  have hrs := removedSquares_le_one σ hσ π b
  have hrc := removedCircles_le_two σ hσ π b
  rcases π with ⟨_ | t, _ | x, _ | y⟩
  · have h1 := removedSquares_eq_zero σ hσ _ b hv (Or.inl rfl)
    have h2 := removedCircles_eq_zero σ hσ (none, none, none) b rfl
    have hf : freshWeight (σ := σ) (none, none, none) = 4 := rfl
    omega
  · exact Or.inl ⟨y, Or.inr rfl⟩
  · exact Or.inl ⟨x, Or.inl rfl⟩
  · have h2 := removedCircles_eq_zero σ hσ (none, some x, some y) b rfl
    have hf : freshWeight (σ := σ) (none, some x, some y) = 2 := rfl
    omega
  · have h1 := removedSquares_eq_zero σ hσ _ b hv (Or.inl rfl)
    have hf : freshWeight (σ := σ) (some t, none, none) = 2 := rfl
    exact Or.inr (Or.inl ⟨t, rfl, by omega⟩)
  · have h1 := removedSquares_eq_zero σ hσ _ b hv (Or.inl rfl)
    have hf : freshWeight (σ := σ) (some t, none, some y) = 1 := rfl
    exact Or.inr (Or.inr (Or.inl ⟨t, y, Or.inr rfl, by omega⟩))
  · have h1 := removedSquares_eq_zero σ hσ _ b hv (Or.inr rfl)
    have hf : freshWeight (σ := σ) (some t, some x, none) = 1 := rfl
    exact Or.inr (Or.inr (Or.inl ⟨t, x, Or.inl rfl, by omega⟩))
  · have hf : freshWeight (σ := σ) (some t, some x, some y) = 0 := rfl
    exact Or.inr (Or.inr (Or.inr ⟨t, x, y, rfl, by omega, by omega⟩))

/-- No first-order term of `g_l` decorates two old boundary circles: a term `(t, x, y)` with one
removed square removes both `L` and `R` (the row of `t` is the indicator of `{x, y, L, R}`). -/
private theorem seed_removedCircles_eq_two (l : ℕ) (t : Fin (seedShape l).squares)
    (x y : Fin (seedShape l).circles) (b : Fin 4 → Bool)
    (hv : TermValid (seedShape l) (some t, some x, some y) b) (hxy : x ≠ y)
    (hrs : removedSquares (seedShape l) (some t, some x, some y) b = 1) :
    removedCircles (seedShape l) (some t, some x, some y) b = 2 := by
  have hσ := seed_admissible l
  have hci := seed_circles l
  have hLv : ((seedShape l).left : ℕ) = 0 := rfl
  have hRv : ((seedShape l).right : ℕ) = 1 := rfl
  have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hz := (removedSquares_eq_one_iff (seedShape l) hσ _ b).mp hrs
  have eF : ∀ a w : Fin (seedShape l).circles,
      (if a = w then 1 else 0) = if a.val = w.val then 1 else 0 :=
    fun a w => if_congr Fin.ext_iff rfl rfl
  have eLR : ∀ w : Fin (seedShape l).circles, (if (seedShape l).left = w then 1 else 0) +
      (if (seedShape l).right = w then 1 else 0) = if w.val < 2 then 1 else 0 := by
    intro w
    rw [eF, eF]
    split_ifs <;> omega
  have par : ∀ w : Fin (seedShape l).circles, ∃ low : ℕ,
      2 * low = (seedShape l).index t w + ((if x.val = w.val then 1 else 0) +
        (if y.val = w.val then 1 else 0) + if w.val < 2 then 1 else 0) := by
    intro w
    obtain ⟨low, -, h⟩ := exists_row_add_two_mul_eq
      (termRaw_index_of_eq (seedShape l) (some t, some x, some y) b rfl) hv w
    have h0 : (termRaw (seedShape l) (some t, some x, some y) b).index t w = 0 :=
      (termRaw_index_of_eq (seedShape l) (some t, some x, some y) b rfl w).trans (hz w)
    have h' : (termRaw (seedShape l) (some t, some x, some y) b).index t w + 2 * low =
        (seedShape l).index t w + ((if x = w then 1 else 0) + (if y = w then 1 else 0) +
          (if (seedShape l).left = w then 1 else 0) +
          (if (seedShape l).right = w then 1 else 0)) := h
    rw [eF x w, eF y w] at h'
    have e := eLR w
    exact ⟨low, by omega⟩
  obtain ⟨lowL, hpL⟩ := par (seedShape l).left
  obtain ⟨lowR, hpR⟩ := par (seedShape l).right
  rw [seed_index_left] at hpL
  rw [seed_index_right] at hpR
  have ht0 : t.val = 0 := by
    by_contra ht0
    have htl : t.val < l + 1 := seed_squares l ▸ t.isLt
    obtain ⟨c, hc⟩ : ∃ c : Fin (seedShape l).circles, c.val = 2 * t.val :=
      ⟨⟨2 * t.val, by omega⟩, rfl⟩
    obtain ⟨lowc, hpc⟩ := par c
    have hic : (seedShape l).index t c = 1 := by
      rw [seed_index]
      split_ifs <;> omega
    rw [hic] at hpc
    have a1 : (x.val = 0 ∧ y.val ≠ 0) ∨ (x.val ≠ 0 ∧ y.val = 0) := by
      split_ifs at hpL <;> omega
    have a2 : (x.val = 1 ∧ y.val ≠ 1) ∨ (x.val ≠ 1 ∧ y.val = 1) := by
      split_ifs at hpR <;> omega
    have a3 : x.val = 2 * t.val ∨ y.val = 2 * t.val := by
      split_ifs at hpc <;> omega
    omega
  have hxL : x.val ≠ 0 ∧ y.val ≠ 0 := by
    split_ifs at hpL <;> omega
  have hxR : x.val ≠ 1 ∧ y.val ≠ 1 := by
    split_ifs at hpR <;> omega
  have hne : ∀ u : Fin (seedShape l).squares, u ≠ t → ¬u.val = 0 :=
    fun u hu hu0 => hu (Fin.ext (hu0.trans ht0.symm))
  refine (removedCircles_eq_two_iff (seedShape l) hσ _ b).mpr
    ⟨fun h => ?_, ⟨fun u => ?_, fun h => ?_, fun h => ?_⟩, ⟨fun u => ?_, fun h => ?_, fun h => ?_⟩⟩
  · have h' : ((seedShape l).left : ℕ) = (seedShape l).right := congrArg Fin.val h
    omega
  · by_cases hu : u = t
    · rw [hu]
      exact (termRaw_index_of_eq _ _ b rfl _).trans (hz _)
    · exact (termRaw_index_of_ne (seedShape l) (some t, some x, some y) b u _ hu).trans
        ((seed_index_left l u).trans (ite_eq_right (hne u hu)))
  · have h' : ((seedShape l).left : ℕ) = x.val := congrArg Fin.val h
    omega
  · have h' : ((seedShape l).left : ℕ) = y.val := congrArg Fin.val h
    omega
  · by_cases hu : u = t
    · rw [hu]
      exact (termRaw_index_of_eq _ _ b rfl _).trans (hz _)
    · exact (termRaw_index_of_ne (seedShape l) (some t, some x, some y) b u _ hu).trans
        ((seed_index_right l u).trans (ite_eq_right (hne u hu)))
  · have h' : ((seedShape l).right : ℕ) = x.val := congrArg Fin.val h
    omega
  · have h' : ((seedShape l).right : ℕ) = y.val := congrArg Fin.val h
    omega

/-! ### Detachment of the first-order terms -/

/-- The intact stem squares of the levels `a, …, b`, all different from `s`, join the circles
`2a, …, 2b + 3` avoiding `s`. -/
private theorem reachAvoid_of_ladder (l : ℕ) {ρ : BipartiteShape}
    (oS : Fin (seedShape l).squares → Fin ρ.squares)
    (oC : Fin (seedShape l).circles → Fin ρ.circles) (s : Fin ρ.squares) (a b : ℕ)
    (hab : a ≤ b) (hbl : b ≤ l)
    (hint : ∀ u : Fin (seedShape l).squares, a ≤ u.val → u.val ≤ b →
      oS u ≠ s ∧ ∀ c, ρ.index (oS u) (oC c) = (seedShape l).index u c)
    (c c' : Fin (seedShape l).circles) (hc : 2 * a ≤ c.val) (hc2 : c.val ≤ 2 * b + 3)
    (hc' : 2 * a ≤ c'.val) (hc2' : c'.val ≤ 2 * b + 3) :
    ρ.ReachAvoid (.inl s) (.inr (oC c)) (.inr (oC c')) := by
  have hsq := seed_squares l
  have hci := seed_circles l
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin (seedShape l).circles, c₀.val = 2 * a :=
    ⟨⟨2 * a, by omega⟩, rfl⟩
  have key : ∀ n, ∀ c : Fin (seedShape l).circles, c.val / 2 = a + n → 2 * a ≤ c.val →
      c.val ≤ 2 * b + 3 → ρ.ReachAvoid (.inl s) (.inr (oC c)) (.inr (oC c₀)) := by
    intro n
    induction n with
    | zero =>
      intro c hc1 _ _
      obtain ⟨u, hu⟩ : ∃ u : Fin (seedShape l).squares, u.val = a := ⟨⟨a, by omega⟩, rfl⟩
      obtain ⟨hus, hui⟩ := hint u (by omega) (by omega)
      refine reachAvoid_of_index_ne_zero hus ?_ ?_
      · rw [hui, seed_index]
        split_ifs <;> omega
      · rw [hui, seed_index]
        split_ifs <;> omega
    | succ n ih =>
      intro c hc1 hc2 hc3
      obtain ⟨u, hu⟩ : ∃ u : Fin (seedShape l).squares, u.val = a + n :=
        ⟨⟨a + n, by omega⟩, rfl⟩
      obtain ⟨c', hc'⟩ : ∃ c' : Fin (seedShape l).circles, c'.val = 2 * (a + n) :=
        ⟨⟨2 * (a + n), by omega⟩, rfl⟩
      obtain ⟨hus, hui⟩ := hint u (by omega) (by omega)
      refine (reachAvoid_of_index_ne_zero hus ?_ ?_).trans (ih c' (by omega) (by omega) (by omega))
      · rw [hui, seed_index]
        split_ifs <;> omega
      · rw [hui, seed_index]
        split_ifs <;> omega
  exact (key (c.val / 2 - a) c (by omega) hc hc2).trans
    (key (c'.val / 2 - a) c' (by omega) hc' hc2').symm

/-- (DC) of a stem with a cap square `Q` (levels `≥ a` intact) whose row is `1` on the top pair,
on a fresh boundary circle `f` and on the other boundary circle `oC x` (`x` in the top pair: `0` or
`2` there instead). -/
private theorem detached_of_cap (l a : ℕ) (hal : a ≤ l) {ρ : BipartiteShape}
    (oS : Fin (seedShape l).squares → Fin ρ.squares)
    (oC : Fin (seedShape l).circles → Fin ρ.circles) (hoS : Function.Injective oS)
    (hoC : Function.Injective oC) (Q : Fin ρ.squares) (f : Fin ρ.circles)
    (x : Fin (seedShape l).circles)
    (hlad : ∀ u : Fin (seedShape l).squares, a ≤ u.val →
      oS u ≠ Q ∧ ∀ c, ρ.index (oS u) (oC c) = (seedShape l).index u c)
    (hladf : ∀ u : Fin (seedShape l).squares, a ≤ u.val → ∀ w, (∀ c, oC c ≠ w) →
      ρ.index (oS u) w = 0)
    (hsurj : ∀ s, s = Q ∨ ∃ u : Fin (seedShape l).squares, a ≤ u.val ∧ oS u = s)
    (hf : ∀ c, oC c ≠ f) (hQf : ρ.index Q f = 1)
    (hQo : ∀ w, (∀ c, oC c ≠ w) → w ≠ f → ρ.index Q w = 0)
    (hlow : ∀ c : Fin (seedShape l).circles, c.val < 2 * a → ρ.index Q (oC c) = 0)
    (hx : 2 * a ≤ x.val)
    (hbd : (ρ.left = oC x ∧ ρ.right = f) ∨ (ρ.left = f ∧ ρ.right = oC x))
    (hrow : ∀ c : Fin (seedShape l).circles, 2 * a ≤ c.val → ∃ low,
      ρ.index Q (oC c) + 2 * low =
        (if c.val = 2 * a ∨ c.val = 2 * a + 1 then 1 else 0) + (if c = x then 1 else 0)) :
    Detached ρ := by
  have hsq := seed_squares l
  have hci := seed_circles l
  have eC : ∀ c c' : Fin (seedShape l).circles,
      (if oC c = oC c' then 1 else 0) = if c.val = c'.val then 1 else 0 :=
    fun c c' => if_congr (hoC.eq_iff.trans Fin.ext_iff) rfl rfl
  have eCf : ∀ c, (if oC c = f then 1 else 0) = 0 := fun c => ite_eq_right (hf c)
  have eFC : ∀ c, (if f = oC c then 1 else 0) = 0 := fun c => ite_eq_right (fun h => hf c h.symm)
  have eFF : (if f = f then 1 else 0) = 1 := ite_eq_left rfl
  have fin : ∀ (t : Fin ρ.squares) (y w : Fin ρ.circles) (k : ℕ),
      ρ.ReachAvoid (.inl t) (.inr y) (.inr w) →
      (if w = y then 1 else 0) + (if w = oC x then 1 else 0) + (if w = f then 1 else 0) = k →
      ((ρ.index t w + k) % 2 = 1 ∨ k < ρ.index t w) →
      ∃ w : Fin ρ.circles, ρ.ReachAvoid (.inl t) (.inr y) (.inr w) ∧
        (Odd (ρ.index t w + ((if w = y then 1 else 0) + (if w = ρ.left then 1 else 0) +
            (if w = ρ.right then 1 else 0))) ∨
          (if w = y then 1 else 0) + (if w = ρ.left then 1 else 0) +
            (if w = ρ.right then 1 else 0) < ρ.index t w) := by
    intro t y w k hp hk hg
    refine ⟨w, hp, ?_⟩
    have hk' : (if w = y then 1 else 0) + (if w = ρ.left then 1 else 0) +
        (if w = ρ.right then 1 else 0) = k := by
      rcases hbd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
    rw [hk', Nat.odd_iff]
    exact hg
  have htop : ∀ c : Fin (seedShape l).circles, (c.val = 2 * a ∨ c.val = 2 * a + 1) →
      c.val ≠ x.val → ρ.index Q (oC c) = 1 := by
    intro c hc hcx
    obtain ⟨low, h⟩ := hrow c (by omega)
    rw [ite_eq_left hc, ite_eq_right (fun h => hcx (congrArg Fin.val h))] at h
    omega
  obtain ⟨c₁, hc₁v, hc₁x, hc₁Q⟩ : ∃ c₁ : Fin (seedShape l).circles,
      (c₁.val = 2 * a ∨ c₁.val = 2 * a + 1) ∧ c₁.val ≠ x.val ∧ ρ.index Q (oC c₁) = 1 := by
    by_cases hxa : x.val = 2 * a
    · exact ⟨⟨2 * a + 1, by omega⟩, Or.inr rfl, by simp only; omega,
        htop _ (Or.inr rfl) (by simp only; omega)⟩
    · exact ⟨⟨2 * a, by omega⟩, Or.inl rfl, by simp only; omega,
        htop _ (Or.inl rfl) (by simp only; omega)⟩
  have hQf0 : ρ.index Q f ≠ 0 := by rw [hQf]; exact one_ne_zero
  have hQc₁ : ρ.index Q (oC c₁) ≠ 0 := by rw [hc₁Q]; exact one_ne_zero
  intro s y
  rcases hsurj s with hs | ⟨v, hva, hs⟩
  · -- the cap square
    rw [hs]
    by_cases hyo : ∃ c, oC c = y
    · obtain ⟨c₀, rfl⟩ := hyo
      have hc₀l := c₀.isLt
      by_cases hc₀a : c₀.val < 2 * a
      · refine fin Q (oC c₀) (oC c₀) 1 .refl ?_ ?_
        · rw [eC, eC, eCf]
          split_ifs <;> omega
        · rw [hlow c₀ hc₀a]
          left
          rfl
      · have hpath : ∀ c : Fin (seedShape l).circles, 2 * a ≤ c.val →
            ρ.ReachAvoid (.inl Q) (.inr (oC c₀)) (.inr (oC c)) := fun c hc =>
          reachAvoid_of_ladder l oS oC Q a l hal le_rfl (fun u hu _ => hlad u hu) c₀ c
            (not_lt.mp hc₀a) (by omega) hc (by have := c.isLt; omega)
        by_cases hex : ∃ c : Fin (seedShape l).circles, (c.val = 2 * a ∨ c.val = 2 * a + 1) ∧
            c.val ≠ c₀.val ∧ c.val ≠ x.val
        · obtain ⟨c, hcv, hcc₀, hcx⟩ := hex
          refine fin Q (oC c₀) (oC c) 0 (hpath c (by omega)) ?_ ?_
          · rw [eC, eC, eCf]
            split_ifs <;> omega
          · rw [htop c hcv hcx]
            right
            omega
        · push Not at hex
          have hp := hex ⟨2 * a, by omega⟩ (Or.inl rfl)
          have hq := hex ⟨2 * a + 1, by omega⟩ (Or.inr rfl)
          simp only at hp hq
          have hxt : (x.val = 2 * a ∨ x.val = 2 * a + 1) ∧ c₀.val ≠ x.val := by omega
          obtain ⟨low, hlw⟩ := hrow x hx
          rw [ite_eq_left hxt.1, ite_eq_left rfl] at hlw
          refine fin Q (oC c₀) (oC x) 1 (hpath x hx) ?_ ?_
          · rw [eC, eC, eCf]
            split_ifs <;> omega
          · left
            omega
    · by_cases hyf : y = f
      · have hp : ρ.ReachAvoid (.inl Q) (.inr y) (.inr f) := by
          rw [hyf]
          exact .refl
        refine fin Q y f 2 hp ?_ ?_
        · rw [ite_eq_left hyf.symm, eFC, eFF]
        · rw [hQf]
          left
          rfl
      · refine fin Q y y 1 .refl ?_ ?_
        · rw [ite_eq_left rfl, ite_eq_right (fun h => hyo ⟨x, h.symm⟩), ite_eq_right hyf]
        · rw [hQo y (fun c h => hyo ⟨c, h⟩) hyf]
          left
          rfl
  · -- a stem square
    rw [← hs]
    obtain ⟨hvQ, hvi⟩ := hlad v hva
    have hne : ∀ u : Fin (seedShape l).squares, u.val ≠ v.val → oS u ≠ oS v :=
      fun u hu h => hu (congrArg Fin.val (hoS h))
    have hupper : a < v.val → ∀ c c' : Fin (seedShape l).circles, 2 * a ≤ c.val →
        c.val ≤ 2 * v.val + 1 → 2 * a ≤ c'.val → c'.val ≤ 2 * v.val + 1 →
        ρ.ReachAvoid (.inl (oS v)) (.inr (oC c)) (.inr (oC c')) := fun h c c' h1 h2 h3 h4 =>
      reachAvoid_of_ladder l oS oC (oS v) a (v.val - 1) (by omega) (by omega)
        (fun u hu1 hu2 => ⟨hne u (by omega), (hlad u hu1).2⟩) c c' h1 (by omega) h3 (by omega)
    have hlower : v.val < l → ∀ c c' : Fin (seedShape l).circles, 2 * v.val + 2 ≤ c.val →
        2 * v.val + 2 ≤ c'.val → ρ.ReachAvoid (.inl (oS v)) (.inr (oC c)) (.inr (oC c')) :=
      fun h c c' h1 h2 =>
      reachAvoid_of_ladder l oS oC (oS v) (v.val + 1) l (by omega) le_rfl
        (fun u hu1 _ => ⟨hne u (by omega), (hlad u (by omega)).2⟩) c c' (by omega)
        (by have := c.isLt; omega) (by omega) (by have := c'.isLt; omega)
    have hvf : ρ.index (oS v) f = 0 := hladf v hva f hf
    by_cases hyo : ∃ c, oC c = y
    · obtain ⟨c₀, rfl⟩ := hyo
      have hc₀l := c₀.isLt
      by_cases hc₀a : c₀.val < 2 * a
      · refine fin (oS v) (oC c₀) (oC c₀) 1 .refl ?_ ?_
        · rw [eC, eC, eCf]
          split_ifs <;> omega
        · rw [hvi, seed_index]
          left
          split_ifs <;> omega
      · by_cases hup : c₀.val ≤ 2 * v.val + 1
        · by_cases hva' : a < v.val
          · refine fin (oS v) (oC c₀) f 1 ((hupper hva' c₀ c₁ (not_lt.mp hc₀a) hup (by omega)
              (by omega)).trans (reachAvoid_of_index_ne_zero hvQ.symm hQc₁ hQf0)) ?_ ?_
            · rw [eFC, eFC, eFF]
            · rw [hvf]
              left
              rfl
          · obtain ⟨low, hlw⟩ := hrow c₀ (not_lt.mp hc₀a)
            by_cases hQc₀ : ρ.index Q (oC c₀) = 0
            · have hc₀x : c₀.val = x.val := by
                by_contra h
                rw [ite_eq_left (by omega), ite_eq_right (fun h' => h (congrArg Fin.val h'))]
                  at hlw
                omega
              refine fin (oS v) (oC c₀) (oC c₀) 2 .refl ?_ ?_
              · rw [eC, eC, eCf]
                split_ifs <;> omega
              · rw [hvi, seed_index]
                left
                split_ifs <;> omega
            · refine fin (oS v) (oC c₀) f 1 (reachAvoid_of_index_ne_zero hvQ.symm hQc₀ hQf0) ?_ ?_
              · rw [eFC, eFC, eFF]
              · rw [hvf]
                left
                rfl
        · by_cases hxl' : 2 * v.val + 2 ≤ x.val
          · have hQx : ρ.index Q (oC x) ≠ 0 := by
              obtain ⟨low, h⟩ := hrow x hx
              rw [ite_eq_right (by omega), ite_eq_left rfl] at h
              omega
            have hpath : ρ.ReachAvoid (.inl (oS v)) (.inr (oC c₀)) (.inr (oC x)) := by
              by_cases hvl' : v.val < l
              · exact hlower hvl' c₀ x (by omega) hxl'
              · have : c₀ = x := Fin.ext (by omega)
                rw [this]
                exact .refl
            refine fin (oS v) (oC c₀) f 1
              (hpath.trans (reachAvoid_of_index_ne_zero hvQ.symm hQx hQf0)) ?_ ?_
            · rw [eFC, eFC, eFF]
            · rw [hvf]
              left
              rfl
          · by_cases hvl' : v.val < l
            · obtain ⟨c, hcv, hcc₀⟩ : ∃ c : Fin (seedShape l).circles,
                  (c.val = 2 * v.val + 2 ∨ c.val = 2 * v.val + 3) ∧ c.val ≠ c₀.val := by
                by_cases h : c₀.val = 2 * v.val + 2
                · exact ⟨⟨2 * v.val + 3, by omega⟩, Or.inr rfl, by simp only; omega⟩
                · exact ⟨⟨2 * v.val + 2, by omega⟩, Or.inl rfl, by simp only; omega⟩
              refine fin (oS v) (oC c₀) (oC c) 0 (hlower hvl' c₀ c (by omega) (by omega)) ?_ ?_
              · rw [eC, eC, eCf]
                split_ifs <;> omega
              · rw [hvi, seed_index]
                right
                split_ifs <;> omega
            · refine fin (oS v) (oC c₀) (oC c₀) 1 .refl ?_ ?_
              · rw [eC, eC, eCf]
                split_ifs <;> omega
              · rw [hvi, seed_index]
                left
                split_ifs <;> omega
    · by_cases hyf : y = f
      · have hp₀ : ρ.ReachAvoid (.inl (oS v)) (.inr y) (.inr (oC c₁)) := by
          rw [hyf]
          exact reachAvoid_of_index_ne_zero hvQ.symm hQf0 hQc₁
        by_cases hva' : a < v.val
        · obtain ⟨c, hcv, hcx⟩ : ∃ c : Fin (seedShape l).circles,
              (c.val = 2 * v.val ∨ c.val = 2 * v.val + 1) ∧ c.val ≠ x.val := by
            by_cases h : x.val = 2 * v.val
            · exact ⟨⟨2 * v.val + 1, by omega⟩, Or.inr rfl, by simp only; omega⟩
            · exact ⟨⟨2 * v.val, by omega⟩, Or.inl rfl, by simp only; omega⟩
          refine fin (oS v) y (oC c) 0 (hp₀.trans (hupper hva' c₁ c (by omega) (by omega)
            (by omega) (by omega))) ?_ ?_
          · rw [hyf, eCf, eC]
            split_ifs <;> omega
          · rw [hvi, seed_index]
            right
            split_ifs <;> omega
        · refine fin (oS v) y (oC c₁) 0 hp₀ ?_ ?_
          · rw [hyf, eCf, eC]
            split_ifs <;> omega
          · rw [hvi, seed_index]
            right
            split_ifs <;> omega
      · refine fin (oS v) y y 1 .refl ?_ ?_
        · rw [ite_eq_left rfl, ite_eq_right (fun h => hyo ⟨x, h.symm⟩), ite_eq_right hyf]
        · rw [hladf v hva y (fun c h => hyo ⟨c, h⟩)]
          left
          rfl

/-- (DC) of a stem from level one with the root `Q` carrying the top pair, two fresh boundary
circles `f, g` (index one) and the old boundary circles `L, R` with even index. -/
private theorem detached_of_root (l : ℕ) (hl : 1 ≤ l) {ρ : BipartiteShape}
    (oS : Fin (seedShape l).squares → Fin ρ.squares)
    (oC : Fin (seedShape l).circles → Fin ρ.circles) (hoS : Function.Injective oS)
    (hoC : Function.Injective oC) (Q : Fin ρ.squares) (f g : Fin ρ.circles)
    (hlad : ∀ u : Fin (seedShape l).squares, 1 ≤ u.val →
      oS u ≠ Q ∧ ∀ c, ρ.index (oS u) (oC c) = (seedShape l).index u c)
    (hladf : ∀ u : Fin (seedShape l).squares, 1 ≤ u.val → ∀ w, (∀ c, oC c ≠ w) →
      ρ.index (oS u) w = 0)
    (hsurj : ∀ s, s = Q ∨ ∃ u : Fin (seedShape l).squares, 1 ≤ u.val ∧ oS u = s)
    (hf : ∀ c, oC c ≠ f) (hg : ∀ c, oC c ≠ g) (hfg : f ≠ g)
    (hQf : ρ.index Q f = 1) (hQg : ρ.index Q g = 1)
    (hQo : ∀ w, (∀ c, oC c ≠ w) → w ≠ f → w ≠ g → ρ.index Q w = 0)
    (hlow : ∀ c : Fin (seedShape l).circles, c.val < 2 → ρ.index Q (oC c) % 2 = 0)
    (hbl : ρ.left = f) (hbr : ρ.right = g)
    (hrow : ∀ c : Fin (seedShape l).circles, 2 ≤ c.val →
      ρ.index Q (oC c) = if c.val = 2 ∨ c.val = 3 then 1 else 0) : Detached ρ := by
  have hsq := seed_squares l
  have hci := seed_circles l
  have eC : ∀ c c' : Fin (seedShape l).circles,
      (if oC c = oC c' then 1 else 0) = if c.val = c'.val then 1 else 0 :=
    fun c c' => if_congr (hoC.eq_iff.trans Fin.ext_iff) rfl rfl
  have eCf : ∀ c, (if oC c = f then 1 else 0) = 0 := fun c => ite_eq_right (hf c)
  have eCg : ∀ c, (if oC c = g then 1 else 0) = 0 := fun c => ite_eq_right (hg c)
  have eFC : ∀ c, (if f = oC c then 1 else 0) = 0 := fun c => ite_eq_right (fun h => hf c h.symm)
  have eFF : (if f = f then 1 else 0) = 1 := ite_eq_left rfl
  have eGG : (if g = g then 1 else 0) = 1 := ite_eq_left rfl
  have eFG : (if f = g then 1 else 0) = 0 := ite_eq_right hfg
  have eGF : (if g = f then 1 else 0) = 0 := ite_eq_right (fun h => hfg h.symm)
  have fin : ∀ (t : Fin ρ.squares) (y w : Fin ρ.circles) (k : ℕ),
      ρ.ReachAvoid (.inl t) (.inr y) (.inr w) →
      (if w = y then 1 else 0) + (if w = f then 1 else 0) + (if w = g then 1 else 0) = k →
      ((ρ.index t w + k) % 2 = 1 ∨ k < ρ.index t w) →
      ∃ w : Fin ρ.circles, ρ.ReachAvoid (.inl t) (.inr y) (.inr w) ∧
        (Odd (ρ.index t w + ((if w = y then 1 else 0) + (if w = ρ.left then 1 else 0) +
            (if w = ρ.right then 1 else 0))) ∨
          (if w = y then 1 else 0) + (if w = ρ.left then 1 else 0) +
            (if w = ρ.right then 1 else 0) < ρ.index t w) := by
    intro t y w k hp hk hg'
    refine ⟨w, hp, ?_⟩
    rw [hbl, hbr, hk, Nat.odd_iff]
    exact hg'
  have hQf0 : ρ.index Q f ≠ 0 := by rw [hQf]; exact one_ne_zero
  have hQg0 : ρ.index Q g ≠ 0 := by rw [hQg]; exact one_ne_zero
  intro s y
  rcases hsurj s with hs | ⟨v, hva, hs⟩
  · rw [hs]
    by_cases hyo : ∃ c, oC c = y
    · obtain ⟨c₀, rfl⟩ := hyo
      have hc₀l := c₀.isLt
      by_cases hc₀ : c₀.val < 2
      · refine fin Q (oC c₀) (oC c₀) 1 .refl ?_ ?_
        · rw [eC, eCf, eCg]
          split_ifs <;> omega
        · left
          have := hlow c₀ hc₀
          omega
      · obtain ⟨c, hcv, hcc₀⟩ : ∃ c : Fin (seedShape l).circles,
            (c.val = 2 ∨ c.val = 3) ∧ c.val ≠ c₀.val := by
          by_cases h : c₀.val = 2
          · exact ⟨⟨3, by omega⟩, Or.inr rfl, by simp only; omega⟩
          · exact ⟨⟨2, by omega⟩, Or.inl rfl, by simp only; omega⟩
        refine fin Q (oC c₀) (oC c) 0 (reachAvoid_of_ladder l oS oC Q 1 l hl le_rfl
          (fun u hu _ => hlad u hu) c₀ c (by omega) (by omega) (by omega) (by omega)) ?_ ?_
        · rw [eC, eCf, eCg]
          split_ifs <;> omega
        · rw [hrow c (by omega), ite_eq_left hcv]
          right
          omega
    · by_cases hyf : y = f
      · have hp : ρ.ReachAvoid (.inl Q) (.inr y) (.inr f) := by
          rw [hyf]
          exact .refl
        refine fin Q y f 2 hp ?_ ?_
        · rw [ite_eq_left hyf.symm, eFF, eFG]
        · rw [hQf]
          left
          rfl
      · by_cases hyg : y = g
        · have hp : ρ.ReachAvoid (.inl Q) (.inr y) (.inr g) := by
            rw [hyg]
            exact .refl
          refine fin Q y g 2 hp ?_ ?_
          · rw [ite_eq_left hyg.symm, eGF, eGG]
          · rw [hQg]
            left
            rfl
        · refine fin Q y y 1 .refl ?_ ?_
          · rw [ite_eq_left rfl, ite_eq_right hyf, ite_eq_right hyg]
          · rw [hQo y (fun c h => hyo ⟨c, h⟩) hyf hyg]
            left
            rfl
  · rw [← hs]
    obtain ⟨hvQ, hvi⟩ := hlad v hva
    have hne : ∀ u : Fin (seedShape l).squares, u.val ≠ v.val → oS u ≠ oS v :=
      fun u hu h => hu (congrArg Fin.val (hoS h))
    have hvf : ρ.index (oS v) f = 0 := hladf v hva f hf
    have hvg : ρ.index (oS v) g = 0 := hladf v hva g hg
    by_cases hyo : ∃ c, oC c = y
    · obtain ⟨c₀, rfl⟩ := hyo
      have hc₀l := c₀.isLt
      by_cases hc₀ : c₀.val < 2
      · refine fin (oS v) (oC c₀) (oC c₀) 1 .refl ?_ ?_
        · rw [eC, eCf, eCg]
          split_ifs <;> omega
        · rw [hvi, seed_index]
          left
          split_ifs <;> omega
      · by_cases hup : c₀.val ≤ 2 * v.val + 1
        · obtain ⟨c₂, hc₂v, hp₂⟩ : ∃ c₂ : Fin (seedShape l).circles, (c₂.val = 2 ∨ c₂.val = 3) ∧
              ρ.ReachAvoid (.inl (oS v)) (.inr (oC c₀)) (.inr (oC c₂)) := by
            by_cases hv1 : v.val = 1
            · exact ⟨c₀, by omega, .refl⟩
            · exact ⟨⟨2, by omega⟩, Or.inl rfl, reachAvoid_of_ladder l oS oC (oS v) 1 (v.val - 1)
                (by omega) (by omega) (fun u hu1 hu2 => ⟨hne u (by omega), (hlad u hu1).2⟩)
                c₀ ⟨2, by omega⟩ (by omega) (by omega) (by simp only; omega)
                (by simp only; omega)⟩
          have hQc₂ : ρ.index Q (oC c₂) ≠ 0 := by
            rw [hrow c₂ (by omega), ite_eq_left hc₂v]
            exact one_ne_zero
          refine fin (oS v) (oC c₀) f 1
            (hp₂.trans (reachAvoid_of_index_ne_zero hvQ.symm hQc₂ hQf0)) ?_ ?_
          · rw [eFC, eFF, eFG]
          · rw [hvf]
            left
            rfl
        · by_cases hvl' : v.val < l
          · obtain ⟨c, hcv, hcc₀⟩ : ∃ c : Fin (seedShape l).circles,
                (c.val = 2 * v.val + 2 ∨ c.val = 2 * v.val + 3) ∧ c.val ≠ c₀.val := by
              by_cases h : c₀.val = 2 * v.val + 2
              · exact ⟨⟨2 * v.val + 3, by omega⟩, Or.inr rfl, by simp only; omega⟩
              · exact ⟨⟨2 * v.val + 2, by omega⟩, Or.inl rfl, by simp only; omega⟩
            refine fin (oS v) (oC c₀) (oC c) 0 (reachAvoid_of_ladder l oS oC (oS v) (v.val + 1) l
              (by omega) le_rfl (fun u hu1 _ => ⟨hne u (by omega), (hlad u (by omega)).2⟩)
              c₀ c (by omega) (by omega) (by omega) (by omega)) ?_ ?_
            · rw [eC, eCf, eCg]
              split_ifs <;> omega
            · rw [hvi, seed_index]
              right
              split_ifs <;> omega
          · refine fin (oS v) (oC c₀) (oC c₀) 1 .refl ?_ ?_
            · rw [eC, eCf, eCg]
              split_ifs <;> omega
            · rw [hvi, seed_index]
              left
              split_ifs <;> omega
    · by_cases hyf : y = f
      · have hp : ρ.ReachAvoid (.inl (oS v)) (.inr y) (.inr g) := by
          rw [hyf]
          exact reachAvoid_of_index_ne_zero hvQ.symm hQf0 hQg0
        refine fin (oS v) y g 1 hp ?_ ?_
        · rw [hyf, eGF, eGG]
        · rw [hvg]
          left
          rfl
      · by_cases hyg : y = g
        · have hp : ρ.ReachAvoid (.inl (oS v)) (.inr y) (.inr f) := by
            rw [hyg]
            exact reachAvoid_of_index_ne_zero hvQ.symm hQg0 hQf0
          refine fin (oS v) y f 1 hp ?_ ?_
          · rw [hyg, eFG, eFF]
          · rw [hvf]
            left
            rfl
        · refine fin (oS v) y y 1 .refl ?_ ?_
          · rw [ite_eq_left rfl, ite_eq_right hyf, ite_eq_right hyg]
          · rw [hladf v hva y (fun c h => hyo ⟨c, h⟩)]
            left
            rfl

/-- (DC) of a one-square shape whose every circle has a parity-good entry. -/
private theorem detached_of_unique_square {ρ : BipartiteShape} (Q : Fin ρ.squares) (hQ : ∀ s, s = Q)
    (h : ∀ y, (ρ.index Q y + (1 + (if y = ρ.left then 1 else 0) +
      (if y = ρ.right then 1 else 0))) % 2 = 1) : Detached ρ := by
  intro t y
  refine ⟨y, .refl, Or.inl ?_⟩
  rw [hQ t, ite_eq_left rfl, Nat.odd_iff]
  exact h y

/-- The decorations `L, R` at an old circle `c`. -/
private theorem decorations_old_boundary (l : ℕ) {ρ : BipartiteShape}
    (oC : Fin (seedShape l).circles → Fin ρ.circles) (hoC : Function.Injective oC)
    (D : Fin 4 → Fin ρ.circles) (hD2 : D 2 = oC (seedShape l).left)
    (hD3 : D 3 = oC (seedShape l).right) (c : Fin (seedShape l).circles) :
    (if D 2 = oC c then 1 else 0) = (if c.val = 0 then 1 else 0) ∧
      (if D 3 = oC c then 1 else 0) = (if c.val = 1 then 1 else 0) := by
  have hLv : ((seedShape l).left : ℕ) = 0 := rfl
  have hRv : ((seedShape l).right : ℕ) = 1 := rfl
  rw [hD2, hD3]
  constructor
  · by_cases hc : c.val = 0
    · have e : (seedShape l).left = c := Fin.ext (hLv.trans hc.symm)
      rw [e, ite_eq_left rfl, ite_eq_left hc]
    · have e : oC (seedShape l).left ≠ oC c := fun h =>
        hc ((congrArg Fin.val (hoC h)).symm.trans hLv)
      rw [ite_eq_right e, ite_eq_right hc]
  · by_cases hc : c.val = 1
    · have e : (seedShape l).right = c := Fin.ext (hRv.trans hc.symm)
      rw [e, ite_eq_left rfl, ite_eq_left hc]
    · have e : oC (seedShape l).right ≠ oC c := fun h =>
        hc ((congrArg Fin.val (hoC h)).symm.trans hRv)
      rw [ite_eq_right e, ite_eq_right hc]

/-- The decorations `x, f` (one old, one fresh) at an old circle `c` and at `f`. -/
private theorem decorations_new_boundary (l : ℕ) {ρ : BipartiteShape}
    (oC : Fin (seedShape l).circles → Fin ρ.circles) (hoC : Function.Injective oC)
    (D : Fin 4 → Fin ρ.circles) (x : Fin (seedShape l).circles) (f : Fin ρ.circles)
    (hf : ∀ c, oC c ≠ f) (hfD : (D 0 = oC x ∧ D 1 = f) ∨ (D 0 = f ∧ D 1 = oC x)) :
    (∀ c, (if D 0 = oC c then 1 else 0) + (if D 1 = oC c then 1 else 0) =
      if c = x then 1 else 0) ∧
    (if D 0 = f then 1 else 0) + (if D 1 = f then 1 else 0) = 1 := by
  constructor
  · intro c
    have hfc : f ≠ oC c := fun h => hf c h.symm
    by_cases hcx : c = x
    · have e : oC x = oC c := by rw [hcx]
      rcases hfD with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1, ite_eq_left e, ite_eq_right hfc, ite_eq_left hcx]
      · rw [h0, h1, ite_eq_right hfc, ite_eq_left e, ite_eq_left hcx]
    · have e : oC x ≠ oC c := fun h => hcx (hoC h).symm
      rcases hfD with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1, ite_eq_right e, ite_eq_right hfc, ite_eq_right hcx]
      · rw [h0, h1, ite_eq_right hfc, ite_eq_right e, ite_eq_right hcx]
  · rcases hfD with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1, ite_eq_right (hf x), ite_eq_left rfl]
    · rw [h0, h1, ite_eq_right (hf x), ite_eq_left rfl]

/-- (DC) for the terms with a fresh sample (`F1`): the cap is the fresh square. -/
private theorem detached_of_fresh_square (l : ℕ) {ρ : BipartiteShape}
    (oS : Fin (seedShape l).squares → Fin ρ.squares)
    (oC : Fin (seedShape l).circles → Fin ρ.circles) (hoS : Function.Injective oS)
    (hoC : Function.Injective oC) (Q : Fin ρ.squares) (r : Fin ρ.circles → ℕ)
    (D : Fin 4 → Fin ρ.circles) (b : Fin 4 → Bool)
    (hrowQ : ∀ w, ρ.index Q w = linIndex 4 r D b w) (hv : LinValid 4 r D b)
    (hD2 : D 2 = oC (seedShape l).left) (hD3 : D 3 = oC (seedShape l).right)
    (hl : ρ.left = D 0) (hr : ρ.right = D 1) (hr0 : ∀ w, r w = 0)
    (hQn : ∀ u, oS u ≠ Q) (hsurj : ∀ s, s = Q ∨ ∃ u, oS u = s)
    (hint : ∀ u c, ρ.index (oS u) (oC c) = (seedShape l).index u c)
    (hintf : ∀ u w, (∀ c, oC c ≠ w) → ρ.index (oS u) w = 0)
    (x : Fin (seedShape l).circles) (f : Fin ρ.circles) (hf : ∀ c, oC c ≠ f)
    (hfr : ∀ w, (∀ c, oC c ≠ w) → w = f)
    (hfD : (D 0 = oC x ∧ D 1 = f) ∨ (D 0 = f ∧ D 1 = oC x)) : Detached ρ := by
  obtain ⟨kc01, kf01⟩ := decorations_new_boundary l oC hoC D x f hf hfD
  have kf2 : (if D 2 = f then 1 else 0) = 0 := by rw [hD2, ite_eq_right (hf _)]
  have kf3 : (if D 3 = f then 1 else 0) = 0 := by rw [hD3, ite_eq_right (hf _)]
  refine detached_of_cap l 0 (Nat.zero_le l) oS oC hoS hoC Q f x
    (fun u _ => ⟨hQn u, hint u⟩) (fun u _ => hintf u)
    (fun s => (hsurj s).imp id (fun ⟨u, hu⟩ => ⟨u, Nat.zero_le _, hu⟩)) hf ?_
    (fun w hw hwf => absurd (hfr w hw) hwf) (fun c hc => absurd hc (by omega)) (by omega) ?_ ?_
  · obtain ⟨low, -, h⟩ := exists_row_add_two_mul_eq hrowQ hv f
    have e0 := hr0 f
    omega
  · rcases hfD with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨hl.trans h0, hr.trans h1⟩
    · exact Or.inr ⟨hl.trans h0, hr.trans h1⟩
  · intro c _
    obtain ⟨low, -, h⟩ := exists_row_add_two_mul_eq hrowQ hv (oC c)
    refine ⟨low, ?_⟩
    have e1 := kc01 c
    obtain ⟨e2, e3⟩ := decorations_old_boundary l oC hoC D hD2 hD3 c
    have e0 := hr0 (oC c)
    have e4 : (if c.val = 2 * 0 ∨ c.val = 2 * 0 + 1 then 1 else 0) =
        (if c.val = 0 then 1 else 0) + (if c.val = 1 then 1 else 0) := by
      split_ifs <;> omega
    omega

/-- (DC) for the root terms with one fresh boundary circle (`F3`): the cap is the root, whose
old boundary edges are both lowered. -/
private theorem detached_of_root_one_fresh (l : ℕ) {ρ : BipartiteShape}
    (oS : Fin (seedShape l).squares → Fin ρ.squares)
    (oC : Fin (seedShape l).circles → Fin ρ.circles) (hoS : Function.Injective oS)
    (hoC : Function.Injective oC) (r : Fin ρ.circles → ℕ) (D : Fin 4 → Fin ρ.circles)
    (b : Fin 4 → Bool) (t : Fin (seedShape l).squares) (ht : t.val = 0)
    (hrowQ : ∀ w, ρ.index (oS t) w = linIndex 4 r D b w) (hv : LinValid 4 r D b)
    (hD2 : D 2 = oC (seedShape l).left) (hD3 : D 3 = oC (seedShape l).right)
    (hl : ρ.left = D 0) (hr : ρ.right = D 1)
    (hrt : ∀ c, r (oC c) = (seedShape l).index t c) (hrf : ∀ w, (∀ c, oC c ≠ w) → r w = 0)
    (hsurj : ∀ s, ∃ u, oS u = s)
    (hint : ∀ u, u ≠ t → ∀ c, ρ.index (oS u) (oC c) = (seedShape l).index u c)
    (hintf : ∀ u, u ≠ t → ∀ w, (∀ c, oC c ≠ w) → ρ.index (oS u) w = 0)
    (x : Fin (seedShape l).circles) (f : Fin ρ.circles) (hf : ∀ c, oC c ≠ f)
    (hfr : ∀ w, (∀ c, oC c ≠ w) → w = f)
    (hfD : (D 0 = oC x ∧ D 1 = f) ∨ (D 0 = f ∧ D 1 = oC x))
    (hxL : x ≠ (seedShape l).left) (hxR : x ≠ (seedShape l).right)
    (hL0 : ρ.index (oS t) (oC (seedShape l).left) = 0)
    (hR0 : ρ.index (oS t) (oC (seedShape l).right) = 0) : Detached ρ := by
  have hsq := seed_squares l
  have hci := seed_circles l
  have hLv : ((seedShape l).left : ℕ) = 0 := rfl
  have hRv : ((seedShape l).right : ℕ) = 1 := rfl
  have hxL' : x.val ≠ 0 := fun h => hxL (Fin.ext h)
  have hxR' : x.val ≠ 1 := fun h => hxR (Fin.ext h)
  obtain ⟨kc01, kf01⟩ := decorations_new_boundary l oC hoC D x f hf hfD
  have kf2 : (if D 2 = f then 1 else 0) = 0 := by rw [hD2, ite_eq_right (hf _)]
  have kf3 : (if D 3 = f then 1 else 0) = 0 := by rw [hD3, ite_eq_right (hf _)]
  have hbd : (ρ.left = oC x ∧ ρ.right = f) ∨ (ρ.left = f ∧ ρ.right = oC x) := by
    rcases hfD with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨hl.trans h0, hr.trans h1⟩
    · exact Or.inr ⟨hl.trans h0, hr.trans h1⟩
  have hQf : ρ.index (oS t) f = 1 := by
    obtain ⟨low, -, h⟩ := exists_row_add_two_mul_eq hrowQ hv f
    have e0 := hrf f hf
    omega
  have hQc : ∀ c, ∃ low, ρ.index (oS t) (oC c) + 2 * low = (seedShape l).index t c +
      ((if c = x then 1 else 0) + (if c.val = 0 then 1 else 0) + (if c.val = 1 then 1 else 0)) := by
    intro c
    obtain ⟨low, -, h⟩ := exists_row_add_two_mul_eq hrowQ hv (oC c)
    refine ⟨low, ?_⟩
    have e1 := kc01 c
    obtain ⟨e2, e3⟩ := decorations_old_boundary l oC hoC D hD2 hD3 c
    have e0 := hrt c
    omega
  by_cases hl0 : l = 0
  · -- one square
    subst hl0
    refine detached_of_unique_square (oS t) (fun s => ?_) (fun y => ?_)
    · obtain ⟨u, rfl⟩ := hsurj s
      exact congrArg oS (Fin.ext (by have := u.isLt; have := t.isLt; omega))
    · by_cases hyo : ∃ c, oC c = y
      · obtain ⟨c, rfl⟩ := hyo
        have e1 : (if oC c = ρ.left then 1 else 0) + (if oC c = ρ.right then 1 else 0) =
            if c.val = x.val then 1 else 0 := by
          have hcf : oC c ≠ f := hf c
          by_cases hcx : c = x
          · have e : oC c = oC x := by rw [hcx]
            have hv' : c.val = x.val := by rw [hcx]
            rcases hbd with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2, ite_eq_left e, ite_eq_right hcf, ite_eq_left hv']
            · rw [h1, h2, ite_eq_right hcf, ite_eq_left e, ite_eq_left hv']
          · have e : oC c ≠ oC x := fun h => hcx (hoC h)
            have hv' : c.val ≠ x.val := fun h => hcx (Fin.ext h)
            rcases hbd with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2, ite_eq_right e, ite_eq_right hcf, ite_eq_right hv']
            · rw [h1, h2, ite_eq_right hcf, ite_eq_right e, ite_eq_right hv']
        obtain ⟨low, h⟩ := hQc c
        rw [if_congr Fin.ext_iff rfl rfl] at h
        have hidx := seed_index 0 t c
        rw [show 1 + (if oC c = ρ.left then 1 else 0) + (if oC c = ρ.right then 1 else 0) =
          1 + (if c.val = x.val then 1 else 0) by omega]
        split_ifs at h hidx ⊢ <;> omega
      · have hyf := hfr y (fun c h => hyo ⟨c, h⟩)
        subst hyf
        rw [hQf]
        rcases hbd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, ite_eq_right (fun h => hf x h.symm), ite_eq_left rfl]
        · rw [h1, h2, ite_eq_left rfl, ite_eq_right (fun h => hf x h.symm)]
  · -- a stem from level one, capped by the root
    have hne : ∀ u, u ≠ t ↔ 1 ≤ u.val := fun u =>
      ⟨fun h => by by_contra h'; exact h (Fin.ext (by omega)), fun h h' => by rw [h'] at h; omega⟩
    refine detached_of_cap l 1 (by omega) oS oC hoS hoC (oS t) f x
      (fun u hu => ⟨fun h => (hne u).mpr hu (hoS h), hint u ((hne u).mpr hu)⟩)
      (fun u hu => hintf u ((hne u).mpr hu)) (fun s => ?_) hf hQf
      (fun w hw hwf => absurd (hfr w hw) hwf) (fun c hc => ?_) (by omega) hbd (fun c hc => ?_)
    · obtain ⟨u, rfl⟩ := hsurj s
      by_cases hu : u = t
      · exact Or.inl (by rw [hu])
      · exact Or.inr ⟨u, (hne u).mp hu, rfl⟩
    · by_cases hc0 : c.val = 0
      · rw [show c = (seedShape l).left from Fin.ext hc0]
        exact hL0
      · rw [show c = (seedShape l).right from Fin.ext (by rw [hRv]; omega)]
        exact hR0
    · obtain ⟨low, h⟩ := hQc c
      have hidx := seed_index l t c
      refine ⟨low, ?_⟩
      split_ifs at h hidx ⊢ <;> omega

/-- (DC) for the root terms with two fresh boundary circles (`F2`). -/
private theorem detached_of_root_two_fresh (l : ℕ) {ρ : BipartiteShape}
    (oS : Fin (seedShape l).squares → Fin ρ.squares)
    (oC : Fin (seedShape l).circles → Fin ρ.circles) (hoS : Function.Injective oS)
    (hoC : Function.Injective oC) (r : Fin ρ.circles → ℕ) (D : Fin 4 → Fin ρ.circles)
    (b : Fin 4 → Bool) (t : Fin (seedShape l).squares) (ht : t.val = 0)
    (hrowQ : ∀ w, ρ.index (oS t) w = linIndex 4 r D b w) (hv : LinValid 4 r D b)
    (hD2 : D 2 = oC (seedShape l).left) (hD3 : D 3 = oC (seedShape l).right)
    (hl : ρ.left = D 0) (hr : ρ.right = D 1)
    (hrt : ∀ c, r (oC c) = (seedShape l).index t c) (hrf : ∀ w, (∀ c, oC c ≠ w) → r w = 0)
    (hsurj : ∀ s, ∃ u, oS u = s)
    (hint : ∀ u, u ≠ t → ∀ c, ρ.index (oS u) (oC c) = (seedShape l).index u c)
    (hintf : ∀ u, u ≠ t → ∀ w, (∀ c, oC c ≠ w) → ρ.index (oS u) w = 0)
    (hf0 : ∀ c, oC c ≠ D 0) (hf1 : ∀ c, oC c ≠ D 1) (hLR : D 0 ≠ D 1)
    (hfr : ∀ w, (∀ c, oC c ≠ w) → w = D 0 ∨ w = D 1) : Detached ρ := by
  have hsq := seed_squares l
  have hci := seed_circles l
  have hQ0 : ρ.index (oS t) (D 0) = 1 := by
    obtain ⟨low, -, h⟩ := exists_row_add_two_mul_eq hrowQ hv (D 0)
    have e0 := hrf (D 0) hf0
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hLR), hD2, ite_eq_right (hf0 _), hD3,
      ite_eq_right (hf0 _)] at h
    omega
  have hQ1 : ρ.index (oS t) (D 1) = 1 := by
    obtain ⟨low, -, h⟩ := exists_row_add_two_mul_eq hrowQ hv (D 1)
    have e0 := hrf (D 1) hf1
    rw [ite_eq_right hLR, ite_eq_left rfl, hD2, ite_eq_right (hf1 _), hD3,
      ite_eq_right (hf1 _)] at h
    omega
  have hQc : ∀ c, ∃ low, low ≤ (if c.val = 0 then 1 else 0) + (if c.val = 1 then 1 else 0) ∧
      ρ.index (oS t) (oC c) + 2 * low = (seedShape l).index t c +
        ((if c.val = 0 then 1 else 0) + (if c.val = 1 then 1 else 0)) := by
    intro c
    obtain ⟨low, hlow, h⟩ := exists_row_add_two_mul_eq hrowQ hv (oC c)
    have e0 : (if D 0 = oC c then 1 else 0) = 0 := ite_eq_right (fun h => hf0 c h.symm)
    have e1 : (if D 1 = oC c then 1 else 0) = 0 := ite_eq_right (fun h => hf1 c h.symm)
    obtain ⟨e2, e3⟩ := decorations_old_boundary l oC hoC D hD2 hD3 c
    have e4 := hrt c
    refine ⟨low, ?_, ?_⟩ <;> omega
  by_cases hl0 : l = 0
  · subst hl0
    refine detached_of_unique_square (oS t) (fun s => ?_) (fun y => ?_)
    · obtain ⟨u, rfl⟩ := hsurj s
      exact congrArg oS (Fin.ext (by have := u.isLt; have := t.isLt; omega))
    · rw [hl, hr]
      by_cases hyo : ∃ c, oC c = y
      · obtain ⟨c, rfl⟩ := hyo
        obtain ⟨low, hlow, h⟩ := hQc c
        have hidx := seed_index 0 t c
        rw [ite_eq_right (hf0 c), ite_eq_right (hf1 c)]
        split_ifs at h hlow hidx <;> omega
      · rcases hfr y (fun c h => hyo ⟨c, h⟩) with rfl | rfl
        · rw [hQ0, ite_eq_left rfl, ite_eq_right hLR]
        · rw [hQ1, ite_eq_right (Ne.symm hLR), ite_eq_left rfl]
  · have hne : ∀ u, u ≠ t ↔ 1 ≤ u.val := fun u =>
      ⟨fun h => by by_contra h'; exact h (Fin.ext (by omega)), fun h h' => by rw [h'] at h; omega⟩
    refine detached_of_root l (by omega) oS oC hoS hoC (oS t) (D 0) (D 1)
      (fun u hu => ⟨fun h => (hne u).mpr hu (hoS h), hint u ((hne u).mpr hu)⟩)
      (fun u hu => hintf u ((hne u).mpr hu)) (fun s => ?_) hf0 hf1 hLR hQ0 hQ1
      (fun w hw hw0 hw1 => ((hfr w hw).elim hw0 hw1).elim) (fun c hc => ?_) hl hr (fun c hc => ?_)
    · obtain ⟨u, rfl⟩ := hsurj s
      by_cases hu : u = t
      · exact Or.inl (by rw [hu])
      · exact Or.inr ⟨u, (hne u).mp hu, rfl⟩
    · obtain ⟨low, hlow, h⟩ := hQc c
      have hidx := seed_index l t c
      split_ifs at h hlow hidx <;> omega
    · obtain ⟨low, hlow, h⟩ := hQc c
      have hidx := seed_index l t c
      split_ifs at h hlow hidx ⊢ <;> omega

/-- If a boundary circle of `g_l` meets no square other than `t`, then `t` is the root `0`. -/
private theorem seed_root_of_index_eq_zero (l : ℕ) (t : Fin (seedShape l).squares)
    (c : Fin (seedShape l).circles) (hc : c.val < 2)
    (h : ∀ u : Fin (seedShape l).squares, u ≠ t → (seedShape l).index u c = 0) : t.val = 0 := by
  by_contra ht
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin (seedShape l).squares, u₀.val = 0 :=
    ⟨⟨0, Nat.zero_lt_of_lt t.isLt⟩, rfl⟩
  have h0 := h u₀ (fun e => ht (by rw [← e]; exact hu₀))
  rw [seed_index] at h0
  split_ifs at h0 <;> omega

/-- A term `(t, ∅, ∅)` of `g_l` with a removed circle decorates the root. -/
private theorem seed_root_of_removedCircles_eq_one (l : ℕ) (t : Fin (seedShape l).squares)
    (b : Fin 4 → Bool) (hrc : removedCircles (seedShape l) (some t, none, none) b = 1) :
    t.val = 0 := by
  have hσ := seed_admissible l
  obtain ⟨w, hw⟩ : ∃ w, w ∉ (termRaw (seedShape l) (some t, none, none) b).keptCircles := by
    by_contra hall
    have hu : (termRaw (seedShape l) (some t, none, none) b).keptCircles = Finset.univ :=
      Finset.eq_univ_of_forall (fun w => by
        by_contra hw
        exact hall ⟨w, hw⟩)
    unfold removedCircles at hrc
    rw [hu, Finset.card_univ, Fintype.card_fin, Nat.sub_self] at hrc
    exact absurd hrc zero_ne_one
  have hiso := ((notMem_keptCircles_iff _ w).mp hw).1
  by_cases h2 : w = (decorated (seedShape l) (some t, none, none)).dec 2
  · subst h2
    have hLv : ((seedShape l).left : ℕ) = 0 := rfl
    exact seed_root_of_index_eq_zero l t (seedShape l).left (by omega) (fun u hu =>
      (termRaw_index_of_ne (seedShape l) (some t, none, none) b u _ hu).symm.trans (hiso u))
  by_cases h3 : w = (decorated (seedShape l) (some t, none, none)).dec 3
  · subst h3
    have hRv : ((seedShape l).right : ℕ) = 1 := rfl
    exact seed_root_of_index_eq_zero l t (seedShape l).right (by omega) (fun u hu =>
      (termRaw_index_of_ne (seedShape l) (some t, none, none) b u _ hu).symm.trans (hiso u))
  exact absurd (mem_keptCircles_termRaw_of_ne _ hσ _ b w h2 h3) hw

/-- (DC) of the raw shape of every first-order term of `g_l`. -/
private theorem detached_termRaw (l : ℕ) (π : Pattern (seedShape l)) (b : Fin 4 → Bool)
    (hv : TermValid (seedShape l) π b)
    (hnd : (decorated (seedShape l) π).shape.left ≠ (decorated (seedShape l) π).shape.right)
    (he : effTwice (seedShape l) π b = -1) : Detached (termRaw (seedShape l) π b) := by
  have hLv : ((seedShape l).left : ℕ) = 0 := rfl
  rcases pattern_cases_of_effTwice_eq_neg_one _ (seed_admissible l) (seed_twiceExponent l) π b
      hv he with hF1 | ⟨t, rfl, hrc⟩ | ⟨t, x, rfl | rfl, hrc⟩ | ⟨t, x, y, rfl, hrs, hrc⟩
  · -- a fresh square, which caps the stem
    obtain ⟨x, rfl | rfl⟩ := hF1 <;>
    exact detached_of_fresh_square l (fun u => u.succ) (fun c => c.succ) (Fin.succ_injective _)
      (Fin.succ_injective _) _ _ _ b (termRaw_index_of_eq _ _ b rfl) hv rfl rfl rfl rfl
      (fun w => by cases w using Fin.cases <;> rfl) (fun u => Fin.succ_ne_zero u)
      (fun s => by
        cases s using Fin.cases with
        | zero => exact Or.inl rfl
        | succ u => exact Or.inr ⟨u, rfl⟩)
      (fun u c => rfl)
      (fun u w hw => by
        cases w using Fin.cases with
        | zero => rfl
        | succ c => exact absurd rfl (hw c))
      x (0 : Fin ((seedShape l).circles + 1)) (fun c => Fin.succ_ne_zero c)
      (fun w hw => by
        cases w using Fin.cases with
        | zero => rfl
        | succ c => exact absurd rfl (hw c))
      (by first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩)
  · -- two fresh boundary circles, at the root
    refine detached_of_root_two_fresh l (ρ := termRaw (seedShape l) (some t, none, none) b)
      (fun u => u) (fun c => c.succ.succ) (fun _ _ h => h)
      (fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h))
      ((decorated (seedShape l) (some t, none, none)).shape.index
        (decorated (seedShape l) (some t, none, none)).sq)
      (decorated (seedShape l) (some t, none, none)).dec b t
      (seed_root_of_removedCircles_eq_one l t b hrc) (termRaw_index_of_eq _ _ b rfl) hv
      rfl rfl rfl rfl (fun c => rfl)
      (fun w hw => addCircle_addCircle_index_eq_zero_of_forall_succ_succ_ne _ t w hw)
      (fun s => ⟨s, rfl⟩)
      (fun u hu c => termRaw_index_of_ne (seedShape l) (some t, none, none) b u _ hu)
      (fun u hu w hw => (termRaw_index_of_ne (seedShape l) (some t, none, none) b u w hu).trans
        (addCircle_addCircle_index_eq_zero_of_forall_succ_succ_ne _ u w hw))
      (fun c => Fin.succ_ne_zero _) ?_ ?_ ?_
    · intro c h
      exact Fin.succ_ne_zero c (Fin.succ_injective _ (h.trans
        (rfl : (decorated (seedShape l) (some t, none, none)).dec 1 =
          Fin.succ (0 : Fin ((seedShape l).circles + 1)))))
    · intro h
      change (0 : Fin ((seedShape l).circles + 1 + 1)) = 1 at h
      have h' := congrArg Fin.val h
      simp at h'
    · intro w hw
      cases w using Fin.cases with
      | zero => exact Or.inl rfl
      | succ w =>
        cases w using Fin.cases with
        | zero => exact Or.inr rfl
        | succ c => exact absurd rfl (hw c)
  · -- one fresh boundary circle, at the root, which removes both old boundary circles
    obtain ⟨-, ⟨hiL, hLl, -⟩, ⟨hiR, hRl, -⟩⟩ :=
      (removedCircles_eq_two_iff _ (seed_admissible l) (some t, some x, none) b).mp hrc
    have ht : t.val = 0 := seed_root_of_index_eq_zero l t (seedShape l).left (by omega)
      fun u hu => (termRaw_index_of_ne _ (some t, some x, none) b u _ hu).symm.trans (hiL u)
    refine detached_of_root_one_fresh l (ρ := termRaw (seedShape l) (some t, some x, none) b)
      (fun u => u) (fun c => c.succ) (fun _ _ h => h) (Fin.succ_injective _)
      ((decorated (seedShape l) (some t, some x, none)).shape.index
        (decorated (seedShape l) (some t, some x, none)).sq)
      (decorated (seedShape l) (some t, some x, none)).dec b t ht
      (termRaw_index_of_eq _ _ b rfl) hv rfl rfl rfl rfl (fun c => rfl)
      (fun w hw => addCircle_index_eq_zero_of_forall_succ_ne _ t w hw) (fun s => ⟨s, rfl⟩)
      (fun u hu c => termRaw_index_of_ne (seedShape l) (some t, some x, none) b u _ hu)
      (fun u hu w hw => (termRaw_index_of_ne (seedShape l) (some t, some x, none) b u w hu).trans
        (addCircle_index_eq_zero_of_forall_succ_ne _ u w hw))
      x (0 : Fin ((seedShape l).circles + 1)) (fun c => Fin.succ_ne_zero c) ?_
      (Or.inl ⟨rfl, rfl⟩) (fun h => hLl (congrArg Fin.succ h.symm))
      (fun h => hRl (congrArg Fin.succ h.symm)) (hiL t) (hiR t)
    intro w hw
    cases w using Fin.cases with
    | zero => rfl
    | succ c => exact absurd rfl (hw c)
  · obtain ⟨-, ⟨hiL, -, hLr⟩, ⟨hiR, -, hRr⟩⟩ :=
      (removedCircles_eq_two_iff _ (seed_admissible l) (some t, none, some x) b).mp hrc
    have ht : t.val = 0 := seed_root_of_index_eq_zero l t (seedShape l).left (by omega)
      fun u hu => (termRaw_index_of_ne _ (some t, none, some x) b u _ hu).symm.trans (hiL u)
    refine detached_of_root_one_fresh l (ρ := termRaw (seedShape l) (some t, none, some x) b)
      (fun u => u) (fun c => c.succ) (fun _ _ h => h) (Fin.succ_injective _)
      ((decorated (seedShape l) (some t, none, some x)).shape.index
        (decorated (seedShape l) (some t, none, some x)).sq)
      (decorated (seedShape l) (some t, none, some x)).dec b t ht
      (termRaw_index_of_eq _ _ b rfl) hv rfl rfl rfl rfl (fun c => rfl)
      (fun w hw => addCircle_index_eq_zero_of_forall_succ_ne _ t w hw) (fun s => ⟨s, rfl⟩)
      (fun u hu c => termRaw_index_of_ne (seedShape l) (some t, none, some x) b u _ hu)
      (fun u hu w hw => (termRaw_index_of_ne (seedShape l) (some t, none, some x) b u w hu).trans
        (addCircle_index_eq_zero_of_forall_succ_ne _ u w hw))
      x (0 : Fin ((seedShape l).circles + 1)) (fun c => Fin.succ_ne_zero c) ?_
      (Or.inr ⟨rfl, rfl⟩) (fun h => hLr (congrArg Fin.succ h.symm))
      (fun h => hRr (congrArg Fin.succ h.symm)) (hiL t) (hiR t)
    intro w hw
    cases w using Fin.cases with
    | zero => rfl
    | succ c => exact absurd rfl (hw c)
  · exact absurd (seed_removedCircles_eq_two l t x y b hv hnd hrs) (by omega)

/-- **(DC) for every first-order term of the seed.** For every square `t` and circle `x` of
`τ_j`, some circle `w` reachable from `x` avoiding `t` keeps an edge at `t` in every
linearization: with `k` the number of decorations `x, L, R` at `w`, `index t w + k` is odd or
`k < index t w`. -/
theorem seedFirst_detach (l : ℕ) {j : Pattern (seedShape l) × (Fin 4 → Bool)}
    (hj : j ∈ seedFirst l) :
    ∀ (t : Fin (termFramed (seedShape l) j).toShape.squares)
      (x : Fin (termFramed (seedShape l) j).toShape.circles),
      ∃ w : Fin (termFramed (seedShape l) j).toShape.circles,
        (termFramed (seedShape l) j).toShape.ReachAvoid (.inl t) (.inr x) (.inr w) ∧
          (Odd ((termFramed (seedShape l) j).toShape.index t w + ((if w = x then 1 else 0) +
              (if w = (termFramed (seedShape l) j).toShape.left then 1 else 0) +
              (if w = (termFramed (seedShape l) j).toShape.right then 1 else 0))) ∨
            (if w = x then 1 else 0) +
                (if w = (termFramed (seedShape l) j).toShape.left then 1 else 0) +
                (if w = (termFramed (seedShape l) j).toShape.right then 1 else 0) <
              (termFramed (seedShape l) j).toShape.index t w) := by
  obtain ⟨-, hv, hnd, he⟩ := Finset.mem_filter.mp hj
  exact (termFramedEmbedding _ j.1 j.2 hnd).detached (detached_termRaw l j.1 j.2 hv hnd he)

/-! ### (Ci) of the first-order terms -/

/-- The ladder partner, in coordinates: a circle with index one at a square, other than the
boundary, shares another square with the other circle of its pair. -/
private theorem ladder_partner_nat (l u c : ℕ) (hu : u < l + 1) (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (h : (if u < l then (if 2 * u ≤ c ∧ c < 2 * u + 4 then 1 else 0)
      else if c = 2 * l ∨ c = 2 * l + 1 then 1 else if c = 2 * l + 2 then 2 else 0) = 1) :
    ∃ u' w : ℕ, u' < l + 1 ∧ w < 2 * l + 3 ∧ u' ≠ u ∧ w ≠ 0 ∧ w ≠ 1 ∧ w ≠ c ∧
      (if u' < l then (if 2 * u' ≤ c ∧ c < 2 * u' + 4 then 1 else 0)
        else if c = 2 * l ∨ c = 2 * l + 1 then 1 else if c = 2 * l + 2 then 2 else 0) ≠ 0 ∧
      (if u' < l then (if 2 * u' ≤ w ∧ w < 2 * u' + 4 then 1 else 0)
        else if w = 2 * l ∨ w = 2 * l + 1 then 1 else if w = 2 * l + 2 then 2 else 0) ≠ 0 ∧
      (if u < l then (if 2 * u ≤ w ∧ w < 2 * u + 4 then 1 else 0)
        else if w = 2 * l ∨ w = 2 * l + 1 then 1 else if w = 2 * l + 2 then 2 else 0) ≠ 0 := by
  by_cases hup : 2 * u + 2 ≤ c
  · by_cases hpar : c % 2 = 0
    · refine ⟨u + 1, c + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        split_ifs at h ⊢ <;> omega
    · refine ⟨u + 1, c - 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        split_ifs at h ⊢ <;> omega
  · by_cases hpar : c % 2 = 0
    · refine ⟨u - 1, c + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        split_ifs at h ⊢ <;> omega
    · refine ⟨u - 1, c - 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        split_ifs at h ⊢ <;> omega

/-- Every index-one edge of `g_l` off the boundary has a ladder partner. -/
private theorem seed_partner (l : ℕ) (u : Fin (seedShape l).squares)
    (c : Fin (seedShape l).circles) (h : (seedShape l).index u c = 1)
    (hL : c ≠ (seedShape l).left) (hR : c ≠ (seedShape l).right) :
    ∃ u', u' ≠ u ∧ ∃ w, w ≠ (seedShape l).left ∧ w ≠ (seedShape l).right ∧ w ≠ c ∧
      (seedShape l).index u' c ≠ 0 ∧ (seedShape l).index u' w ≠ 0 ∧
        (seedShape l).index u w ≠ 0 := by
  have hsq := seed_squares l
  have hci := seed_circles l
  have hu : u.val < l + 1 := hsq ▸ u.isLt
  have hc0 : c.val ≠ 0 := fun e => hL (Fin.ext e)
  have hc1 : c.val ≠ 1 := fun e => hR (Fin.ext e)
  rw [seed_index] at h
  obtain ⟨u', w, hu', hw, hne, hw0, hw1, hwc, h1, h2, h3⟩ :=
    ladder_partner_nat l u.val c.val hu hc0 hc1 h
  refine ⟨⟨u', by omega⟩, fun e => hne (congrArg Fin.val e), ⟨w, by omega⟩,
    fun e => hw0 (congrArg Fin.val e), fun e => hw1 (congrArg Fin.val e),
    fun e => hwc (congrArg Fin.val e), ?_, ?_, ?_⟩
  · rw [seed_index]; exact h1
  · rw [seed_index]; exact h2
  · rw [seed_index]; exact h3

/-- Local (Ci) implies (Ci), in parity form. -/
private theorem ci_of_localCi (τ : BipartiteShape) (h : LocalCi τ) :
    ∀ (s : Fin τ.squares) (x : Fin τ.circles),
      ¬τ.ReachAvoid (.inl s) (.inr x) (.inr τ.left) →
      ¬τ.ReachAvoid (.inl s) (.inr x) (.inr τ.right) →
      ∃ w : Fin τ.circles, τ.ReachAvoid (.inl s) (.inr x) (.inr w) ∧
        (Odd (τ.index s w + if w = x then 1 else 0) ∨ (if w = x then 1 else 0) < τ.index s w) := by
  intro s x hxL hxR
  by_cases h1 : τ.index s x = 1
  · rcases h s x h1 with hx | hx | ⟨s', hs', w, h1', h2', h3'⟩
    · subst hx
      exact absurd Relation.ReflTransGen.refl hxL
    · subst hx
      exact absurd Relation.ReflTransGen.refl hxR
    · have hpath : τ.ReachAvoid (.inl s) (.inr x) (.inr w) :=
        reachAvoid_of_index_ne_zero hs' h1' h2'
      rcases h3' with e | e | ⟨e1, e2⟩
      · subst e
        exact absurd hpath hxL
      · subst e
        exact absurd hpath hxR
      · refine ⟨w, hpath, Or.inr ?_⟩
        rw [ite_eq_right e1]
        exact Nat.pos_of_ne_zero e2
  · refine ⟨x, Relation.ReflTransGen.refl, ?_⟩
    rw [ite_eq_left rfl]
    rcases Nat.lt_or_ge 1 (τ.index s x) with h2 | h2
    · exact Or.inr h2
    · left
      have h0 : τ.index s x = 0 := by omega
      rw [h0]
      exact ⟨0, rfl⟩

/-- **Local (Ci) of a term.** `ρ` is a term of the pattern expansion of `σ`: the old vertices
`oS, oC`, the decorated square `q` (fresh, or the old square `t`), its linearized row, and
the decorations `D` (the new boundary, then `L, R`). If `σ` hangs its boundary on one square
by single edges and every other index-one edge has a ladder partner, and some boundary circle
of `ρ` is fresh, then `ρ` satisfies local (Ci). -/
private theorem localCi_of_term {σ ρ : BipartiteShape} (s₀ : Fin σ.squares)
    (hLR : σ.left ≠ σ.right) (hs₀L : σ.index s₀ σ.left = 1) (hs₀R : σ.index s₀ σ.right = 1)
    (h0u : ∀ u, u ≠ s₀ → σ.index u σ.left = 0 ∧ σ.index u σ.right = 0)
    (hP : ∀ u c, σ.index u c = 1 → c ≠ σ.left → c ≠ σ.right → ∃ u', u' ≠ u ∧ ∃ w,
      w ≠ σ.left ∧ w ≠ σ.right ∧ w ≠ c ∧ σ.index u' c ≠ 0 ∧ σ.index u' w ≠ 0 ∧
        σ.index u w ≠ 0)
    (oS : Fin σ.squares → Fin ρ.squares) (oC : Fin σ.circles → Fin ρ.circles)
    (hoS : Function.Injective oS) (hoC : Function.Injective oC) (q : Fin ρ.squares)
    (hsurj : ∀ s, s ≠ q → ∃ u, oS u = s)
    (hold : ∀ u c, oS u ≠ q → ρ.index (oS u) (oC c) = σ.index u c)
    (r : Fin ρ.circles → ℕ) (D : Fin 4 → Fin ρ.circles) (b : Fin 4 → Bool)
    (hrow : ∀ w, ρ.index q w = linIndex 4 r D b w) (hv : LinValid 4 r D b)
    (hD2 : D 2 = oC σ.left) (hD3 : D 3 = oC σ.right)
    (hl : ρ.left = D 0) (hr : ρ.right = D 1) (hD01 : D 0 ≠ D 1)
    (hrf : ∀ w, (∀ c, oC c ≠ w) → r w = 0)
    (hfb : ∀ w, (∀ c, oC c ≠ w) → w = D 0 ∨ w = D 1)
    (f : Fin ρ.circles) (hf : ∀ c, oC c ≠ f)
    (hq : ((∀ u, oS u ≠ q) ∧ ∀ c, r (oC c) = 0) ∨
      ∃ t, oS t = q ∧ ∀ c, r (oC c) = σ.index t c) : LocalCi ρ := by
  -- the linearized row: index + 2·(lowerings) = initial + (decorations)
  have hF := exists_row_add_two_mul_eq hrow hv
  -- an old circle off the new boundary carries at most the decorations `L, R`
  have kold : ∀ c, D 0 ≠ oC c → D 1 ≠ oC c → ∃ low : ℕ,
      low ≤ (if c = σ.left then 1 else 0) + (if c = σ.right then 1 else 0) ∧
      ρ.index q (oC c) + 2 * low =
        r (oC c) + ((if c = σ.left then 1 else 0) + (if c = σ.right then 1 else 0)) := by
    intro c h0 h1
    obtain ⟨low, hlow, h⟩ := hF (oC c)
    have e2 : (if D 2 = oC c then 1 else 0) = if c = σ.left then 1 else 0 := by
      rw [hD2]
      exact if_congr (hoC.eq_iff.trans eq_comm) rfl rfl
    have e3 : (if D 3 = oC c then 1 else 0) = if c = σ.right then 1 else 0 := by
      rw [hD3]
      exact if_congr (hoC.eq_iff.trans eq_comm) rfl rfl
    rw [ite_eq_right h0, ite_eq_right h1, e2, e3] at hlow h
    exact ⟨low, by omega, by omega⟩
  -- the fresh boundary circle has index one at `q`
  have hqf : ρ.index q f = 1 := by
    obtain ⟨low, -, h⟩ := hF f
    have e2 : (if D 2 = f then 1 else 0) = 0 := by rw [hD2]; exact ite_eq_right (hf _)
    have e3 : (if D 3 = f then 1 else 0) = 0 := by rw [hD3]; exact ite_eq_right (hf _)
    have e01 : (if D 0 = f then 1 else 0) + (if D 1 = f then 1 else 0) = 1 := by
      rcases hfb f hf with e | e
      · rw [ite_eq_left e.symm, ite_eq_right (fun h' => hD01 (e.symm.trans h'.symm))]
      · rw [ite_eq_right (fun h' => hD01 (h'.trans e)), ite_eq_left e.symm]
    have e4 := hrf f hf
    omega
  have hfbd : f = ρ.left ∨ f = ρ.right := by rw [hl, hr]; exact hfb f hf
  intro s c hsc
  by_cases hc0 : c = D 0
  · exact Or.inl (hc0.trans hl.symm)
  by_cases hc1 : c = D 1
  · exact Or.inr (Or.inl (hc1.trans hr.symm))
  refine Or.inr (Or.inr ?_)
  obtain ⟨c₀, rfl⟩ : ∃ c₀, oC c₀ = c := by
    by_contra hno
    push Not at hno
    rcases hfb c hno with h | h
    · exact hc0 h
    · exact hc1 h
  obtain ⟨low, hlow, hk⟩ := kold c₀ (fun h => hc0 h.symm) (fun h => hc1 h.symm)
  by_cases hsq : s = q
  · -- the decorated square
    rw [hsq] at hsc ⊢
    by_cases hcL : c₀ = σ.left
    · subst hcL
      rw [ite_eq_left rfl, ite_eq_right hLR, hsc] at hk
      have hs0 : oS s₀ ≠ q ∧ r (oC σ.right) = 0 := by
        rcases hq with ⟨hn, hr0⟩ | ⟨t, ht, hrt⟩
        · exact ⟨hn s₀, hr0 _⟩
        · have htne : t ≠ s₀ := by
            intro e
            rw [hrt, e, hs₀L] at hk
            omega
          exact ⟨fun e => htne (hoS (ht.trans e.symm)), by rw [hrt]; exact (h0u t htne).2⟩
      obtain ⟨hs0q, hrR⟩ := hs0
      refine ⟨oS s₀, hs0q, oC σ.right, ?_, ?_, ?_⟩
      · rw [hold _ _ hs0q, hs₀L]; exact one_ne_zero
      · rw [hold _ _ hs0q, hs₀R]; exact one_ne_zero
      · by_cases hR0 : D 0 = oC σ.right
        · exact Or.inl (hR0.symm.trans hl.symm)
        by_cases hR1 : D 1 = oC σ.right
        · exact Or.inr (Or.inl (hR1.symm.trans hr.symm))
        refine Or.inr (Or.inr ⟨fun e => hLR (hoC e).symm, ?_⟩)
        obtain ⟨low', -, hk'⟩ := kold σ.right hR0 hR1
        rw [ite_eq_right (Ne.symm hLR), ite_eq_left rfl, hrR] at hk'
        omega
    by_cases hcR : c₀ = σ.right
    · subst hcR
      rw [ite_eq_right (Ne.symm hLR), ite_eq_left rfl, hsc] at hk
      have hs0 : oS s₀ ≠ q ∧ r (oC σ.left) = 0 := by
        rcases hq with ⟨hn, hr0⟩ | ⟨t, ht, hrt⟩
        · exact ⟨hn s₀, hr0 _⟩
        · have htne : t ≠ s₀ := by
            intro e
            rw [hrt, e, hs₀R] at hk
            omega
          exact ⟨fun e => htne (hoS (ht.trans e.symm)), by rw [hrt]; exact (h0u t htne).1⟩
      obtain ⟨hs0q, hrL⟩ := hs0
      refine ⟨oS s₀, hs0q, oC σ.left, ?_, ?_, ?_⟩
      · rw [hold _ _ hs0q, hs₀R]; exact one_ne_zero
      · rw [hold _ _ hs0q, hs₀L]; exact one_ne_zero
      · by_cases hL0 : D 0 = oC σ.left
        · exact Or.inl (hL0.symm.trans hl.symm)
        by_cases hL1 : D 1 = oC σ.left
        · exact Or.inr (Or.inl (hL1.symm.trans hr.symm))
        refine Or.inr (Or.inr ⟨fun e => hLR (hoC e), ?_⟩)
        obtain ⟨low', -, hk'⟩ := kold σ.left hL0 hL1
        rw [ite_eq_left rfl, ite_eq_right hLR, hrL] at hk'
        omega
    -- an undecorated old circle: its index at `q` is the old index at `t`
    rw [ite_eq_right hcL, ite_eq_right hcR, hsc] at hk
    rw [ite_eq_right hcL, ite_eq_right hcR] at hlow
    rcases hq with ⟨-, hr0⟩ | ⟨t, ht, hrt⟩
    · exfalso
      rw [hr0] at hk
      omega
    · rw [hrt] at hk
      have ht1 : σ.index t c₀ = 1 := by omega
      obtain ⟨u', hu't, w, hwL, hwR, hwc, h1, h2, h3⟩ := hP t c₀ ht1 hcL hcR
      have hu'q : oS u' ≠ q := fun e => hu't (hoS (e.trans ht.symm))
      refine ⟨oS u', hu'q, oC w, ?_, ?_, ?_⟩
      · rw [hold _ _ hu'q]; exact h1
      · rw [hold _ _ hu'q]; exact h2
      · by_cases hw0 : D 0 = oC w
        · exact Or.inl (hw0.symm.trans hl.symm)
        by_cases hw1 : D 1 = oC w
        · exact Or.inr (Or.inl (hw1.symm.trans hr.symm))
        refine Or.inr (Or.inr ⟨fun e => hwc (hoC e), ?_⟩)
        obtain ⟨low', hlow', hk'⟩ := kold w hw0 hw1
        rw [ite_eq_right hwL, ite_eq_right hwR, hrt] at hk'
        rw [ite_eq_right hwL, ite_eq_right hwR] at hlow'
        omega
  · -- an old square
    obtain ⟨u, rfl⟩ := hsurj s hsq
    have hu1 : σ.index u c₀ = 1 := by rw [← hold u c₀ hsq]; exact hsc
    by_cases hqc : ρ.index q (oC c₀) = 0
    · by_cases hcL : c₀ = σ.left
      · exfalso
        subst hcL
        have hus : u = s₀ := by
          by_contra hne
          rw [(h0u u hne).1] at hu1
          exact zero_ne_one hu1
        rw [ite_eq_left rfl, ite_eq_right hLR, hqc] at hk
        rcases hq with ⟨-, hr0⟩ | ⟨t, ht, hrt⟩
        · rw [hr0] at hk
          omega
        · rw [hrt] at hk
          have hts : t = s₀ := by
            by_contra hne
            rw [(h0u t hne).1] at hk
            omega
          exact hsq (by rw [hus, ← hts]; exact ht)
      by_cases hcR : c₀ = σ.right
      · exfalso
        subst hcR
        have hus : u = s₀ := by
          by_contra hne
          rw [(h0u u hne).2] at hu1
          exact zero_ne_one hu1
        rw [ite_eq_right (Ne.symm hLR), ite_eq_left rfl, hqc] at hk
        rcases hq with ⟨-, hr0⟩ | ⟨t, ht, hrt⟩
        · rw [hr0] at hk
          omega
        · rw [hrt] at hk
          have hts : t = s₀ := by
            by_contra hne
            rw [(h0u t hne).2] at hk
            omega
          exact hsq (by rw [hus, ← hts]; exact ht)
      rw [ite_eq_right hcL, ite_eq_right hcR, hqc] at hk
      rw [ite_eq_right hcL, ite_eq_right hcR] at hlow
      obtain ⟨u', hu'u, w, -, -, hwc, h1, h2, h3⟩ := hP u c₀ hu1 hcL hcR
      by_cases hu'q : oS u' = q
      · exfalso
        rcases hq with ⟨hn, -⟩ | ⟨t, ht, hrt⟩
        · exact hn u' hu'q
        · have htu : t = u' := hoS (ht.trans hu'q.symm)
          rw [hrt, htu] at hk
          omega
      · refine ⟨oS u', fun e => hu'u (hoS e), oC w, ?_, ?_,
          Or.inr (Or.inr ⟨fun e => hwc (hoC e), ?_⟩)⟩
        · rw [hold _ _ hu'q]; exact h1
        · rw [hold _ _ hu'q]; exact h2
        · rw [hold _ _ hsq]; exact h3
    · refine ⟨q, Ne.symm hsq, f, hqc, by rw [hqf]; exact one_ne_zero, ?_⟩
      rcases hfbd with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)

/-- **Local (Ci) of the raw shape of every first-order term of `g_l`** (the terms decorating two
old boundary circles do not occur). -/
private theorem localCi_termRaw (l : ℕ) (π : Pattern (seedShape l)) (b : Fin 4 → Bool)
    (hv : TermValid (seedShape l) π b)
    (hnd : (decorated (seedShape l) π).shape.left ≠ (decorated (seedShape l) π).shape.right)
    (he : effTwice (seedShape l) π b = -1) : LocalCi (termRaw (seedShape l) π b) := by
  obtain ⟨s₀, h0L, h0R, h0u⟩ := seed_rooted l
  rcases pattern_cases_of_effTwice_eq_neg_one _ (seed_admissible l) (seed_twiceExponent l) π b
      hv he with hF1 | ⟨t, rfl, -⟩ | hF3 | ⟨t, x, y, rfl, hrs, hrc⟩
  · -- a fresh square
    obtain ⟨x, rfl | rfl⟩ := hF1 <;>
    exact localCi_of_term s₀ (FramedShape.boundary_distinct _) h0L h0R h0u (seed_partner l)
      (fun u => u.succ) (fun c => c.succ) (Fin.succ_injective _) (Fin.succ_injective _) _
      (fun s hs => ⟨s.pred hs, Fin.succ_pred s hs⟩)
      (fun u c hu => (termRaw_index_of_ne _ _ b _ _ hu).trans rfl) _ _ b
      (termRaw_index_of_eq _ _ b rfl) hv rfl rfl rfl rfl
      (by first | exact Fin.succ_ne_zero x | exact (Fin.succ_ne_zero x).symm)
      (fun w _ => by cases w using Fin.cases <;> rfl)
      (fun w hw => by
        cases w using Fin.cases with
        | zero => (first | exact Or.inr rfl | exact Or.inl rfl)
        | succ c => exact absurd rfl (hw c))
      (0 : Fin ((seedShape l).circles + 1)) (fun c => Fin.succ_ne_zero c)
      (Or.inl ⟨fun u => Fin.succ_ne_zero u, fun c => rfl⟩)
  · -- two fresh boundary circles
    refine localCi_of_term s₀ (FramedShape.boundary_distinct _) h0L h0R h0u (seed_partner l)
      (ρ := termRaw (seedShape l) (some t, none, none) b)
      (fun u => u) (fun c => c.succ.succ) (fun _ _ h => h)
      (fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h))
      (decorated (seedShape l) (some t, none, none)).sq (fun s _ => ⟨s, rfl⟩)
      (fun u c hu => (termRaw_index_of_ne _ _ b _ _ hu).trans rfl)
      ((decorated (seedShape l) (some t, none, none)).shape.index
        (decorated (seedShape l) (some t, none, none)).sq)
      (decorated (seedShape l) (some t, none, none)).dec b
      (termRaw_index_of_eq _ _ b rfl) hv rfl rfl rfl rfl ?_
      (fun w hw => addCircle_addCircle_index_eq_zero_of_forall_succ_succ_ne _ t w hw) ?_
      (0 : Fin ((seedShape l).circles + 1 + 1)) (fun c => Fin.succ_ne_zero _)
      (Or.inr ⟨t, rfl, fun c => rfl⟩)
    · intro h
      have h' : ((0 : Fin ((seedShape l).circles + 1 + 1)) : ℕ) =
          ((1 : Fin ((seedShape l).circles + 1 + 1)) : ℕ) := congrArg Fin.val h
      simp at h'
    · intro w hw
      cases w using Fin.cases with
      | zero => exact Or.inl rfl
      | succ w =>
        cases w using Fin.cases with
        | zero => exact Or.inr rfl
        | succ c => exact absurd rfl (hw c)
  · -- one fresh boundary circle
    obtain ⟨t, x, rfl | rfl, -⟩ := hF3 <;>
    exact localCi_of_term s₀ (FramedShape.boundary_distinct _) h0L h0R h0u (seed_partner l)
      (fun u => u) (fun c => c.succ) (fun _ _ h => h) (Fin.succ_injective _) _
      (fun s _ => ⟨s, rfl⟩) (fun u c hu => (termRaw_index_of_ne _ _ b _ _ hu).trans rfl) _ _ b
      (termRaw_index_of_eq _ _ b rfl) hv rfl rfl rfl rfl
      (by first | exact Fin.succ_ne_zero x | exact (Fin.succ_ne_zero x).symm)
      (fun w hw => addCircle_index_eq_zero_of_forall_succ_ne _ t w hw)
      (fun w hw => by
        cases w using Fin.cases with
        | zero => (first | exact Or.inr rfl | exact Or.inl rfl)
        | succ c => exact absurd rfl (hw c))
      (0 : Fin ((seedShape l).circles + 1)) (fun c => Fin.succ_ne_zero c)
      (Or.inr ⟨t, rfl, fun c => rfl⟩)
  · exact absurd (seed_removedCircles_eq_two l t x y b hv hnd hrs) (by omega)

/-- **(Ci) for every first-order term of the seed.** No component of `τ_j` minus a square `s`
that avoids both boundary circles hangs on `s` by a single index-one edge (parity form). -/
theorem seedFirst_ci (l : ℕ) {j : Pattern (seedShape l) × (Fin 4 → Bool)}
    (hj : j ∈ seedFirst l) :
    ∀ (s : Fin (termFramed (seedShape l) j).toShape.squares)
      (x : Fin (termFramed (seedShape l) j).toShape.circles),
      ¬(termFramed (seedShape l) j).toShape.ReachAvoid (.inl s) (.inr x)
        (.inr (termFramed (seedShape l) j).toShape.left) →
      ¬(termFramed (seedShape l) j).toShape.ReachAvoid (.inl s) (.inr x)
        (.inr (termFramed (seedShape l) j).toShape.right) →
      ∃ w : Fin (termFramed (seedShape l) j).toShape.circles,
        (termFramed (seedShape l) j).toShape.ReachAvoid (.inl s) (.inr x) (.inr w) ∧
          (Odd ((termFramed (seedShape l) j).toShape.index s w + if w = x then 1 else 0) ∨
            (if w = x then 1 else 0) < (termFramed (seedShape l) j).toShape.index s w) := by
  obtain ⟨-, hv, hnd, he⟩ := Finset.mem_filter.mp hj
  exact ci_of_localCi _
    ((termFramedEmbedding _ j.1 j.2 hnd).localCi (localCi_termRaw l j.1 j.2 hv hnd he))

/-! ### No inner pair at the root -/

/-- The row sum of a valid term: the old row sum plus the signs of the choices. -/
private theorem sum_termRow_eq_add_choiceSign (σ : BipartiteShape) (π : Pattern σ)
    (b : Fin 4 → Bool) (hv : TermValid σ π b) :
    ((∑ w, termRow σ π b w : ℕ) : ℤ) =
      ((∑ w, (decorated σ π).shape.index (decorated σ π).sq w : ℕ) : ℤ) +
        (choiceSign (b 0) + choiceSign (b 1) + choiceSign (b 2) + choiceSign (b 3)) := by
  have h := sum_linIndex ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b hv
  have hc : ((Finset.univ.filter fun i => b i = true).card : ℤ) -
      ((Finset.univ.filter fun i => b i = false).card : ℤ) =
      choiceSign (b 0) + choiceSign (b 1) + choiceSign (b 2) + choiceSign (b 3) := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_four, Fin.sum_univ_four]
    unfold choiceSign
    cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> simp
  unfold termRow
  rw [h, ← hc]
  ring

/-- `(∅, ∅, y)`: the left boundary circle is fresh, so a root is the fresh square; the old circle
`y` also meets an old square. -/
private theorem rootInner_termRaw_nns (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (y : Fin σ.circles) (b : Fin 4 → Bool) : RootInner (termRaw σ (none, none, some y) b) := by
  intro u hu1 _ hu3
  exfalso
  have hu0 : u = (decorated σ (none, none, some y)).sq := by
    by_contra hne
    have h0 : (termRaw σ (none, none, some y) b).index u
        (termRaw σ (none, none, some y) b).left = 0 :=
      termRaw_index_of_ne σ (none, none, some y) b u _ hne
    omega
  obtain ⟨s, hs⟩ := hσ.circle_active y
  have hne : (Fin.succ s : Fin (σ.squares + 1)) ≠ (decorated σ (none, none, some y)).sq :=
    Fin.succ_ne_zero s
  have h := (hu3 s.succ (fun h' => hne (h'.trans hu0))).2
  have e : (termRaw σ (none, none, some y) b).index s.succ
      (termRaw σ (none, none, some y) b).right = σ.index s y :=
    termRaw_index_of_ne σ (none, none, some y) b s.succ _ hne
  exact hs (e.symm.trans h)

/-- `(∅, x, ∅)`: the right boundary circle is fresh, so a root is the fresh square; the old
circle `x` also meets an old square. -/
private theorem rootInner_termRaw_nsn (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (x : Fin σ.circles) (b : Fin 4 → Bool) : RootInner (termRaw σ (none, some x, none) b) := by
  intro u _ hu2 hu3
  exfalso
  have hu0 : u = (decorated σ (none, some x, none)).sq := by
    by_contra hne
    have h0 : (termRaw σ (none, some x, none) b).index u
        (termRaw σ (none, some x, none) b).right = 0 :=
      termRaw_index_of_ne σ (none, some x, none) b u _ hne
    omega
  obtain ⟨s, hs⟩ := hσ.circle_active x
  have hne : (Fin.succ s : Fin (σ.squares + 1)) ≠ (decorated σ (none, some x, none)).sq :=
    Fin.succ_ne_zero s
  have h := (hu3 s.succ (fun h' => hne (h'.trans hu0))).1
  have e : (termRaw σ (none, some x, none) b).index s.succ
      (termRaw σ (none, some x, none) b).left = σ.index s x :=
    termRaw_index_of_ne σ (none, some x, none) b s.succ _ hne
  exact hs (e.symm.trans h)

/-- `(t, ∅, ∅)` with one removed circle: the root row has sum six. -/
private theorem rootInner_termRaw_snn (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hrow : ∀ s, ∑ w, σ.index s w = 4) (s₀ : Fin σ.squares)
    (h0L : σ.index s₀ σ.left = 1) (h0R : σ.index s₀ σ.right = 1)
    (h0u : ∀ s, s ≠ s₀ → σ.index s σ.left = 0 ∧ σ.index s σ.right = 0)
    (hLR : σ.left ≠ σ.right) (t : Fin σ.squares) (b : Fin 4 → Bool)
    (hv : TermValid σ (some t, none, none) b)
    (hrc : removedCircles σ (some t, none, none) b = 1) :
    RootInner (termRaw σ (some t, none, none) b) := by
  intro u hu1 hu2 _
  have hut : u = t := by
    by_contra hne
    have h0 : (termRaw σ (some t, none, none) b).index u
        (termRaw σ (some t, none, none) b).left = 0 :=
      termRaw_index_of_ne σ (some t, none, none) b u _ hne
    omega
  rw [hut] at hu1 hu2 ⊢
  refine Or.inl (fun hsum4 => ?_)
  have hLR' : (σ.left : ℕ) ≠ σ.right := fun h => hLR (Fin.ext h)
  have hsq : ∀ w : Fin (σ.circles + 1 + 1), (termRaw σ (some t, none, none) b).index t w =
      termRow σ (some t, none, none) b w :=
    fun w => termRaw_index_of_eq σ (some t, none, none) b rfl w
  have hD0 : ((decorated σ (some t, none, none)).dec 0 : ℕ) = 0 := rfl
  have hD1 : ((decorated σ (some t, none, none)).dec 1 : ℕ) = 1 := rfl
  have hD2 : ((decorated σ (some t, none, none)).dec 2 : ℕ) = (σ.left : ℕ) + 2 := rfl
  have hD3 : ((decorated σ (some t, none, none)).dec 3 : ℕ) = (σ.right : ℕ) + 2 := rfl
  have hr0 : (decorated σ (some t, none, none)).shape.index (decorated σ (some t, none, none)).sq
      ((decorated σ (some t, none, none)).dec 0) = 0 := rfl
  have hr1 : (decorated σ (some t, none, none)).shape.index (decorated σ (some t, none, none)).sq
      ((decorated σ (some t, none, none)).dec 1) = 0 := rfl
  have hr2 : (decorated σ (some t, none, none)).shape.index (decorated σ (some t, none, none)).sq
      ((decorated σ (some t, none, none)).dec 2) = σ.index t σ.left := rfl
  have hr3 : (decorated σ (some t, none, none)).shape.index (decorated σ (some t, none, none)).sq
      ((decorated σ (some t, none, none)).dec 3) = σ.index t σ.right := rfl
  have hT0 : (termRow σ (some t, none, none) b ((decorated σ (some t, none, none)).dec 0) : ℤ) =
      choiceSign (b 0) := by
    rw [termRow_eq_add_of_valid σ _ b hv, hr0, hD0, hD1, hD2, hD3]
    split_ifs <;> first | contradiction | omega
  have hT1 : (termRow σ (some t, none, none) b ((decorated σ (some t, none, none)).dec 1) : ℤ) =
      choiceSign (b 1) := by
    rw [termRow_eq_add_of_valid σ _ b hv, hr1, hD0, hD1, hD2, hD3]
    split_ifs <;> first | contradiction | omega
  have hT2 : (termRow σ (some t, none, none) b ((decorated σ (some t, none, none)).dec 2) : ℤ) =
      σ.index t σ.left + choiceSign (b 2) := by
    rw [termRow_eq_add_of_valid σ _ b hv, hr2, hD0, hD1, hD2, hD3]
    split_ifs <;> first | contradiction | omega
  have hT3 : (termRow σ (some t, none, none) b ((decorated σ (some t, none, none)).dec 3) : ℤ) =
      σ.index t σ.right + choiceSign (b 3) := by
    rw [termRow_eq_add_of_valid σ _ b hv, hr3, hD0, hD1, hD2, hD3]
    split_ifs <;> first | contradiction | omega
  have e0 : termRow σ (some t, none, none) b ((decorated σ (some t, none, none)).dec 0) = 1 :=
    (hsq _).symm.trans hu1
  have e1 : termRow σ (some t, none, none) b ((decorated σ (some t, none, none)).dec 1) = 1 :=
    (hsq _).symm.trans hu2
  -- the row sum forces both old boundary edges to be lowered
  have hr4 : (∑ w : Fin (σ.circles + 1 + 1), (decorated σ (some t, none, none)).shape.index
      (decorated σ (some t, none, none)).sq w) = 4 := by
    rw [show (∑ w : Fin (σ.circles + 1 + 1), (decorated σ (some t, none, none)).shape.index
        (decorated σ (some t, none, none)).sq w) =
        ∑ w : Fin (σ.circles + 1 + 1), Fin.cases (motive := fun _ => ℕ) 0
          (fun w' : Fin (σ.circles + 1) => Fin.cases (motive := fun _ => ℕ) 0
            (fun w'' : Fin σ.circles => σ.index t w'') w') w from rfl,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, zero_add]
    exact hrow t
  have hs4 : (∑ w : Fin (σ.circles + 1 + 1), termRow σ (some t, none, none) b w) = 4 :=
    (Finset.sum_congr rfl (fun w _ => (hsq w).symm)).trans hsum4
  have hsl : ((∑ w : Fin (σ.circles + 1 + 1), termRow σ (some t, none, none) b w : ℕ) : ℤ) =
      ((∑ w : Fin (σ.circles + 1 + 1), (decorated σ (some t, none, none)).shape.index
        (decorated σ (some t, none, none)).sq w : ℕ) : ℤ) +
        (choiceSign (b 0) + choiceSign (b 1) + choiceSign (b 2) + choiceSign (b 3)) :=
    sum_termRow_eq_add_choiceSign σ _ b hv
  have hs2 : choiceSign (b 2) = -1 := by
    rcases choiceSign_eq_one_or_eq_neg_one (b 2) with h2 | ⟨h2, -⟩ <;>
      rcases choiceSign_eq_one_or_eq_neg_one (b 3) with h3 | ⟨h3, -⟩ <;> omega
  -- a lowering at the old boundary needs the root `s₀`, and then both old circles are removed
  have ht0 : t = s₀ := by
    by_contra hne
    have := (h0u t hne).1
    omega
  have hL1 : σ.index t σ.left = 1 := by rw [ht0]; exact h0L
  have hR1 : σ.index t σ.right = 1 := by rw [ht0]; exact h0R
  have hz2 : termRow σ (some t, none, none) b ((decorated σ (some t, none, none)).dec 2) = 0 := by
    omega
  have hz3 : termRow σ (some t, none, none) b ((decorated σ (some t, none, none)).dec 3) = 0 := by
    omega
  have hl : ((termRaw σ (some t, none, none) b).left : ℕ) = 0 := rfl
  have hr : ((termRaw σ (some t, none, none) b).right : ℕ) = 1 := rfl
  have h2 : removedCircles σ (some t, none, none) b = 2 := by
    refine (removedCircles_eq_two_iff σ hσ _ b).2 ⟨fun h => ?_, ⟨fun u' => ?_, fun h => ?_,
      fun h => ?_⟩, ⟨fun u' => ?_, fun h => ?_, fun h => ?_⟩⟩
    · have := congrArg Fin.val h
      rw [hD2, hD3] at this
      omega
    · by_cases hu : u' = t
      · rw [hu]
        exact (hsq _).trans hz2
      · have hu' : u' ≠ s₀ := fun h => hu (h.trans ht0.symm)
        exact (termRaw_index_of_ne σ (some t, none, none) b u' _ hu).trans (h0u u' hu').1
    · have := congrArg Fin.val h
      rw [hD2, hl] at this
      omega
    · have := congrArg Fin.val h
      rw [hD2, hr] at this
      omega
    · by_cases hu : u' = t
      · rw [hu]
        exact (hsq _).trans hz3
      · have hu' : u' ≠ s₀ := fun h => hu (h.trans ht0.symm)
        exact (termRaw_index_of_ne σ (some t, none, none) b u' _ hu).trans (h0u u' hu').2
    · have := congrArg Fin.val h
      rw [hD3, hl] at this
      omega
    · have := congrArg Fin.val h
      rw [hD3, hr] at this
      omega
  omega

/-- `(t, x, ∅)` with two removed circles: the root row has sum two, unless `x` is raised, and
then the old circle `x` meets another square. -/
private theorem rootInner_termRaw_ssn (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hrow : ∀ s, ∑ w, σ.index s w = 4) (hLR : σ.left ≠ σ.right) (t : Fin σ.squares)
    (x : Fin σ.circles) (b : Fin 4 → Bool) (hv : TermValid σ (some t, some x, none) b)
    (hrc : removedCircles σ (some t, some x, none) b = 2) :
    RootInner (termRaw σ (some t, some x, none) b) := by
  intro u hu1 hu2 hu3
  have hut : u = t := by
    by_contra hne
    have h0 : (termRaw σ (some t, some x, none) b).index u
        (termRaw σ (some t, some x, none) b).right = 0 :=
      termRaw_index_of_ne σ (some t, some x, none) b u _ hne
    omega
  rw [hut] at hu1 hu2 hu3 ⊢
  have hLR' : (σ.left : ℕ) ≠ σ.right := fun h => hLR (Fin.ext h)
  have hsq : ∀ w : Fin (σ.circles + 1), (termRaw σ (some t, some x, none) b).index t w =
      termRow σ (some t, some x, none) b w :=
    fun w => termRaw_index_of_eq σ (some t, some x, none) b rfl w
  have hD0 : ((decorated σ (some t, some x, none)).dec 0 : ℕ) = (x : ℕ) + 1 := rfl
  have hD1 : ((decorated σ (some t, some x, none)).dec 1 : ℕ) = 0 := rfl
  have hD2 : ((decorated σ (some t, some x, none)).dec 2 : ℕ) = (σ.left : ℕ) + 1 := rfl
  have hD3 : ((decorated σ (some t, some x, none)).dec 3 : ℕ) = (σ.right : ℕ) + 1 := rfl
  have hl : ((termRaw σ (some t, some x, none) b).left : ℕ) = (x : ℕ) + 1 := rfl
  have hr0 : (decorated σ (some t, some x, none)).shape.index
      (decorated σ (some t, some x, none)).sq ((decorated σ (some t, some x, none)).dec 0) =
        σ.index t x := rfl
  have hr1 : (decorated σ (some t, some x, none)).shape.index
      (decorated σ (some t, some x, none)).sq ((decorated σ (some t, some x, none)).dec 1) =
        0 := rfl
  have hr2 : (decorated σ (some t, some x, none)).shape.index
      (decorated σ (some t, some x, none)).sq ((decorated σ (some t, some x, none)).dec 2) =
        σ.index t σ.left := rfl
  have hr3 : (decorated σ (some t, some x, none)).shape.index
      (decorated σ (some t, some x, none)).sq ((decorated σ (some t, some x, none)).dec 3) =
        σ.index t σ.right := rfl
  obtain ⟨-, ⟨h2z, h2l, -⟩, ⟨h3z, h3l, -⟩⟩ := (removedCircles_eq_two_iff σ hσ _ b).1 hrc
  have hxL : (x : ℕ) ≠ σ.left := by
    intro h
    apply h2l
    apply Fin.ext
    rw [hD2, hl]
    omega
  have hxR : (x : ℕ) ≠ σ.right := by
    intro h
    apply h3l
    apply Fin.ext
    rw [hD3, hl]
    omega
  have hT0 : (termRow σ (some t, some x, none) b
      ((decorated σ (some t, some x, none)).dec 0) : ℤ) = σ.index t x + choiceSign (b 0) := by
    rw [termRow_eq_add_of_valid σ _ b hv, hr0, hD0, hD1, hD2, hD3]
    split_ifs <;> first | contradiction | omega
  have hT1 : (termRow σ (some t, some x, none) b
      ((decorated σ (some t, some x, none)).dec 1) : ℤ) = choiceSign (b 1) := by
    rw [termRow_eq_add_of_valid σ _ b hv, hr1, hD0, hD1, hD2, hD3]
    split_ifs <;> first | contradiction | omega
  have hT2 : (termRow σ (some t, some x, none) b
      ((decorated σ (some t, some x, none)).dec 2) : ℤ) =
        σ.index t σ.left + choiceSign (b 2) := by
    rw [termRow_eq_add_of_valid σ _ b hv, hr2, hD0, hD1, hD2, hD3]
    split_ifs <;> first | contradiction | omega
  have hT3 : (termRow σ (some t, some x, none) b
      ((decorated σ (some t, some x, none)).dec 3) : ℤ) =
        σ.index t σ.right + choiceSign (b 3) := by
    rw [termRow_eq_add_of_valid σ _ b hv, hr3, hD0, hD1, hD2, hD3]
    split_ifs <;> first | contradiction | omega
  have e1 : termRow σ (some t, some x, none) b ((decorated σ (some t, some x, none)).dec 1) = 1 :=
    (hsq _).symm.trans hu2
  have e2 : termRow σ (some t, some x, none) b ((decorated σ (some t, some x, none)).dec 2) = 0 :=
    (hsq _).symm.trans (h2z t)
  have e3 : termRow σ (some t, some x, none) b ((decorated σ (some t, some x, none)).dec 3) = 0 :=
    (hsq _).symm.trans (h3z t)
  have hs2 : choiceSign (b 2) = -1 := by
    rcases choiceSign_eq_one_or_eq_neg_one (b 2) with h | ⟨h, -⟩ <;> omega
  have hs3 : choiceSign (b 3) = -1 := by
    rcases choiceSign_eq_one_or_eq_neg_one (b 3) with h | ⟨h, -⟩ <;> omega
  rcases choiceSign_eq_one_or_eq_neg_one (b 0) with hs0 | ⟨hs0, -⟩
  · -- `x` is raised: then it is a new edge of the root, and `x` meets another square
    exfalso
    have e0 : termRow σ (some t, some x, none) b
        ((decorated σ (some t, some x, none)).dec 0) = 1 := (hsq _).symm.trans hu1
    have hx0 : σ.index t x = 0 := by omega
    obtain ⟨s, hs⟩ := hσ.circle_active x
    have hst : s ≠ t := fun h => hs (by rw [h]; exact hx0)
    have h1 := (hu3 s hst).1
    have e : (termRaw σ (some t, some x, none) b).index s
        (termRaw σ (some t, some x, none) b).left = σ.index s x :=
      termRaw_index_of_ne σ (some t, some x, none) b s _ hst
    exact hs (e.symm.trans h1)
  · -- `x` is lowered: the root row has sum two
    left
    intro hsum4
    have hr4 : (∑ w : Fin (σ.circles + 1), (decorated σ (some t, some x, none)).shape.index
        (decorated σ (some t, some x, none)).sq w) = 4 := by
      rw [show (∑ w : Fin (σ.circles + 1), (decorated σ (some t, some x, none)).shape.index
          (decorated σ (some t, some x, none)).sq w) =
          ∑ w : Fin (σ.circles + 1), Fin.cases (motive := fun _ => ℕ) 0
            (fun w' : Fin σ.circles => σ.index t w') w from rfl, Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, zero_add]
      exact hrow t
    have hs4 : (∑ w : Fin (σ.circles + 1), termRow σ (some t, some x, none) b w) = 4 :=
      (Finset.sum_congr rfl (fun w _ => (hsq w).symm)).trans hsum4
    have hsl : ((∑ w : Fin (σ.circles + 1), termRow σ (some t, some x, none) b w : ℕ) : ℤ) =
        ((∑ w : Fin (σ.circles + 1), (decorated σ (some t, some x, none)).shape.index
          (decorated σ (some t, some x, none)).sq w : ℕ) : ℤ) +
          (choiceSign (b 0) + choiceSign (b 1) + choiceSign (b 2) + choiceSign (b 3)) :=
      sum_termRow_eq_add_choiceSign σ _ b hv
    omega

/-- `(t, ∅, y)` with two removed circles: the root row has sum two, unless `y` is raised, and
then the old circle `y` meets another square. -/
private theorem rootInner_termRaw_sns (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hrow : ∀ s, ∑ w, σ.index s w = 4) (hLR : σ.left ≠ σ.right) (t : Fin σ.squares)
    (y : Fin σ.circles) (b : Fin 4 → Bool) (hv : TermValid σ (some t, none, some y) b)
    (hrc : removedCircles σ (some t, none, some y) b = 2) :
    RootInner (termRaw σ (some t, none, some y) b) := by
  intro u hu1 hu2 hu3
  have hut : u = t := by
    by_contra hne
    have h0 : (termRaw σ (some t, none, some y) b).index u
        (termRaw σ (some t, none, some y) b).left = 0 :=
      termRaw_index_of_ne σ (some t, none, some y) b u _ hne
    omega
  rw [hut] at hu1 hu2 hu3 ⊢
  have hLR' : (σ.left : ℕ) ≠ σ.right := fun h => hLR (Fin.ext h)
  have hsq : ∀ w : Fin (σ.circles + 1), (termRaw σ (some t, none, some y) b).index t w =
      termRow σ (some t, none, some y) b w :=
    fun w => termRaw_index_of_eq σ (some t, none, some y) b rfl w
  have hD0 : ((decorated σ (some t, none, some y)).dec 0 : ℕ) = 0 := rfl
  have hD1 : ((decorated σ (some t, none, some y)).dec 1 : ℕ) = (y : ℕ) + 1 := rfl
  have hD2 : ((decorated σ (some t, none, some y)).dec 2 : ℕ) = (σ.left : ℕ) + 1 := rfl
  have hD3 : ((decorated σ (some t, none, some y)).dec 3 : ℕ) = (σ.right : ℕ) + 1 := rfl
  have hr : ((termRaw σ (some t, none, some y) b).right : ℕ) = (y : ℕ) + 1 := rfl
  have hr0 : (decorated σ (some t, none, some y)).shape.index
      (decorated σ (some t, none, some y)).sq ((decorated σ (some t, none, some y)).dec 0) =
        0 := rfl
  have hr1 : (decorated σ (some t, none, some y)).shape.index
      (decorated σ (some t, none, some y)).sq ((decorated σ (some t, none, some y)).dec 1) =
        σ.index t y := rfl
  have hr2 : (decorated σ (some t, none, some y)).shape.index
      (decorated σ (some t, none, some y)).sq ((decorated σ (some t, none, some y)).dec 2) =
        σ.index t σ.left := rfl
  have hr3 : (decorated σ (some t, none, some y)).shape.index
      (decorated σ (some t, none, some y)).sq ((decorated σ (some t, none, some y)).dec 3) =
        σ.index t σ.right := rfl
  obtain ⟨-, ⟨h2z, -, h2r⟩, ⟨h3z, -, h3r⟩⟩ := (removedCircles_eq_two_iff σ hσ _ b).1 hrc
  have hyL : (y : ℕ) ≠ σ.left := by
    intro h
    apply h2r
    apply Fin.ext
    rw [hD2, hr]
    omega
  have hyR : (y : ℕ) ≠ σ.right := by
    intro h
    apply h3r
    apply Fin.ext
    rw [hD3, hr]
    omega
  have hT0 : (termRow σ (some t, none, some y) b
      ((decorated σ (some t, none, some y)).dec 0) : ℤ) = choiceSign (b 0) := by
    rw [termRow_eq_add_of_valid σ _ b hv, hr0, hD0, hD1, hD2, hD3]
    split_ifs <;> first | contradiction | omega
  have hT1 : (termRow σ (some t, none, some y) b
      ((decorated σ (some t, none, some y)).dec 1) : ℤ) = σ.index t y + choiceSign (b 1) := by
    rw [termRow_eq_add_of_valid σ _ b hv, hr1, hD0, hD1, hD2, hD3]
    split_ifs <;> first | contradiction | omega
  have hT2 : (termRow σ (some t, none, some y) b
      ((decorated σ (some t, none, some y)).dec 2) : ℤ) =
        σ.index t σ.left + choiceSign (b 2) := by
    rw [termRow_eq_add_of_valid σ _ b hv, hr2, hD0, hD1, hD2, hD3]
    split_ifs <;> first | contradiction | omega
  have hT3 : (termRow σ (some t, none, some y) b
      ((decorated σ (some t, none, some y)).dec 3) : ℤ) =
        σ.index t σ.right + choiceSign (b 3) := by
    rw [termRow_eq_add_of_valid σ _ b hv, hr3, hD0, hD1, hD2, hD3]
    split_ifs <;> first | contradiction | omega
  have e0 : termRow σ (some t, none, some y) b ((decorated σ (some t, none, some y)).dec 0) = 1 :=
    (hsq _).symm.trans hu1
  have e2 : termRow σ (some t, none, some y) b ((decorated σ (some t, none, some y)).dec 2) = 0 :=
    (hsq _).symm.trans (h2z t)
  have e3 : termRow σ (some t, none, some y) b ((decorated σ (some t, none, some y)).dec 3) = 0 :=
    (hsq _).symm.trans (h3z t)
  have hs2 : choiceSign (b 2) = -1 := by
    rcases choiceSign_eq_one_or_eq_neg_one (b 2) with h | ⟨h, -⟩ <;> omega
  have hs3 : choiceSign (b 3) = -1 := by
    rcases choiceSign_eq_one_or_eq_neg_one (b 3) with h | ⟨h, -⟩ <;> omega
  rcases choiceSign_eq_one_or_eq_neg_one (b 1) with hs1 | ⟨hs1, -⟩
  · -- `y` is raised: then it is a new edge of the root, and `y` meets another square
    exfalso
    have e1 : termRow σ (some t, none, some y) b
        ((decorated σ (some t, none, some y)).dec 1) = 1 := (hsq _).symm.trans hu2
    have hy0 : σ.index t y = 0 := by omega
    obtain ⟨s, hs⟩ := hσ.circle_active y
    have hst : s ≠ t := fun h => hs (by rw [h]; exact hy0)
    have h1 := (hu3 s hst).2
    have e : (termRaw σ (some t, none, some y) b).index s
        (termRaw σ (some t, none, some y) b).right = σ.index s y :=
      termRaw_index_of_ne σ (some t, none, some y) b s _ hst
    exact hs (e.symm.trans h1)
  · -- `y` is lowered: the root row has sum two
    left
    intro hsum4
    have hr4 : (∑ w : Fin (σ.circles + 1), (decorated σ (some t, none, some y)).shape.index
        (decorated σ (some t, none, some y)).sq w) = 4 := by
      rw [show (∑ w : Fin (σ.circles + 1), (decorated σ (some t, none, some y)).shape.index
          (decorated σ (some t, none, some y)).sq w) =
          ∑ w : Fin (σ.circles + 1), Fin.cases (motive := fun _ => ℕ) 0
            (fun w' : Fin σ.circles => σ.index t w') w from rfl, Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, zero_add]
      exact hrow t
    have hs4 : (∑ w : Fin (σ.circles + 1), termRow σ (some t, none, some y) b w) = 4 :=
      (Finset.sum_congr rfl (fun w _ => (hsq w).symm)).trans hsum4
    have hsl : ((∑ w : Fin (σ.circles + 1), termRow σ (some t, none, some y) b w : ℕ) : ℤ) =
        ((∑ w : Fin (σ.circles + 1), (decorated σ (some t, none, some y)).shape.index
          (decorated σ (some t, none, some y)).sq w : ℕ) : ℤ) +
          (choiceSign (b 0) + choiceSign (b 1) + choiceSign (b 2) + choiceSign (b 3)) :=
      sum_termRow_eq_add_choiceSign σ _ b hv
    omega

/-- `(t, x, y)` with one removed square and one removed circle is never rooted: the root would be
an old square `u ≠ t` meeting both new boundary circles, so both old boundary circles would be
removed. -/
private theorem rootInner_termRaw_sss (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hrow : ∀ s, ∑ w, σ.index s w = 4) (s₀ : Fin σ.squares)
    (h0u : ∀ s, s ≠ s₀ → σ.index s σ.left = 0 ∧ σ.index s σ.right = 0) (hLR : σ.left ≠ σ.right)
    (t : Fin σ.squares) (x y : Fin σ.circles) (b : Fin 4 → Bool)
    (hv : TermValid σ (some t, some x, some y) b)
    (hrs : removedSquares σ (some t, some x, some y) b = 1)
    (hrc : removedCircles σ (some t, some x, some y) b = 1) :
    RootInner (termRaw σ (some t, some x, some y) b) := by
  intro u hu1 hu2 _
  exfalso
  have hzero := (removedSquares_eq_one_iff σ hσ _ b).1 hrs
  have hsq : ∀ w : Fin σ.circles, (termRaw σ (some t, some x, some y) b).index t w =
      termRow σ (some t, some x, some y) b w :=
    fun w => termRaw_index_of_eq σ (some t, some x, some y) b rfl w
  have hne : ∀ (u' : Fin σ.squares) (w : Fin σ.circles), u' ≠ t →
      (termRaw σ (some t, some x, some y) b).index u' w = σ.index u' w :=
    fun u' w h => termRaw_index_of_ne σ (some t, some x, some y) b u' w h
  have hut : u ≠ t := by
    intro h
    rw [h] at hu1
    have := (hzero _).symm.trans ((hsq _).symm.trans hu1)
    omega
  have hux : σ.index u x = 1 := (hne u x hut).symm.trans hu1
  have huy : σ.index u y = 1 := (hne u y hut).symm.trans hu2
  -- all four choices are lowerings
  have hsl : ((∑ w : Fin σ.circles, termRow σ (some t, some x, some y) b w : ℕ) : ℤ) =
      ((∑ w : Fin σ.circles, σ.index t w : ℕ) : ℤ) +
        (choiceSign (b 0) + choiceSign (b 1) + choiceSign (b 2) + choiceSign (b 3)) :=
    sum_termRow_eq_add_choiceSign σ _ b hv
  have hs0 : (∑ w : Fin σ.circles, termRow σ (some t, some x, some y) b w) = 0 :=
    Finset.sum_eq_zero (fun w _ => hzero w)
  have hr4 := hrow t
  have hsg : choiceSign (b 0) = -1 ∧ choiceSign (b 1) = -1 ∧ choiceSign (b 2) = -1 ∧
      choiceSign (b 3) = -1 := by
    rcases choiceSign_eq_one_or_eq_neg_one (b 0) with h0 | ⟨h0, -⟩ <;>
    rcases choiceSign_eq_one_or_eq_neg_one (b 1) with h1 | ⟨h1, -⟩ <;>
    rcases choiceSign_eq_one_or_eq_neg_one (b 2) with h2 | ⟨h2, -⟩ <;>
    rcases choiceSign_eq_one_or_eq_neg_one (b 3) with h3 | ⟨h3, -⟩ <;> omega
  obtain ⟨hs0', hs1', hs2', hs3'⟩ := hsg
  -- the lowering at the old left boundary circle needs the root `s₀`
  have hD0 : ((decorated σ (some t, some x, some y)).dec 0 : ℕ) = (x : ℕ) := rfl
  have hD1 : ((decorated σ (some t, some x, some y)).dec 1 : ℕ) = (y : ℕ) := rfl
  have hD2 : ((decorated σ (some t, some x, some y)).dec 2 : ℕ) = (σ.left : ℕ) := rfl
  have hD3 : ((decorated σ (some t, some x, some y)).dec 3 : ℕ) = (σ.right : ℕ) := rfl
  have hLR' : (σ.left : ℕ) ≠ σ.right := fun h => hLR (Fin.ext h)
  have hL1 : 1 ≤ σ.index t σ.left := by
    have h := termRow_eq_add_of_valid σ _ b hv σ.left
    have hr : (decorated σ (some t, some x, some y)).shape.index
        (decorated σ (some t, some x, some y)).sq σ.left = σ.index t σ.left := rfl
    rw [hzero σ.left, hr, hD0, hD1, hD2, hD3, hs0', hs1', hs2', hs3'] at h
    split_ifs at h <;> first | contradiction | omega
  have ht0 : t = s₀ := by
    by_contra h
    have := (h0u t h).1
    omega
  have hu0 : u ≠ s₀ := fun h => hut (h.trans ht0.symm)
  obtain ⟨huL, huR⟩ := h0u u hu0
  have hxL : x ≠ σ.left := fun h => by rw [h] at hux; omega
  have hxR : x ≠ σ.right := fun h => by rw [h] at hux; omega
  have hyL : y ≠ σ.left := fun h => by rw [h] at huy; omega
  have hyR : y ≠ σ.right := fun h => by rw [h] at huy; omega
  have h2 : removedCircles σ (some t, some x, some y) b = 2 := by
    refine (removedCircles_eq_two_iff σ hσ _ b).2 ⟨hLR, ⟨fun u' => ?_, fun h => hxL h.symm,
      fun h => hyL h.symm⟩, ⟨fun u' => ?_, fun h => hxR h.symm, fun h => hyR h.symm⟩⟩
    · by_cases hu : u' = t
      · rw [hu]
        exact (hsq _).trans (hzero _)
      · exact (hne u' _ hu).trans (h0u u' (fun h => hu (h.trans ht0.symm))).1
    · by_cases hu : u' = t
      · rw [hu]
        exact (hsq _).trans (hzero _)
      · exact (hne u' _ hu).trans (h0u u' (fun h => hu (h.trans ht0.symm))).2
  omega

/-- **The first-order terms of a rooted shape have no inner pair at a root.** The shape `σ` is
admissible with exponent zero, its rows have sum four, and it is rooted at `s₀`. -/
private theorem rootInner_termRaw (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (h2e : GeometricWord.twiceExponent σ = 0) (hrow : ∀ s, ∑ w, σ.index s w = 4)
    (s₀ : Fin σ.squares) (h0L : σ.index s₀ σ.left = 1) (h0R : σ.index s₀ σ.right = 1)
    (h0u : ∀ s, s ≠ s₀ → σ.index s σ.left = 0 ∧ σ.index s σ.right = 0)
    (hLR : σ.left ≠ σ.right) (π : Pattern σ) (b : Fin 4 → Bool) (hv : TermValid σ π b)
    (heff : effTwice σ π b = -1) : RootInner (termRaw σ π b) := by
  rcases pattern_cases_of_effTwice_eq_neg_one σ hσ h2e π b hv heff with
    ⟨x, rfl | rfl⟩ | ⟨t, rfl, hrc⟩ | ⟨t, x, rfl | rfl, hrc⟩ | ⟨t, x, y, rfl, hrs, hrc⟩
  · exact rootInner_termRaw_nsn σ hσ x b
  · exact rootInner_termRaw_nns σ hσ x b
  · exact rootInner_termRaw_snn σ hσ hrow s₀ h0L h0R h0u hLR t b hv hrc
  · exact rootInner_termRaw_ssn σ hσ hrow hLR t x b hv hrc
  · exact rootInner_termRaw_sns σ hσ hrow hLR t x b hv hrc
  · exact rootInner_termRaw_sss σ hσ hrow s₀ h0u hLR t x y b hv hrs hrc

/-- **No inner pair at the root of a rooted first-order term.** The root row is not the
indicator of four circles: it has an entry two (terms decorating the first square with two
fresh circles) or sum two (the `M(1,1)`-type terms of the leaf). A square `t` with
`index t L = 1` is the root, the only square meeting `L`. -/
theorem seedFirstRooted_inner (l : ℕ) {j : Pattern (seedShape l) × (Fin 4 → Bool)}
    (hj : j ∈ seedFirstRooted l) (t : Fin (termFramed (seedShape l) j).toShape.squares)
    (hL : (termFramed (seedShape l) j).toShape.index t
      (termFramed (seedShape l) j).toShape.left = 1) :
    (∑ w, (termFramed (seedShape l) j).toShape.index t w) ≠ 4 ∨
      ∃ w, 1 < (termFramed (seedShape l) j).toShape.index t w := by
  obtain ⟨hj1, t₀, -, h2, h3⟩ := Finset.mem_filter.mp hj
  obtain ⟨-, hv, hnd, heff⟩ := Finset.mem_filter.mp hj1
  -- the filter's root is the only square meeting the left boundary circle
  have ht : t = t₀ := by
    by_contra hne
    have := (h3 t hne).1
    omega
  subst ht
  obtain ⟨s₀, h0L, h0R, h0u⟩ := seed_rooted l
  exact (termFramedEmbedding _ j.1 j.2 hnd).rootInner (rootInner_termRaw (seedShape l)
    (seed_admissible l) (seed_twiceExponent l) (seed_rowSum l) s₀ h0L h0R h0u
    (FramedShape.boundary_distinct _) j.1 j.2 hv heff) t hL h2 h3

/-! ### Term shapes of `g_l` -/

/-- Valid off-diagonal term shapes of `g_l` are admissible: the leaf is detached (`l = 0`), and
satisfies (Ci) (`l ≥ 1`). -/
private theorem admissible_termShape_seed (l : ℕ) (π : Pattern (seedShape l))
    (b : Fin 4 → Bool) (hv : TermValid (seedShape l) π b)
    (hnd : (decorated (seedShape l) π).shape.left ≠ (decorated (seedShape l) π).shape.right) :
    GeometricWord.Admissible (termShape (seedShape l) π b) := by
  cases l with
  | zero =>
    exact admissible_termShape_of_detach (seedShape 0) FramedShape.leaf_admissible leaf_detach
      π b hv hnd
  | succ k =>
    exact admissible_termShape_stem FramedShape.leaf FramedShape.leaf_admissible leaf_ci k
      π b hv hnd

private theorem termShape_seed_size_le (l : ℕ) (π : Pattern (seedShape l)) (b : Fin 4 → Bool) :
    (termShape (seedShape l) π b).squares + (termShape (seedShape l) π b).circles ≤
      3 * l + 7 := by
  have h1 := termShape_size_le (seedShape l) π b
  have h2 := seed_size l
  omega

/-- The leaf-rooted stem traversal, transferred to a term of `g_l`, has at most five exceptional
vertices. -/
private theorem termTraversal_seed_exceptionalCount_le (l : ℕ) (π : Pattern (seedShape l))
    (b : Fin 4 → Bool) :
    (termTraversal (seedShape l) (GeometricWord.stemTraversal FramedShape.leaf
      GeometricWord.leafTraversal l) π b).exceptionalCount ≤ 5 :=
  (termTraversal_exceptionalCount_le (seedShape l)
    (GeometricWord.stemTraversal FramedShape.leaf GeometricWord.leafTraversal l) π b).trans
      (Nat.add_le_add_right (GeometricWord.stem_leafTraversal_spec l).1.le 5)

/-- The leaf-rooted stem traversal, transferred to a term of `g_l`, has at most nine roots. -/
private theorem termTraversal_seed_roots_card_le (l : ℕ) (π : Pattern (seedShape l))
    (b : Fin 4 → Bool) :
    (termTraversal (seedShape l) (GeometricWord.stemTraversal FramedShape.leaf
      GeometricWord.leafTraversal l) π b).roots.card ≤ 9 :=
  (termTraversal_roots_card_le (seedShape l)
    (GeometricWord.stemTraversal FramedShape.leaf GeometricWord.leafTraversal l) π b).trans
      (Nat.add_le_add_right (GeometricWord.stem_leafTraversal_spec l).2 8)

/-- A term of `g_l` with `effTwice ≤ e` whenever it is valid and off-diagonal has
`|c| w(term) ≤ 4⁴ (6!)² √2 γ^{l/2} d^{e/2}`. -/
private theorem seed_termMass_le {γ : ℝ} (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (l : ℕ) (π : Pattern (seedShape l)) (b : Fin 4 → Bool) (e : ℤ)
    (he : TermValid (seedShape l) π b →
      (decorated (seedShape l) π).shape.left ≠ (decorated (seedShape l) π).shape.right →
        effTwice (seedShape l) π b ≤ e) :
    |termCoeff (seedShape l) d m π b| *
        GeometricWord.shapeWeight d γ (termShape (seedShape l) π b) ≤
      ((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 * Real.sqrt 2 *
        γ ^ ((l : ℝ) / 2) * (d : ℝ) ^ ((e : ℝ) / 2) := by
  have key := termMass_le (seedShape l) (seed_index_le l) hd hm hγ0 hγ1 π b e he
  have hsq : (((seedShape l).squares : ℝ) - 1) / 2 = (l : ℝ) / 2 := by
    rw [seed_squares]
    push_cast
    ring
  rw [seed_hermiteFactorialWeight, hsq, Nat.cast_ofNat] at key
  exact key

/-! ### Bounds for the first-order terms -/

/-- First-order terms are admissible: the leaf is detached and satisfies (Ci), so every valid
off-diagonal term shape of `P g_l` is admissible, and so is its renumbering `τ_j`. -/
theorem seedFirst_admissible (l : ℕ) {j : Pattern (seedShape l) × (Fin 4 → Bool)}
    (hj : j ∈ seedFirst l) : GeometricWord.Admissible (termFramed (seedShape l) j).toShape := by
  obtain ⟨hv, hnd, -⟩ := (Finset.mem_filter.mp hj).2
  exact ((termShape (seedShape l) j.1 j.2).toFramedIso
    (termShape_left_ne_right _ _ _ hnd)).symm.admissible
      (admissible_termShape_seed l j.1 j.2 hv hnd)

theorem seedFirst_activeDegree_le (l : ℕ) {j : Pattern (seedShape l) × (Fin 4 → Bool)}
    (hj : j ∈ seedFirst l) (x : (termFramed (seedShape l) j).toShape.Vertex) :
    GeometricWord.activeDegree (termFramed (seedShape l) j).toShape x ≤ 8 := by
  have hnd := (Finset.mem_filter.mp hj).2.2.1
  exact ((termShape (seedShape l) j.1 j.2).toFramedIso
    (termShape_left_ne_right _ _ _ hnd)).symm.activeDegree_le
    (termShape_activeDegree_le (seedShape l) (seed_activeDegree_le l) j.1 j.2) x

theorem seedFirst_index_le (l : ℕ) {j : Pattern (seedShape l) × (Fin 4 → Bool)}
    (hj : j ∈ seedFirst l) (s : Fin (termFramed (seedShape l) j).toShape.squares)
    (c : Fin (termFramed (seedShape l) j).toShape.circles) :
    (termFramed (seedShape l) j).toShape.index s c ≤ 6 := by
  have hnd := (Finset.mem_filter.mp hj).2.2.1
  exact ((termShape (seedShape l) j.1 j.2).toFramedIso
    (termShape_left_ne_right _ _ _ hnd)).symm.index_le
    (termShape_index_le (seedShape l) (seed_index_le l) j.1 j.2) s c

theorem seedFirst_size_le (l : ℕ) {j : Pattern (seedShape l) × (Fin 4 → Bool)}
    (hj : j ∈ seedFirst l) :
    (termFramed (seedShape l) j).squares + ((termFramed (seedShape l) j).interior + 2) ≤
      3 * l + 7 := by
  have hnd := (Finset.mem_filter.mp hj).2.2.1
  have h := BipartiteShape.toFramed_circles (termShape (seedShape l) j.1 j.2)
    (termShape_left_ne_right _ _ _ hnd)
  change (termShape (seedShape l) j.1 j.2).squares +
    (termShape (seedShape l) j.1 j.2).toFramed.toShape.circles ≤ 3 * l + 7
  rw [h]
  exact termShape_seed_size_le l j.1 j.2

/-- The traversal of `τ_j`: the leaf-rooted stem traversal, transferred to the term
(`termTraversal`), transported along `toFramedIso`. -/
noncomputable def seedFirstTraversal (l : ℕ) {j : Pattern (seedShape l) × (Fin 4 → Bool)}
    (hj : j ∈ seedFirst l) : GeometricWord.Traversal (termFramed (seedShape l) j).toShape :=
  (termTraversal (seedShape l)
      (GeometricWord.stemTraversal FramedShape.leaf GeometricWord.leafTraversal l) j.1 j.2).ofIso
    ((termShape (seedShape l) j.1 j.2).toFramedIso
      (termShape_left_ne_right _ _ _ (Finset.mem_filter.mp hj).2.2.1)).symm

theorem seedFirstTraversal_exceptionalCount_le (l : ℕ)
    {j : Pattern (seedShape l) × (Fin 4 → Bool)} (hj : j ∈ seedFirst l) :
    (seedFirstTraversal l hj).exceptionalCount ≤ 5 := by
  have h1 := GeometricWord.Traversal.ofIso_exceptionalCount_le
    (termTraversal (seedShape l)
      (GeometricWord.stemTraversal FramedShape.leaf GeometricWord.leafTraversal l) j.1 j.2)
    ((termShape (seedShape l) j.1 j.2).toFramedIso
      (termShape_left_ne_right _ _ _ (Finset.mem_filter.mp hj).2.2.1)).symm
  exact h1.trans (termTraversal_seed_exceptionalCount_le l j.1 j.2)

theorem seedFirstTraversal_roots_card_le (l : ℕ)
    {j : Pattern (seedShape l) × (Fin 4 → Bool)} (hj : j ∈ seedFirst l) :
    (seedFirstTraversal l hj).roots.card ≤ 9 := by
  have h1 := GeometricWord.Traversal.ofIso_roots_card_le
    (termTraversal (seedShape l)
      (GeometricWord.stemTraversal FramedShape.leaf GeometricWord.leafTraversal l) j.1 j.2)
    ((termShape (seedShape l) j.1 j.2).toFramedIso
      (termShape_left_ne_right _ _ _ (Finset.mem_filter.mp hj).2.2.1)).symm
  exact h1.trans (termTraversal_seed_roots_card_le l j.1 j.2)

/-- First-order mass: `|c_j| w(τ_j) ≤ 4⁴ (6!)² √2 γ^{l/2} d^{-1/2}` (`g_l` has indices at most two
and Hermite factorial weight two, and `effTwice = −1`). -/
theorem seedFirst_mass_le (l : ℕ) {j : Pattern (seedShape l) × (Fin 4 → Bool)}
    (hj : j ∈ seedFirst l) {γ : ℝ} (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    |termCoeff (seedShape l) d m j.1 j.2| *
        GeometricWord.shapeWeight d γ (termFramed (seedShape l) j).toShape ≤
      ((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 * Real.sqrt 2 *
        γ ^ ((l : ℝ) / 2) * (d : ℝ) ^ (-1 / 2 : ℝ) := by
  have hmem := (Finset.mem_filter.mp hj).2
  have key := seed_termMass_le hd hm hγ0 hγ1 l j.1 j.2 (-1) (fun _ _ => hmem.2.2.le)
  have he : (((-1 : ℤ) : ℝ) / 2) = (-1 / 2 : ℝ) := by push_cast; ring
  rw [he] at key
  have hw := Iso.shapeWeight_eq ((termShape (seedShape l) j.1 j.2).toFramedIso
    (termShape_left_ne_right _ _ _ hmem.2.1)) d γ
  rw [termFramed, hw]
  exact key

/-! ### The second-order terms -/

/-- Index of the second-order rest of `F_l`: pattern terms (each with its transpose) and the
coefficient defects (`g_l`; for `l ≥ 1` also `g_{l−1}` twice). -/
abbrev SeedTerm (l : ℕ) := (Pattern (seedShape l) × (Fin 4 → Bool) × Bool) ⊕ Option Bool

/-- The shapes of the second-order terms of `F_l`: the pattern terms of `g_l` and their transposes,
then `g_l` and two copies of `g_{l−1}`. -/
noncomputable def seedTermShape (l : ℕ) : SeedTerm l → BipartiteShape
  | .inl (π, b, true) => termShape (seedShape l) π b
  | .inl (π, b, false) => (termShape (seedShape l) π b).transpose
  | .inr none => seedShape l
  | .inr (some _) => seedShape (l - 1)

/-- The coefficients of the second-order terms of `F_l`: half the coefficient of each pattern term
off `seedLeading l ∪ seedFirst l` (zero on it), then the defect of the first leading coefficient on
`g_l` and of the second on each copy of `g_{l−1}` (zero for `l = 0`). -/
noncomputable def seedTermCoeff (d m : ℕ) (γ : ℝ) (l : ℕ) : SeedTerm l → ℝ
  | .inl (π, b, _) => if (π, b) ∈ seedLeading l ∪ seedFirst l then 0
      else termCoeff (seedShape l) d m π b / 2
  | .inr none => ((((d - (2 * l + 3)).descFactorial 2 : ℕ) : ℝ) +
      2 * ((m - (l + 1) : ℕ) : ℝ)) / (d : ℝ) ^ 2 - (1 + γ)
  | .inr (some _) => if l = 0 then 0 else
      ((((m - l) * (d - (2 * l + 1)).descFactorial 2 : ℕ) : ℝ) / (d : ℝ) ^ 4) - γ / 2

/-- Traversals of the second-order seed terms (the leaf-rooted stem traversal, transferred). -/
noncomputable def seedTermTraversal (l : ℕ) :
    ∀ i : SeedTerm l, GeometricWord.Traversal (seedTermShape l i)
  | .inl (π, b, true) => termTraversal (seedShape l)
      (GeometricWord.stemTraversal FramedShape.leaf GeometricWord.leafTraversal l) π b
  | .inl (π, b, false) => (termTraversal (seedShape l)
      (GeometricWord.stemTraversal FramedShape.leaf GeometricWord.leafTraversal l) π b).transpose
  | .inr none => GeometricWord.stemTraversal FramedShape.leaf GeometricWord.leafTraversal l
  | .inr (some _) =>
      GeometricWord.stemTraversal FramedShape.leaf GeometricWord.leafTraversal (l - 1)

/-- The traversals of the second-order seed terms have at most five exceptional vertices: the
leaf-rooted stem traversal has none, a pattern term adds at most five, and transposition keeps
the count. -/
theorem seedTermTraversal_exceptionalCount_le (l : ℕ) (i : SeedTerm l) :
    (seedTermTraversal l i).exceptionalCount ≤ 5 := by
  have hT : ∀ k, (GeometricWord.stemTraversal FramedShape.leaf
      GeometricWord.leafTraversal k).exceptionalCount ≤ 0 :=
    fun k => (GeometricWord.stem_leafTraversal_spec k).1.le
  rcases i with ⟨π, b, _ | _⟩ | _ | _
  · exact (GeometricWord.Traversal.exceptionalCount_transpose _).trans_le
      (termTraversal_seed_exceptionalCount_le l π b)
  · exact termTraversal_seed_exceptionalCount_le l π b
  · exact (hT l).trans (Nat.zero_le 5)
  · exact (hT (l - 1)).trans (Nat.zero_le 5)

theorem seedTermTraversal_roots_card_le (l : ℕ) (i : SeedTerm l) :
    (seedTermTraversal l i).roots.card ≤ 9 := by
  rcases i with ⟨π, b, _ | _⟩ | _ | _
  · exact termTraversal_seed_roots_card_le l π b
  · exact termTraversal_seed_roots_card_le l π b
  · exact (GeometricWord.stem_leafTraversal_spec l).2.trans (by norm_num)
  · exact (GeometricWord.stem_leafTraversal_spec (l - 1)).2.trans (by norm_num)

/-- The second-order seed terms have active degree at most eight: `g_l` has active degree at
most four, and a pattern term adds at most four. -/
theorem seedTermShape_activeDegree_le (l : ℕ) (i : SeedTerm l)
    (x : (seedTermShape l i).Vertex) : GeometricWord.activeDegree (seedTermShape l i) x ≤ 8 := by
  rcases i with ⟨π, b, _ | _⟩ | _ | _
  · exact (GeometricWord.activeDegree_transpose (termShape (seedShape l) π b) x).trans_le
      (termShape_activeDegree_le (seedShape l) (seed_activeDegree_le l) π b x)
  · exact termShape_activeDegree_le (seedShape l) (seed_activeDegree_le l) π b x
  · exact (seed_activeDegree_le l x).trans (by norm_num)
  · exact (seed_activeDegree_le (l - 1) x).trans (by norm_num)

theorem seedTermShape_index_le (l : ℕ) (i : SeedTerm l) (s : Fin (seedTermShape l i).squares)
    (c : Fin (seedTermShape l i).circles) : (seedTermShape l i).index s c ≤ 6 := by
  rcases i with ⟨π, b, _ | _⟩ | _ | _
  · exact termShape_index_le (seedShape l) (seed_index_le l) π b s c
  · exact termShape_index_le (seedShape l) (seed_index_le l) π b s c
  · exact (seed_index_le l s c).trans (by norm_num)
  · exact (seed_index_le (l - 1) s c).trans (by norm_num)

theorem seedTermShape_size_le (l : ℕ) (i : SeedTerm l) :
    (seedTermShape l i).squares + (seedTermShape l i).circles ≤ 3 * l + 7 := by
  rcases i with ⟨π, b, _ | _⟩ | _ | _
  · exact termShape_seed_size_le l π b
  · exact termShape_seed_size_le l π b
  · exact (seed_size l).le.trans (by omega)
  · exact (seed_size (l - 1)).le.trans (by omega)

/-- A pattern term with a nonzero second-order coefficient is valid and off-diagonal. -/
private theorem valid_of_seedTermCoeff_ne_zero {d m : ℕ} {γ : ℝ} (l : ℕ)
    (π : Pattern (seedShape l)) (b : Fin 4 → Bool) (c : Bool)
    (hi : seedTermCoeff d m γ l (.inl (π, b, c)) ≠ 0) :
    TermValid (seedShape l) π b ∧
      (decorated (seedShape l) π).shape.left ≠ (decorated (seedShape l) π).shape.right := by
  have hc : termCoeff (seedShape l) d m π b ≠ 0 := by
    intro h0
    apply hi
    simp only [seedTermCoeff, h0, zero_div, ite_self]
  exact termValid_and_left_ne_right_of_termCoeff_ne_zero _ π b hc

/-- The second-order seed terms with a nonzero coefficient are admissible: such pattern terms
are valid and off-diagonal, hence admissible since the leaf is detached and satisfies (Ci);
transposes of admissible shapes and the stems `g_l` are admissible. -/
theorem seedTermShape_admissible {d m : ℕ} {γ : ℝ} (l : ℕ) (i : SeedTerm l)
    (hi : seedTermCoeff d m γ l i ≠ 0) : GeometricWord.Admissible (seedTermShape l i) := by
  rcases i with ⟨π, b, _ | _⟩ | _ | _
  · obtain ⟨hv, hnd⟩ := valid_of_seedTermCoeff_ne_zero l π b false hi
    exact GeometricWord.admissible_transpose (admissible_termShape_seed l π b hv hnd)
  · obtain ⟨hv, hnd⟩ := valid_of_seedTermCoeff_ne_zero l π b true hi
    exact admissible_termShape_seed l π b hv hnd
  · exact seed_admissible l
  · exact seed_admissible (l - 1)

/-! ### Mass of the second-order terms -/

/-- Valid off-diagonal terms of `P g_l` off `seedLeading l` are not leading (the wrap criterion
for `l ≥ 1`, the rooted criterion at the leaf's square for `l = 0`). -/
private theorem not_isLeading_of_not_mem_seedLeading (l : ℕ) (π : Pattern (seedShape l))
    (b : Fin 4 → Bool) (hv : TermValid (seedShape l) π b)
    (hnd : (decorated (seedShape l) π).shape.left ≠ (decorated (seedShape l) π).shape.right)
    (hmem : (π, b) ∉ seedLeading l) : ¬IsLeading (seedShape l) π b := by
  cases l with
  | zero =>
    exact fun h => hmem ((isLeading_rooted_iff FramedShape.leaf FramedShape.leaf_admissible
      ⟨0, by decide⟩ leaf_index_left leaf_index_right leaf_index_other leaf_inner π b hv
      hnd).mp h)
  | succ l =>
    exact fun h => hmem ((isLeading_wrap_iff (FramedShape.stem l FramedShape.leaf)
      (seed_admissible (l + 1)) π b hv).mp h)

/-- Valid off-diagonal terms of `P g_l` off `seedLeading l ∪ seedFirst l` have
`effTwice ≤ 2e(g_l) − 2 = −2`. -/
private theorem effTwice_le_neg_two_of_not_mem (l : ℕ) (π : Pattern (seedShape l))
    (b : Fin 4 → Bool) (hmem : (π, b) ∉ seedLeading l ∪ seedFirst l)
    (hv : TermValid (seedShape l) π b)
    (hnd : (decorated (seedShape l) π).shape.left ≠ (decorated (seedShape l) π).shape.right) :
    effTwice (seedShape l) π b ≤ -2 := by
  rw [Finset.mem_union, not_or] at hmem
  have h1 := effTwice_le_of_not_leading (seedShape l) (seed_admissible l) π b hv
    (not_isLeading_of_not_mem_seedLeading l π b hv hnd hmem.1)
  rw [seed_twiceExponent] at h1
  have h2 : effTwice (seedShape l) π b ≠ -1 := fun h =>
    hmem.2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem.1⟩, hv, hnd, h⟩)
  omega

/-- One second-order pattern term of `P g_l` (or its transpose): `|c / 2| w ≤ 10⁸ γ^{l/2} d⁻¹`
(`effTwice ≤ −2`). -/
private theorem seedTerm_pattern_mass_le {d m : ℕ} {γ : ℝ} (l : ℕ) (hd : 1 ≤ (d : ℝ))
    (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (a : Pattern (seedShape l) × (Fin 4 → Bool) × Bool) :
    |seedTermCoeff d m γ l (Sum.inl a)| *
        GeometricWord.shapeWeight d γ (seedTermShape l (Sum.inl a)) ≤
      10 ^ 8 * (γ ^ ((l : ℝ) / 2) * (d : ℝ)⁻¹) := by
  obtain ⟨π, b, flag⟩ := a
  have hGD : 0 ≤ γ ^ ((l : ℝ) / 2) * (d : ℝ)⁻¹ := by positivity
  have hw : GeometricWord.shapeWeight d γ (seedTermShape l (Sum.inl (π, b, flag))) =
      GeometricWord.shapeWeight d γ (termShape (seedShape l) π b) := by
    cases flag
    · exact GeometricWord.shapeWeight_transpose d γ _
    · rfl
  rw [hw]
  dsimp only [seedTermCoeff]
  split_ifs with hmem
  · rw [abs_zero, zero_mul]
    positivity
  · have key := seed_termMass_le hd hm hγ0 hγ1 l π b (-2)
      (effTwice_le_neg_two_of_not_mem l π b hmem)
    have e2 : ((-2 : ℤ) : ℝ) / 2 = -1 := by norm_num
    rw [e2, Real.rpow_neg_one] at key
    have hK : ((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 * Real.sqrt 2 ≤
        2 * 10 ^ 8 := by
      have h6 : (2 + 4).factorial = 720 := rfl
      have hs : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      have e : ((2 + 2 : ℕ) : ℝ) ^ 4 * ((720 : ℕ) : ℝ) ^ 2 = 132710400 := by norm_num
      rw [h6, e]
      calc (132710400 : ℝ) * Real.sqrt 2 ≤ 132710400 * (3 / 2) :=
            mul_le_mul_of_nonneg_left hs (by norm_num)
        _ ≤ 2 * 10 ^ 8 := by norm_num
    generalize ((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 * Real.sqrt 2 = K
      at key hK
    rw [abs_div, abs_two, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    generalize |termCoeff (seedShape l) d m π b| *
      GeometricWord.shapeWeight d γ (termShape (seedShape l) π b) = c at key ⊢
    generalize γ ^ ((l : ℝ) / 2) = G at key hGD ⊢
    generalize (d : ℝ)⁻¹ = D at key hGD ⊢
    have h1 : K * (G * D) ≤ 2 * 10 ^ 8 * (G * D) := mul_le_mul_of_nonneg_right hK hGD
    linarith

/-- **Second-order mass of one level.** The second-order terms of `F_l` have mass at most
`C (l+2)³ γ^{l/2} d⁻¹` whenever `C (l + 1) ≤ d`: valid off-diagonal terms off
`seedLeading ∪ seedFirst` have `effTwice ≤ −2`, and the defects are `O((l+1)/d)`. -/
theorem seedTerm_mass_le : ∃ C : ℝ, 0 < C ∧ ∀ {d m : ℕ} {γ : ℝ} (l : ℕ),
    (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 → C * ((l : ℝ) + 1) ≤ d →
    ∑ i : SeedTerm l, |seedTermCoeff d m γ l i| *
        GeometricWord.shapeWeight d γ (seedTermShape l i) ≤
      C * ((l : ℝ) + 2) ^ 3 * γ ^ ((l : ℝ) / 2) * (d : ℝ)⁻¹ := by
  refine ⟨10 ^ 11, by norm_num, ?_⟩
  intro d m γ l hcal hγ hγ1 hd
  have hN1 : (1 : ℝ) ≤ (l : ℝ) + 2 := by linarith
  have hx : 300 * ((l : ℝ) + 2) ≤ d := by linarith
  have hx1 : (1 : ℝ) ≤ d := by linarith
  have hx0 : (0 : ℝ) < d := by linarith
  have hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2 := (div_eq_iff (pow_pos hx0 2).ne').mp hcal
  have hγ0 : 0 < γ := by linarith
  have hγ1' : γ ≤ 1 := by linarith
  have hX0 : 0 ≤ γ ^ ((l : ℝ) / 2) * (d : ℝ)⁻¹ := by positivity
  have hsqrt : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  -- the pattern terms
  have hS : ∑ a : Pattern (seedShape l) × (Fin 4 → Bool) × Bool,
      |seedTermCoeff d m γ l (Sum.inl a)| *
        GeometricWord.shapeWeight d γ (seedTermShape l (Sum.inl a)) ≤
      (Fintype.card (Pattern (seedShape l) × (Fin 4 → Bool) × Bool) : ℝ) *
        (10 ^ 8 * (γ ^ ((l : ℝ) / 2) * (d : ℝ)⁻¹)) := by
    calc _ ≤ ∑ _a : Pattern (seedShape l) × (Fin 4 → Bool) × Bool,
          10 ^ 8 * (γ ^ ((l : ℝ) / 2) * (d : ℝ)⁻¹) :=
          Finset.sum_le_sum fun a _ => seedTerm_pattern_mass_le l hx1 hm hγ0 hγ1' a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- counting: `#(Pattern g_l × 2⁴ × 2) = 32 (l+2)(2l+4)²`
  have hcard : (Fintype.card (Pattern (seedShape l) × (Fin 4 → Bool) × Bool) : ℝ) ≤
      128 * ((l : ℝ) + 2) ^ 3 := by
    have h : Fintype.card (Pattern (seedShape l) × (Fin 4 → Bool) × Bool) =
        128 * (l + 2) ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_bool, seed_squares, seed_circles]
      ring
    have h' : (Fintype.card (Pattern (seedShape l) × (Fin 4 → Bool) × Bool) : ℝ) =
        128 * ((l : ℝ) + 2) ^ 3 := by
      rw [h]
      norm_num
    exact h'.le
  -- the defect on `g_l`
  have hnone : |seedTermCoeff d m γ l (Sum.inr none)| *
      GeometricWord.shapeWeight d γ (seedTermShape l (Sum.inr none)) ≤
        20 * ((l : ℝ) + 2) * (γ ^ ((l : ℝ) / 2) * (d : ℝ)⁻¹) := by
    have hdef := abs_wrap_coeff_one_sub_le (a := 2 * l + 3) (s := l + 1) hm hγ hN1
      (by push_cast; linarith) (by push_cast; linarith) hx
    have hγl : γ ^ (((l : ℝ) + 1) / 2) ≤ γ ^ ((l : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1' (by linarith)
    have hW : γ ^ (((l : ℝ) + 1) / 2) * Real.sqrt 2 ≤ γ ^ ((l : ℝ) / 2) * (3 / 2) :=
      mul_le_mul hγl hsqrt (by positivity) (by positivity)
    have hNX : 0 ≤ ((l : ℝ) + 2) * (γ ^ ((l : ℝ) / 2) * (d : ℝ)⁻¹) := by positivity
    dsimp only [seedTermCoeff, seedTermShape]
    rw [seed_shapeWeight]
    calc _ ≤ 13 * ((l : ℝ) + 2) / d * (γ ^ ((l : ℝ) / 2) * (3 / 2)) :=
          mul_le_mul hdef hW (by positivity) (by positivity)
      _ = 39 / 2 * (((l : ℝ) + 2) * (γ ^ ((l : ℝ) / 2) * (d : ℝ)⁻¹)) := by ring
      _ ≤ 20 * ((l : ℝ) + 2) * (γ ^ ((l : ℝ) / 2) * (d : ℝ)⁻¹) := by linarith
  -- the defect on `g_{l−1}` (zero at the leaf)
  have hsome : ∀ c : Bool, |seedTermCoeff d m γ l (Sum.inr (some c))| *
      GeometricWord.shapeWeight d γ (seedTermShape l (Sum.inr (some c))) ≤
        6 * ((l : ℝ) + 2) * (γ ^ ((l : ℝ) / 2) * (d : ℝ)⁻¹) := by
    intro c
    have hB : 0 ≤ 6 * ((l : ℝ) + 2) * (γ ^ ((l : ℝ) / 2) * (d : ℝ)⁻¹) := by positivity
    dsimp only [seedTermCoeff, seedTermShape]
    split_ifs with hl
    · rw [abs_zero, zero_mul]
      exact hB
    · have hdef := abs_wrap_coeff_two_sub_le (a := 2 * l + 1) (s := l) hm hγ hγ1' hN1
        (by push_cast; linarith) (by linarith) hx
      have hl1 : ((l - 1 : ℕ) : ℝ) + 1 = l := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hl), Nat.cast_one]
        ring
      rw [seed_shapeWeight, hl1]
      calc _ ≤ 4 * ((l : ℝ) + 2) / d * (γ ^ ((l : ℝ) / 2) * (3 / 2)) :=
            mul_le_mul hdef (mul_le_mul_of_nonneg_left hsqrt (by positivity))
              (by positivity) (by positivity)
        _ = 6 * ((l : ℝ) + 2) * (γ ^ ((l : ℝ) / 2) * (d : ℝ)⁻¹) := by ring
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool]
  have hN3 : (l : ℝ) + 2 ≤ ((l : ℝ) + 2) ^ 3 := le_self_pow₀ hN1 (by norm_num)
  have e1 := mul_le_mul_of_nonneg_right hcard (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 8) hX0)
  have e2 := mul_le_mul_of_nonneg_right hN3 hX0
  have e3 : 0 ≤ ((l : ℝ) + 2) ^ 3 * (γ ^ ((l : ℝ) / 2) * (d : ℝ)⁻¹) := by positivity
  linarith [hsome true, hsome false]

/-! ### The first-order split -/

/-- `F_l` from the expansion of `P g_l`: the coefficient defects on `g_l` and `g_{l−1}` (zero for
`l = 0`) plus the pattern terms off `seedLeading l` (the rooted expansion at the leaf, the MP
recurrence at `stem (l−1) leaf`; `g_{l−1}` is symmetric). -/
private theorem mpResidual_seed_eq_expansion (v : Fin m → Fin d → ℝ) (γ : ℝ) (l : ℕ) :
    mpResidual v γ (fun n => (seedShape n).matrix v) l =
      seedTermCoeff d m γ l (.inr none) • (seedShape l).matrix v +
        (2 * seedTermCoeff d m γ l (.inr (some true))) • (seedShape (l - 1)).matrix v +
        ∑ j ∈ Finset.univ \ seedLeading l,
          termCoeff (seedShape l) d m j.1 j.2 • (termShape (seedShape l) j.1 j.2).matrix v := by
  rcases l with _ | k
  · have h := offdiagLiftConstraint_rooted_eq FramedShape.leaf ⟨0, by decide⟩ leaf_index_left
      leaf_index_right leaf_index_other v
    have hz : seedTermCoeff d m γ 0 (.inr (some true)) = 0 := by
      simp only [seedTermCoeff, ite_true]
    rw [hz, mul_zero, zero_smul, add_zero]
    show offdiagLiftConstraint v (FramedShape.leaf.toShape.matrix v) -
        FramedShape.leaf.wrap.toShape.matrix v - (1 + γ) • FramedShape.leaf.toShape.matrix v =
      ((((((d - (FramedShape.leaf.interior + 2)).descFactorial 2 : ℕ) : ℝ) +
          2 * ((m - FramedShape.leaf.squares : ℕ) : ℝ)) / (d : ℝ) ^ 2) - (1 + γ)) •
          FramedShape.leaf.toShape.matrix v +
        ∑ j ∈ Finset.univ \ rootedLeading FramedShape.leaf ⟨0, by decide⟩,
          termCoeff FramedShape.leaf.toShape d m j.1 j.2 •
            (termShape FramedShape.leaf.toShape j.1 j.2).matrix v
    rw [h]
    module
  · have hsq : (FramedShape.stem k FramedShape.leaf).squares = k + 1 := by
      rw [FramedShape.stem_squares]
      rfl
    have hint := stem_leaf_interior k
    have hc1 : seedTermCoeff d m γ (k + 1) (.inr none) =
        ((((d - ((FramedShape.stem k FramedShape.leaf).interior + 4)).descFactorial 2 : ℕ) : ℝ) +
            2 * ((m - ((FramedShape.stem k FramedShape.leaf).squares + 1) : ℕ) : ℝ)) /
          (d : ℝ) ^ 2 - (1 + γ) := by
      rw [hint, hsq, show 2 * k + 1 + 4 = 2 * (k + 1) + 3 by ring]
      rfl
    have hc2 : seedTermCoeff d m γ (k + 1) (.inr (some true)) =
        ((((m - (FramedShape.stem k FramedShape.leaf).squares) *
            (d - ((FramedShape.stem k FramedShape.leaf).interior + 2)).descFactorial 2 : ℕ) : ℝ) /
          (d : ℝ) ^ 4) - γ / 2 := by
      have h0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      rw [hint, hsq, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring]
      simp only [seedTermCoeff, h0, ite_false]
    rw [hc1, hc2]
    have h := offdiagLiftConstraint_wrap_eq (FramedShape.stem k FramedShape.leaf) v
    have hs := (FramedShape.stem_leaf_matrix_isSymm k v).eq
    show offdiagLiftConstraint v ((FramedShape.stem k FramedShape.leaf).wrap.toShape.matrix v) -
        (FramedShape.stem k FramedShape.leaf).wrap.wrap.toShape.matrix v -
        (1 + γ) • (FramedShape.stem k FramedShape.leaf).wrap.toShape.matrix v -
        γ • (FramedShape.stem k FramedShape.leaf).toShape.matrix v =
      _ • (FramedShape.stem k FramedShape.leaf).wrap.toShape.matrix v +
        _ • (FramedShape.stem k FramedShape.leaf).toShape.matrix v +
        ∑ j ∈ Finset.univ \ wrapLeading (FramedShape.stem k FramedShape.leaf),
          termCoeff (FramedShape.stem k FramedShape.leaf).wrap.toShape d m j.1 j.2 •
            (termShape (FramedShape.stem k FramedShape.leaf).wrap.toShape j.1 j.2).matrix v
    rw [h, hs]
    module

/-- A symmetric combination is the combination of the symmetrized terms. -/
private theorem sum_smul_eq_sum_smul_half_add_transpose {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (M : ι → Mat d) (h : (∑ j ∈ s, a j • M j).IsSymm) :
    ∑ j ∈ s, a j • M j = ∑ j ∈ s, a j • ((1 / 2 : ℝ) • (M j + (M j)ᵀ)) := by
  have ht : (∑ j ∈ s, a j • M j)ᵀ = ∑ j ∈ s, a j • (M j)ᵀ := by
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ => Matrix.transpose_smul (a j) (M j)
  calc ∑ j ∈ s, a j • M j
      = (1 / 2 : ℝ) • (∑ j ∈ s, a j • M j + (∑ j ∈ s, a j • M j)ᵀ) := by
        rw [h.eq]
        module
    _ = ∑ j ∈ s, a j • ((1 / 2 : ℝ) • (M j + (M j)ᵀ)) := by
        rw [ht, ← Finset.sum_add_distrib, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by module

/-- The second-order combination: the symmetrized pattern terms off `seedLeading l ∪ seedFirst l`
and the coefficient defects on `g_l` and (twice) `g_{l−1}`. -/
private theorem sum_seedTerm_eq (v : Fin m → Fin d → ℝ) (γ : ℝ) (l : ℕ) :
    ∑ i : SeedTerm l, seedTermCoeff d m γ l i • (seedTermShape l i).matrix v =
      ∑ j ∈ (Finset.univ \ seedLeading l) \ seedFirst l, termCoeff (seedShape l) d m j.1 j.2 •
          ((1 / 2 : ℝ) • ((termShape (seedShape l) j.1 j.2).matrix v +
            ((termShape (seedShape l) j.1 j.2).matrix v)ᵀ)) +
        (seedTermCoeff d m γ l (.inr none) • (seedShape l).matrix v +
          (2 * seedTermCoeff d m γ l (.inr (some true))) • (seedShape (l - 1)).matrix v) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool]
  congr 1
  · rw [← (Equiv.prodAssoc (Pattern (seedShape l)) (Fin 4 → Bool) Bool).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [← Finset.sum_sdiff (Finset.subset_univ ((Finset.univ \ seedLeading l) \ seedFirst l)),
      Finset.sum_eq_zero, zero_add]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hn : j ∉ seedLeading l ∪ seedFirst l := by
        rw [Finset.mem_sdiff, Finset.mem_sdiff] at hj
        rw [Finset.mem_union]
        tauto
      have e1 : seedTermCoeff d m γ l
          (.inl ((Equiv.prodAssoc (Pattern (seedShape l)) (Fin 4 → Bool) Bool) (j, true))) =
          termCoeff (seedShape l) d m j.1 j.2 / 2 := ite_eq_right hn
      have e2 : seedTermCoeff d m γ l
          (.inl ((Equiv.prodAssoc (Pattern (seedShape l)) (Fin 4 → Bool) Bool) (j, false))) =
          termCoeff (seedShape l) d m j.1 j.2 / 2 := ite_eq_right hn
      rw [e1, e2]
      show (termCoeff (seedShape l) d m j.1 j.2 / 2) • (termShape (seedShape l) j.1 j.2).matrix v +
          (termCoeff (seedShape l) d m j.1 j.2 / 2) •
            (termShape (seedShape l) j.1 j.2).transpose.matrix v = _
      rw [matrix_transpose]
      module
    · intro j hj
      have hm : j ∈ seedLeading l ∪ seedFirst l := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_union]
        tauto
      have e1 : seedTermCoeff d m γ l
          (.inl ((Equiv.prodAssoc (Pattern (seedShape l)) (Fin 4 → Bool) Bool) (j, true))) = 0 :=
        ite_eq_left hm
      have e2 : seedTermCoeff d m γ l
          (.inl ((Equiv.prodAssoc (Pattern (seedShape l)) (Fin 4 → Bool) Bool) (j, false))) = 0 :=
        ite_eq_left hm
      rw [e1, e2, zero_smul, zero_smul, add_zero]
  · show seedTermCoeff d m γ l (.inr none) • (seedShape l).matrix v +
        (seedTermCoeff d m γ l (.inr (some true)) • (seedShape (l - 1)).matrix v +
          seedTermCoeff d m γ l (.inr (some true)) • (seedShape (l - 1)).matrix v) = _
    module

/-- **First-order split of the seed residuals (exact).** `F_l` is the sum of the first-order
terms, each through `Y₀` of its own framed wrap sequence, and of an explicit second-order
combination: the other pattern terms of `P g_l`, halved, together with their transposes, and
the defects of the leading coefficients on `g_l` and (for `l ≥ 1`) `g_{l−1}`. -/
theorem mpResidual_seed_eq (v : Fin m → Fin d → ℝ) (γ : ℝ) (l : ℕ) :
    mpResidual v γ (fun n => (seedShape n).matrix v) l =
      ∑ j ∈ seedFirst l, termCoeff (seedShape l) d m j.1 j.2 •
          framedWrap v (termFramed (seedShape l) j) 0 +
        ∑ i : SeedTerm l, seedTermCoeff d m γ l i • (seedTermShape l i).matrix v := by
  have hexp := mpResidual_seed_eq_expansion v γ l
  have hg : ∀ n, ((seedShape n).matrix v).IsSymm := fun n =>
    FramedShape.stem_leaf_matrix_isSymm n v
  have hXs : (∑ j ∈ Finset.univ \ seedLeading l,
      termCoeff (seedShape l) d m j.1 j.2 • (termShape (seedShape l) j.1 j.2).matrix v).IsSymm := by
    have hX : ∑ j ∈ Finset.univ \ seedLeading l,
        termCoeff (seedShape l) d m j.1 j.2 • (termShape (seedShape l) j.1 j.2).matrix v =
        mpResidual v γ (fun n => (seedShape n).matrix v) l -
          (seedTermCoeff d m γ l (.inr none) • (seedShape l).matrix v +
            (2 * seedTermCoeff d m γ l (.inr (some true))) • (seedShape (l - 1)).matrix v) := by
      rw [hexp]
      abel
    rw [hX]
    exact (mpResidual_isSymm v γ hg l).sub (((hg l).smul _).add ((hg (l - 1)).smul _))
  have hsub : seedFirst l ⊆ Finset.univ \ seedLeading l := Finset.filter_subset _ _
  have hfirst : ∑ j ∈ seedFirst l, termCoeff (seedShape l) d m j.1 j.2 •
      ((1 / 2 : ℝ) • ((termShape (seedShape l) j.1 j.2).matrix v +
        ((termShape (seedShape l) j.1 j.2).matrix v)ᵀ)) =
      ∑ j ∈ seedFirst l, termCoeff (seedShape l) d m j.1 j.2 •
        framedWrap v (termFramed (seedShape l) j) 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne := termShape_left_ne_right (seedShape l) j.1 j.2 (Finset.mem_filter.mp hj).2.2.1
    have hiso : (termFramed (seedShape l) j).toShape.matrix v =
        (termShape (seedShape l) j.1 j.2).matrix v :=
      ((termShape (seedShape l) j.1 j.2).toFramedIso hne).matrix_eq v
    show _ = termCoeff (seedShape l) d m j.1 j.2 • ((1 / 2 : ℝ) •
      ((termFramed (seedShape l) j).toShape.matrix v +
        ((termFramed (seedShape l) j).toShape.matrix v)ᵀ))
    rw [hiso]
  rw [hexp, sum_smul_eq_sum_smul_half_add_transpose _ _ _ hXs, ← Finset.sum_sdiff hsub, hfirst,
    sum_seedTerm_eq]
  abel

/-- The labeling weight of a one-square shape: `h_a` at the left and `h_b` at the right label. -/
private theorem oneSquareFramed_labelingWeight (a b : ℕ) (v : Fin m → Fin d → ℝ) (s : Fin 1 ↪ Fin m)
    (c : Fin 2 ↪ Fin d) :
    (GeometricWord.oneSquareFramed a b).toShape.labelingWeight v s c =
      (sampleHermite d a).eval (v (s 0) (c 0)) * (sampleHermite d b).eval (v (s 0) (c 1)) := by
  change (∏ x : Fin 1, ∏ y : Fin 2,
    (sampleHermite d (if (x : ℕ) = 0 then
      (if (y : ℕ) = 0 then a else if (y : ℕ) = 1 then b else 0) else 0)).eval
        (v (s x) (c y))) = _
  rw [Fin.prod_univ_one, Fin.prod_univ_two]
  rfl

/-- Off the diagonal, `M(a,b)_{ij} = Σ_s h_a(v_s i) h_b(v_s j)` (one injective circle labeling). -/
private theorem oneSquareFramed_matrix_apply_of_ne (a b : ℕ) (v : Fin m → Fin d → ℝ) (i j : Fin d)
    (hij : i ≠ j) :
    (GeometricWord.oneSquareFramed a b).toShape.matrix v i j =
      ∑ s : Fin m, (sampleHermite d a).eval (v s i) * (sampleHermite d b).eval (v s j) := by
  change (∑ s : Fin 1 ↪ Fin m, ∑ c : Fin 2 ↪ Fin d,
    if c 0 = i ∧ c 1 = j then
      (GeometricWord.oneSquareFramed a b).toShape.labelingWeight v s c else 0) = _
  simp_rw [oneSquareFramed_labelingWeight]
  apply Fintype.sum_equiv Equiv.uniqueEmbeddingEquivResult
  intro s
  have hinj : Function.Injective (![i, j] : Fin 2 → Fin d) := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  rw [Finset.sum_eq_single ⟨![i, j], hinj⟩]
  · rw [ite_eq_left ⟨rfl, rfl⟩]
    rfl
  · intro c _ hc
    refine ite_eq_right fun h => hc ?_
    ext x
    fin_cases x
    · exact congrArg Fin.val h.1
    · exact congrArg Fin.val h.2
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **`B = 2 sym M(3,1) + (4/d) M(1,1)`** (`x h₂(x) = h₃(x) + (2/d) x`;
`M(1,3) = M(3,1)ᵀ`). -/
theorem leafBoundaryCollision_eq (v : Fin m → Fin d → ℝ) :
    SeedAlgebra.leafBoundaryCollision v =
      (2 : ℝ) • framedWrap v (GeometricWord.oneSquareFramed 3 1) 0 +
        (4 / (d : ℝ)) • framedWrap v (GeometricWord.oneSquareFramed 1 1) 0 := by
  have h0 : ∀ τ : FramedShape, framedWrap v τ 0 =
      (1 / 2 : ℝ) • (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) := fun τ => rfl
  rw [h0, h0]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
    SeedAlgebra.leafBoundaryCollision]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, FramedShape.matrix_diag_eq_zero]
    ring
  · rw [ite_eq_right hij, oneSquareFramed_matrix_apply_of_ne 3 1 v i j hij,
      oneSquareFramed_matrix_apply_of_ne 3 1 v j i (Ne.symm hij),
      oneSquareFramed_matrix_apply_of_ne 1 1 v i j hij,
      oneSquareFramed_matrix_apply_of_ne 1 1 v j i (Ne.symm hij)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [sampleHermite, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, Nat.cast_zero, Nat.cast_one]
    ring

/-! ### The four family sequences and the two rests -/

/-- The first-order terms of `P g_l` of one type: rooted (`true`) or non-rooted (`false`). -/
noncomputable def seedFirstOf (rooted : Bool) (l : ℕ) :
    Finset (Pattern (seedShape l) × (Fin 4 → Bool)) :=
  if rooted then seedFirstRooted l else seedFirstFree l

/-- Both family types consist of first-order terms. -/
theorem mem_seedFirst_of_mem_seedFirstOf {rooted : Bool} {l : ℕ}
    {j : Pattern (seedShape l) × (Fin 4 → Bool)} (hj : j ∈ seedFirstOf rooted l) :
    j ∈ seedFirst l := by
  cases rooted
  · rw [seedFirstOf, ite_eq_right Bool.false_ne_true] at hj
    exact (Finset.mem_sdiff.mp hj).1
  · rw [seedFirstOf, ite_eq_left rfl] at hj
    exact (Finset.mem_filter.mp hj).1

/-- First-order families of `P g_l`, `l < n`, of one type. -/
abbrev SeedFamily (n : ℕ) (rooted : Bool) := Σ l : Fin n, {j // j ∈ seedFirstOf rooted l.val}

/-- The framed shape of a family member. -/
noncomputable def seedFamilyShape {n : ℕ} {rooted : Bool} (i : SeedFamily n rooted) :
    FramedShape :=
  termFramed (seedShape i.1.val) i.2.val

/-- The coefficient `w_l c_j` of a family member. -/
noncomputable def seedFamilyCoeff (d m : ℕ) (w : ℕ → ℝ) {n : ℕ} {rooted : Bool}
    (i : SeedFamily n rooted) : ℝ :=
  w i.1.val * termCoeff (seedShape i.1.val) d m i.2.val.1 i.2.val.2

/-- The boundary-collision members: `M(3,1)` (non-rooted) and `M(1,1)` (rooted at `0`). -/
def boundaryShape (rooted : Bool) : FramedShape :=
  if rooted then GeometricWord.oneSquareFramed 1 1 else GeometricWord.oneSquareFramed 3 1

/-- The coefficients of the boundary-collision members: `−2` for `M(3,1)` and `−4/d` for
`M(1,1)`. -/
noncomputable def boundaryCoeff (d : ℕ) (rooted : Bool) : ℝ :=
  if rooted then -(4 / (d : ℝ)) else -2

/-- Seed weights: `−(1−γ)⁻¹ (l+1)(−1)^l` on `(1 − Π) F_l`. -/
noncomputable def kernelWeight (γ : ℝ) (l : ℕ) : ℝ := -((1 - γ)⁻¹ * (((l : ℝ) + 1) * (-1 : ℝ) ^ l))

/-- `c_l (−1)^l` on `𝓡 F_l` (cap `L + 2`). -/
noncomputable def imageWeight (γ : ℝ) (L l : ℕ) : ℝ :=
  VerticalRawEvaluation.rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l

/-- Deep stems `g_{L+i}` on the kernel side: `s (γ g_{L+1} + g_{L+2})`, with
`s = (−1)^L ((L+2)(1−γ) + 1)/(1−γ)²`. -/
noncomputable def kernelDeep (γ : ℝ) (L : ℕ) : Fin 4 → ℝ :=
  ((-1 : ℝ) ^ L * (((L : ℝ) + 2) * (1 - γ) + 1) / (1 - γ) ^ 2) • ![0, γ, 1, 0]

/-- Image side: `(−1)^L (1−γ)^{-2} (γ³ g_L + 3γ² g_{L+1} + 3γ g_{L+2} + g_{L+3})`. -/
noncomputable def imageDeep (γ : ℝ) (L : ℕ) : Fin 4 → ℝ :=
  ((-1 : ℝ) ^ L / (1 - γ) ^ 2) • ![γ ^ 3, 3 * γ ^ 2, 3 * γ, 1]

/-! The weights are bounded uniformly in the cap: `B = 48` dominates all four, as
`|w l| ≤ B (l + 1)` and `|δ i| ≤ B (L + 1)`. -/

theorem abs_kernelWeight_le {γ : ℝ} (hγ1 : γ ≤ 3 / 4) (l : ℕ) :
    |kernelWeight γ l| ≤ 4 * ((l : ℝ) + 1) := by
  have h1 : 0 < 1 - γ := by linarith
  have hinv : (1 - γ)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ h1 (by norm_num)]
    linarith
  have hl : (0 : ℝ) ≤ (l : ℝ) + 1 := by positivity
  rw [kernelWeight, abs_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_pos (inv_pos.mpr h1), abs_of_nonneg hl]
  exact mul_le_mul_of_nonneg_right hinv hl

/-- `|c_l (−1)^l| ≤ 32`. -/
theorem abs_imageWeight_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) (L l : ℕ) :
    |imageWeight γ L l| ≤ 32 := by
  rw [imageWeight, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  exact VeryLongSeedTail.rawPathCutMultiplier_abs_le hγ0 hγ1 (L + 2) l

theorem abs_kernelDeep_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) (L : ℕ) (i : Fin 4) :
    |kernelDeep γ L i| ≤ 4 * (L : ℝ) + 24 := by
  have h1 : 0 < 1 - γ := by linarith
  have hu : 1 / 4 ≤ 1 - γ := by linarith
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hc : |(-1 : ℝ) ^ L * (((L : ℝ) + 2) * (1 - γ) + 1) / (1 - γ) ^ 2| ≤
      4 * (L : ℝ) + 24 := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < ((L : ℝ) + 2) * (1 - γ) + 1),
      abs_of_pos (by positivity : (0 : ℝ) < (1 - γ) ^ 2), div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hL (mul_nonneg (sub_nonneg.mpr hu) h1.le),
      mul_nonneg (sub_nonneg.mpr hu) h1.le]
  have he : |(![0, γ, 1, 0] : Fin 4 → ℝ) i| ≤ 1 := by
    fin_cases i <;> simp [abs_of_nonneg hγ0]
    linarith
  calc |kernelDeep γ L i|
      = |(-1 : ℝ) ^ L * (((L : ℝ) + 2) * (1 - γ) + 1) / (1 - γ) ^ 2| *
          |(![0, γ, 1, 0] : Fin 4 → ℝ) i| := by
        rw [kernelDeep, Pi.smul_apply, smul_eq_mul, abs_mul]
    _ ≤ (4 * (L : ℝ) + 24) * 1 := mul_le_mul hc he (abs_nonneg _) (by positivity)
    _ = 4 * (L : ℝ) + 24 := mul_one _

theorem abs_imageDeep_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) (L : ℕ) (i : Fin 4) :
    |imageDeep γ L i| ≤ 36 := by
  have h1 : 0 < 1 - γ := by linarith
  have hc : |(-1 : ℝ) ^ L / (1 - γ) ^ 2| ≤ 16 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (1 - γ) ^ 2), div_le_iff₀ (by positivity)]
    nlinarith
  have he : |(![γ ^ 3, 3 * γ ^ 2, 3 * γ, 1] : Fin 4 → ℝ) i| ≤ 9 / 4 := by
    fin_cases i <;> simp [abs_of_nonneg hγ0] <;> nlinarith
  calc |imageDeep γ L i|
      = |(-1 : ℝ) ^ L / (1 - γ) ^ 2| * |(![γ ^ 3, 3 * γ ^ 2, 3 * γ, 1] : Fin 4 → ℝ) i| := by
        rw [imageDeep, Pi.smul_apply, smul_eq_mul, abs_mul]
    _ ≤ 16 * (9 / 4) := mul_le_mul hc he (abs_nonneg _) (by norm_num)
    _ = 36 := by norm_num

/-- Kernel family sequence (`l < L + 2`). -/
noncomputable def seedKernelFamily (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) (rooted : Bool) :
    ℕ → Mat d :=
  familyWrap v (seedFamilyShape (n := L + 2) (rooted := rooted))
    (seedFamilyCoeff d m (kernelWeight γ))

/-- Image family sequence (`l < L + 3`, plus the boundary member). -/
noncomputable def seedImageFamily (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) (rooted : Bool) :
    ℕ → Mat d :=
  familyWrap v (Sum.elim (seedFamilyShape (n := L + 3) (rooted := rooted))
      fun _ : Unit => boundaryShape rooted)
    (Sum.elim (seedFamilyCoeff d m (imageWeight γ L)) fun _ : Unit => boundaryCoeff d rooted)

/-- Second-order rest (levels `l < n`, weights `w`) plus four deep stems `g_{L+i}` (weights `δ`). -/
abbrev SeedRestIdx (n : ℕ) := (Σ l : Fin n, SeedTerm l.val) ⊕ Fin 4

/-- The shapes of a seed rest: the second-order terms of the levels `l < n`, then the deep stems
`g_{L+i}`. -/
noncomputable def seedRestShape (n L : ℕ) : SeedRestIdx n → BipartiteShape
  | .inl ⟨l, i⟩ => seedTermShape l.val i
  | .inr i => seedShape (L + i.val)

/-- The coefficients of a seed rest: `w_l` times the second-order coefficients, then `δ`. -/
noncomputable def seedRestCoeff (d m : ℕ) (γ : ℝ) (n : ℕ) (w : ℕ → ℝ) (δ : Fin 4 → ℝ) :
    SeedRestIdx n → ℝ
  | .inl ⟨l, i⟩ => w l.val * seedTermCoeff d m γ l.val i
  | .inr i => δ i

/-- A seed rest: the combination of its terms. -/
noncomputable def seedRest (v : Fin m → Fin d → ℝ) (γ : ℝ) (n L : ℕ) (w : ℕ → ℝ)
    (δ : Fin 4 → ℝ) : Mat d :=
  ∑ i : SeedRestIdx n, seedRestCoeff d m γ n w δ i • (seedRestShape n L i).matrix v

/-- The involution exchanging each pattern term of a seed rest with its transpose. -/
private def seedRestFlip (n : ℕ) : SeedRestIdx n → SeedRestIdx n
  | .inl ⟨l, .inl (π, b, f)⟩ => .inl ⟨l, .inl (π, b, !f)⟩
  | .inl ⟨l, .inr o⟩ => .inl ⟨l, .inr o⟩
  | .inr i => .inr i

private theorem seedRestFlip_involutive (n : ℕ) :
    Function.Involutive (seedRestFlip n) := by
  rintro (⟨l, ⟨π, b, f⟩ | o⟩ | i) <;> simp [seedRestFlip]

/-- Transposing one term of a seed rest gives the flipped term (pattern terms and their
transposes carry the same coefficient; the stems are symmetric). -/
private theorem transpose_seedRest_term (v : Fin m → Fin d → ℝ) (γ : ℝ) (n L : ℕ)
    (w : ℕ → ℝ) (δ : Fin 4 → ℝ) (i : SeedRestIdx n) :
    (seedRestCoeff d m γ n w δ i • (seedRestShape n L i).matrix v)ᵀ =
      seedRestCoeff d m γ n w δ (seedRestFlip n i) •
        (seedRestShape n L (seedRestFlip n i)).matrix v := by
  rcases i with ⟨l, ⟨π, b, f⟩ | o⟩ | i
  · cases f
    · simp only [seedRestFlip, Bool.not_false, seedRestCoeff, seedRestShape, seedTermCoeff,
        seedTermShape, Matrix.transpose_smul, BipartiteShape.matrix_transpose,
        Matrix.transpose_transpose]
    · simp only [seedRestFlip, Bool.not_true, seedRestCoeff, seedRestShape, seedTermCoeff,
        seedTermShape, Matrix.transpose_smul, BipartiteShape.matrix_transpose]
  · rcases o with _ | o
    · simp only [seedRestFlip, seedRestCoeff, seedRestShape, seedTermShape,
        Matrix.transpose_smul, (FramedShape.stem_leaf_matrix_isSymm l.val v).eq]
    · simp only [seedRestFlip, seedRestCoeff, seedRestShape, seedTermShape,
        Matrix.transpose_smul, (FramedShape.stem_leaf_matrix_isSymm (l.val - 1) v).eq]
  · simp only [seedRestFlip, seedRestCoeff, seedRestShape, Matrix.transpose_smul,
      (FramedShape.stem_leaf_matrix_isSymm (L + i.val) v).eq]

/-- Seed rests are symmetric: the pattern terms come in pairs `M, Mᵀ` with equal coefficients, and
the stems are symmetric. -/
theorem seedRest_isSymm (v : Fin m → Fin d → ℝ) (γ : ℝ) (n L : ℕ) (w : ℕ → ℝ)
    (δ : Fin 4 → ℝ) : (seedRest v γ n L w δ).IsSymm := by
  unfold Matrix.IsSymm seedRest
  rw [Matrix.transpose_sum]
  calc ∑ i, (seedRestCoeff d m γ n w δ i • (seedRestShape n L i).matrix v)ᵀ
      = ∑ i, seedRestCoeff d m γ n w δ ((seedRestFlip_involutive n).toPerm _ i) •
          (seedRestShape n L ((seedRestFlip_involutive n).toPerm _ i)).matrix v :=
        Finset.sum_congr rfl fun i _ => transpose_seedRest_term v γ n L w δ i
    _ = ∑ i, seedRestCoeff d m γ n w δ i • (seedRestShape n L i).matrix v :=
        Equiv.sum_comp _ (fun i => seedRestCoeff d m γ n w δ i • (seedRestShape n L i).matrix v)

/-- Every term of a seed rest with a nonzero coefficient sits on a shape with distinct boundary
circles. -/
private theorem seedRestShape_left_ne_right (γ : ℝ) (n L : ℕ) (w : ℕ → ℝ) (δ : Fin 4 → ℝ)
    (i : SeedRestIdx n) (hi : seedRestCoeff d m γ n w δ i ≠ 0) :
    (seedRestShape n L i).left ≠ (seedRestShape n L i).right := by
  rcases i with ⟨l, ⟨π, b, f⟩ | o⟩ | i
  · have h := termShape_left_ne_right (seedShape l.val) π b
      (valid_of_seedTermCoeff_ne_zero l.val π b f (right_ne_zero_of_mul hi)).2
    cases f
    · exact fun h' => h h'.symm
    · exact h
  · rcases o with _ | o
    · exact FramedShape.boundary_distinct (FramedShape.stem l.val FramedShape.leaf)
    · exact FramedShape.boundary_distinct (FramedShape.stem (l.val - 1) FramedShape.leaf)
  · exact FramedShape.boundary_distinct (FramedShape.stem (L + i.val) FramedShape.leaf)

/-- Seed rests are off-diagonal: every term with a nonzero coefficient sits on a shape with distinct
boundary circles. -/
theorem seedRest_offDiag (v : Fin m → Fin d → ℝ) (γ : ℝ) (n L : ℕ) (w : ℕ → ℝ)
    (δ : Fin 4 → ℝ) :
    CompressedLiftGram.offdiagProjection d (seedRest v γ n L w δ) = seedRest v γ n L w δ := by
  unfold seedRest
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  by_cases hi : seedRestCoeff d m γ n w δ i = 0
  · rw [hi, zero_smul, zero_smul]
  · rw [offdiagProjection_matrix _ (seedRestShape_left_ne_right γ n L w δ i hi) v]

/-- `∑ₗ (l + 2)⁴ rˡ` converges for `0 ≤ r < 1`. -/
private theorem summable_add_two_pow_four_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun l : ℕ => ((l : ℝ) + 2) ^ 4 * r ^ l) := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hs := ((((summable_pow_mul_geometric_of_norm_lt_one 4 hr).add
    ((summable_pow_mul_geometric_of_norm_lt_one 3 hr).mul_left 8)).add
    ((summable_pow_mul_geometric_of_norm_lt_one 2 hr).mul_left 24)).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 32)).add
    ((summable_pow_mul_geometric_of_norm_lt_one 0 hr).mul_left 16)
  refine hs.congr fun l => ?_
  ring

/-- A level has at most `16 (l + 2) (2l + 4)²` first-order terms of each type. -/
private theorem card_seedFirstOf_le (rooted : Bool) (l : ℕ) :
    ((Fintype.card {j // j ∈ seedFirstOf rooted l} : ℕ) : ℝ) ≤
      16 * ((l : ℝ) + 2) * (2 * (l : ℝ) + 4) ^ 2 := by
  have hcard : Fintype.card (Pattern (seedShape l) × (Fin 4 → Bool)) =
      (l + 2) * ((2 * l + 4) * (2 * l + 4)) * 16 := by
    simp only [Pattern, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_bool, seed_squares, seed_circles]
    ring
  have hle : Fintype.card {j // j ∈ seedFirstOf rooted l} ≤
      (l + 2) * ((2 * l + 4) * (2 * l + 4)) * 16 := by
    rw [Fintype.card_coe, ← hcard]
    exact Finset.card_le_univ _
  have hle' : ((Fintype.card {j // j ∈ seedFirstOf rooted l} : ℕ) : ℝ) ≤
      (((l + 2) * ((2 * l + 4) * (2 * l + 4)) * 16 : ℕ) : ℝ) := by exact_mod_cast hle
  push_cast at hle'
  exact hle'.trans_eq (by ring)

/-- The mass of the first-order terms of one level and one type, for `|w l| ≤ B (l + 1)`. -/
private theorem seedFamily_level_mass_le (B : ℝ) {d m : ℕ} {γ : ℝ} (rooted : Bool) (w : ℕ → ℝ)
    (l : ℕ) (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 3 / 4) (hw : |w l| ≤ B * ((l : ℝ) + 1)) :
    ∑ y : {j // j ∈ seedFirstOf rooted l},
        |w l * termCoeff (seedShape l) d m y.val.1 y.val.2| *
          GeometricWord.shapeWeight d γ (termFramed (seedShape l) y.val).toShape ≤
      64 * |B| * (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 * Real.sqrt 2) *
        (((l : ℝ) + 2) ^ 4 * ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l) * (d : ℝ) ^ (-1 / 2 : ℝ) := by
  have hK0 : (0 : ℝ) ≤ ((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 *
      Real.sqrt 2 := by positivity
  have hD0 : 0 ≤ (d : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hγr : γ ^ ((l : ℝ) / 2) ≤ ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4),
      show (1 : ℝ) / 2 * (l : ℝ) = (l : ℝ) / 2 by ring]
    exact Real.rpow_le_rpow hγ0.le hγ1 (by positivity)
  have hw' : |w l| ≤ |B| * ((l : ℝ) + 1) :=
    hw.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
  have hterm : ∀ y : {j // j ∈ seedFirstOf rooted l},
      |w l * termCoeff (seedShape l) d m y.val.1 y.val.2| *
          GeometricWord.shapeWeight d γ (termFramed (seedShape l) y.val).toShape ≤
        |B| * ((l : ℝ) + 1) *
          (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 * Real.sqrt 2 *
            ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l * (d : ℝ) ^ (-1 / 2 : ℝ)) := by
    intro y
    have h1 := seedFirst_mass_le l (mem_seedFirst_of_mem_seedFirstOf y.property) hd hm hγ0
      (by linarith)
    have h2 : ((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 * Real.sqrt 2 *
        γ ^ ((l : ℝ) / 2) * (d : ℝ) ^ (-1 / 2 : ℝ) ≤
          ((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 * Real.sqrt 2 *
            ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l * (d : ℝ) ^ (-1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγr hK0) hD0
    rw [abs_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hw' (by positivity))
  calc ∑ y : {j // j ∈ seedFirstOf rooted l},
        |w l * termCoeff (seedShape l) d m y.val.1 y.val.2| *
          GeometricWord.shapeWeight d γ (termFramed (seedShape l) y.val).toShape
      ≤ ∑ _y : {j // j ∈ seedFirstOf rooted l}, |B| * ((l : ℝ) + 1) *
          (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 * Real.sqrt 2 *
            ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l * (d : ℝ) ^ (-1 / 2 : ℝ)) := by
        apply Finset.sum_le_sum
        intro y _
        exact hterm y
    _ = ((Fintype.card {j // j ∈ seedFirstOf rooted l} : ℕ) : ℝ) * (|B| * ((l : ℝ) + 1) *
          (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 * Real.sqrt 2 *
            ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l * (d : ℝ) ^ (-1 / 2 : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (16 * ((l : ℝ) + 2) * (2 * (l : ℝ) + 4) ^ 2) * (|B| * ((l : ℝ) + 1) *
          (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 * Real.sqrt 2 *
            ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l * (d : ℝ) ^ (-1 / 2 : ℝ))) := by
        apply mul_le_mul_of_nonneg_right (card_seedFirstOf_le rooted l)
        positivity
    _ ≤ _ := by
        have hP : 0 ≤ |B| * (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 *
            Real.sqrt 2) * ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l * (d : ℝ) ^ (-1 / 2 : ℝ) := by
          positivity
        have h3 : (0 : ℝ) ≤ ((l : ℝ) + 2) ^ 3 := by positivity
        have hl : ((l : ℝ) + 1) ≤ (l : ℝ) + 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg h3 hP)]

/-- Family mass: `Σ_i |w_l c_j| w(τ_j) ≤ M d^{-1/2}` for weights `|w l| ≤ B(l+1)`: each level `l`
has at most `16(l+2)(2l+4)²` first-order terms of each type, each of mass `O(γ^{l/2} d^{-1/2})`. -/
theorem seedFamily_mass_le (B : ℝ) : ∃ M : ℝ, 0 < M ∧ ∀ {d m : ℕ} {γ : ℝ} (n : ℕ)
    (rooted : Bool) (w : ℕ → ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
    γ ≤ 3 / 4 → (∀ l, |w l| ≤ B * ((l : ℝ) + 1)) →
    ∑ i : SeedFamily n rooted, |seedFamilyCoeff d m w i| *
        GeometricWord.shapeWeight d γ (seedFamilyShape i).toShape ≤
      M * (d : ℝ) ^ (-1 / 2 : ℝ) := by
  have hr0 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  have hr1 : (3 / 4 : ℝ) ^ ((1 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hsum := summable_add_two_pow_four_mul_pow hr0 hr1
  have hS0 : 0 ≤ ∑' l : ℕ, ((l : ℝ) + 2) ^ 4 * ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l :=
    tsum_nonneg fun l => by positivity
  have hK0 : (0 : ℝ) ≤ ((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 *
      Real.sqrt 2 := by positivity
  have hM0 : 0 ≤ 64 * |B| * (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 *
      Real.sqrt 2) * ∑' l : ℕ, ((l : ℝ) + 2) ^ 4 * ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg B)) hK0) hS0
  refine ⟨64 * |B| * (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 *
      Real.sqrt 2) * (∑' l : ℕ, ((l : ℝ) + 2) ^ 4 * ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l) + 1,
    by linarith, ?_⟩
  intro d m γ n rooted w hcal hγ hγ1 hw
  have hd0 : (d : ℝ) ≠ 0 := by
    intro h
    have h0 : (m : ℝ) / (d : ℝ) ^ 2 = 0 := by rw [h]; simp
    linarith
  have hd : (1 : ℝ) ≤ d := by
    have hdN : d ≠ 0 := by exact_mod_cast hd0
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hdN
  have hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2 := (div_eq_iff (pow_ne_zero 2 hd0)).mp hcal
  have hγ0 : 0 < γ := by linarith
  have hD0 : 0 ≤ (d : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hlevel : ∀ l : Fin n, ∑ y : {j // j ∈ seedFirstOf rooted l.val},
      |seedFamilyCoeff d m w (⟨l, y⟩ : SeedFamily n rooted)| *
        GeometricWord.shapeWeight d γ (seedFamilyShape (⟨l, y⟩ : SeedFamily n rooted)).toShape ≤
      64 * |B| * (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 * Real.sqrt 2) *
        (((l.val : ℝ) + 2) ^ 4 * ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l.val) *
          (d : ℝ) ^ (-1 / 2 : ℝ) := by
    intro l
    exact seedFamily_level_mass_le B rooted w l.val hd hm hγ0 hγ1 (hw l.val)
  calc ∑ i : SeedFamily n rooted, |seedFamilyCoeff d m w i| *
        GeometricWord.shapeWeight d γ (seedFamilyShape i).toShape
      = ∑ l : Fin n, ∑ y : {j // j ∈ seedFirstOf rooted l.val},
          |seedFamilyCoeff d m w (⟨l, y⟩ : SeedFamily n rooted)| *
            GeometricWord.shapeWeight d γ
              (seedFamilyShape (⟨l, y⟩ : SeedFamily n rooted)).toShape := by
        rw [Fintype.sum_sigma]
    _ ≤ ∑ l : Fin n, 64 * |B| * (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 *
          Real.sqrt 2) * (((l.val : ℝ) + 2) ^ 4 * ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l.val) *
            (d : ℝ) ^ (-1 / 2 : ℝ) := by
        apply Finset.sum_le_sum
        intro l _
        exact hlevel l
    _ = 64 * |B| * (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 *
          Real.sqrt 2) * (d : ℝ) ^ (-1 / 2 : ℝ) *
            ∑ l ∈ Finset.range n, ((l : ℝ) + 2) ^ 4 * ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l := by
        rw [Finset.mul_sum, Finset.sum_range]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ 64 * |B| * (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 *
          Real.sqrt 2) * (d : ℝ) ^ (-1 / 2 : ℝ) *
            ∑' l : ℕ, ((l : ℝ) + 2) ^ 4 * ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l := by
        have hpos : 0 ≤ 64 * |B| * (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 *
            Real.sqrt 2) * (d : ℝ) ^ (-1 / 2 : ℝ) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg B)) hK0) hD0
        apply mul_le_mul_of_nonneg_left _ hpos
        exact hsum.sum_le_tsum _ fun l _ => by positivity
    _ ≤ _ := by
        have hid : (64 * |B| * (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 *
            Real.sqrt 2) * (∑' l : ℕ, ((l : ℝ) + 2) ^ 4 * ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l) +
              1) * (d : ℝ) ^ (-1 / 2 : ℝ) =
            64 * |B| * (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 *
              Real.sqrt 2) * (d : ℝ) ^ (-1 / 2 : ℝ) *
                (∑' l : ℕ, ((l : ℝ) + 2) ^ 4 * ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ l) +
              (d : ℝ) ^ (-1 / 2 : ℝ) := by ring
        rw [hid]
        linarith

/-- The boundary members of the image families: `2 w(M(3,1)) = 2√(6γ) d^{-1/2}` and
`(4/d) w(M(1,1)) = 4√γ d^{-1/2}`, both `≤ 6 d^{-1/2}`; so the image families have mass
`≤ (M + 6) d^{-1/2}`. -/
theorem boundary_mass_le (rooted : Bool) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) :
    |boundaryCoeff d rooted| * GeometricWord.shapeWeight d γ (boundaryShape rooted).toShape ≤
      6 * (d : ℝ) ^ (-1 / 2 : ℝ) := by
  have hG : γ ^ (((1 : ℕ) : ℝ) / 2) ≤ 1 := Real.rpow_le_one hγ0 (by linarith) (by positivity)
  have hD : 0 ≤ (d : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  cases rooted
  · have hte : GeometricWord.twiceExponent (GeometricWord.oneSquareFramed 3 1).toShape = -1 := by
      decide
    have hfw : GeometricWord.hermiteFactorialWeight (GeometricWord.oneSquareFramed 3 1).toShape =
        6 := by decide
    have hsq : (GeometricWord.oneSquareFramed 3 1).toShape.squares = 1 := rfl
    have h6 : Real.sqrt ((6 : ℕ) : ℝ) ≤ 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h60 : 0 ≤ Real.sqrt ((6 : ℕ) : ℝ) := Real.sqrt_nonneg _
    simp only [boundaryCoeff, boundaryShape, Bool.false_eq_true, ite_false,
      GeometricWord.shapeWeight, hte, hfw, hsq]
    rw [abs_neg, abs_two]
    have hx : ((-1 : ℤ) : ℝ) / 2 = -1 / 2 := by push_cast; ring
    rw [hx]
    have hGS : γ ^ (((1 : ℕ) : ℝ) / 2) * Real.sqrt ((6 : ℕ) : ℝ) ≤ 3 := by
      have := mul_le_mul hG h6 h60 zero_le_one
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hGS hD]
  · have hte : GeometricWord.twiceExponent (GeometricWord.oneSquareFramed 1 1).toShape = 1 := by
      decide
    have hfw : GeometricWord.hermiteFactorialWeight (GeometricWord.oneSquareFramed 1 1).toShape =
        1 := by decide
    have hsq : (GeometricWord.oneSquareFramed 1 1).toShape.squares = 1 := rfl
    simp only [boundaryCoeff, boundaryShape, ite_true, GeometricWord.shapeWeight, hte, hfw, hsq,
      Nat.cast_one, Real.sqrt_one, mul_one]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
      have hx : ((1 : ℤ) : ℝ) / 2 = 1 / 2 := by push_cast; ring
      rw [hx, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 / (d : ℝ))]
      have hr : (d : ℝ) ^ (1 / 2 : ℝ) / d = (d : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_sub_one hd0.ne']
        norm_num
      have hG1 : γ ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hγ0 (by linarith) (by positivity)
      have hk : 4 / (d : ℝ) * ((d : ℝ) ^ (1 / 2 : ℝ) * γ ^ ((1 : ℝ) / 2)) =
          4 * (d : ℝ) ^ (-1 / 2 : ℝ) * γ ^ ((1 : ℝ) / 2) := by
        rw [← hr]
        field_simp
      rw [hk]
      nlinarith [mul_le_mul_of_nonneg_left hG1 hD]

end PatternExpansion

namespace RemainingScaffold

open JacobiKernel CompressedLiftGram WrapTelescope VerticalRawEvaluation PatternExpansion

/-- A family sequence with one extra member. -/
private theorem familyWrap_sum_elim {d m : ℕ} {ι : Type*} [Fintype ι]
    (v : Fin m → Fin d → ℝ) (τ : ι → FramedShape) (c : ι → ℝ) (σ : FramedShape) (a : ℝ)
    (k : ℕ) :
    familyWrap v (Sum.elim τ fun _ : Unit => σ) (Sum.elim c fun _ : Unit => a) k =
      familyWrap v τ c k + a • framedWrap v σ k := by
  simp only [familyWrap, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
    Finset.sum_singleton]

/-- A seed rest splits into its level terms and its four deep stems. -/
private theorem seedRest_eq_sum {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (n L : ℕ)
    (w : ℕ → ℝ) (δ : Fin 4 → ℝ) :
    seedRest v γ n L w δ =
      ∑ l : Fin n, ∑ t : SeedTerm l.val,
          (w l.val * seedTermCoeff d m γ l.val t) • (seedTermShape l.val t).matrix v +
        ∑ i : Fin 4, δ i • (seedShape (L + i.val)).matrix v := by
  rw [seedRest, Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

/-- A first-order family sequence at `0`, as a double sum over levels and terms. -/
private theorem familyWrap_seedFamily_eq_sum {d m : ℕ} (v : Fin m → Fin d → ℝ) (n : ℕ)
    (rooted : Bool) (w : ℕ → ℝ) :
    familyWrap v (seedFamilyShape (n := n) (rooted := rooted)) (seedFamilyCoeff d m w) 0 =
      ∑ l : Fin n, ∑ j ∈ seedFirstOf rooted l.val,
        (w l.val * termCoeff (seedShape l.val) d m j.1 j.2) •
          framedWrap v (termFramed (seedShape l.val) j) 0 := by
  simp only [familyWrap]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact (Finset.sum_subtype (seedFirstOf rooted l.val) (fun _ => Iff.rfl)
    (fun j => (w l.val * termCoeff (seedShape l.val) d m j.1 j.2) •
      framedWrap v (termFramed (seedShape l.val) j) 0)).symm

/-- Weighted sums of seed residuals: the two first-order family sequences at `0` and the level
terms of the rest. -/
private theorem sum_smul_mpResidual_eq {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (n : ℕ)
    (w : ℕ → ℝ) :
    ∑ l ∈ Finset.range n, w l • mpResidual v γ (fun k => (seedShape k).matrix v) l =
      familyWrap v (seedFamilyShape (n := n) (rooted := false)) (seedFamilyCoeff d m w) 0 +
        familyWrap v (seedFamilyShape (n := n) (rooted := true)) (seedFamilyCoeff d m w) 0 +
        ∑ l : Fin n, ∑ t : SeedTerm l.val,
          (w l.val * seedTermCoeff d m γ l.val t) • (seedTermShape l.val t).matrix v := by
  rw [familyWrap_seedFamily_eq_sum, familyWrap_seedFamily_eq_sum, ← Fin.sum_univ_eq_sum_range,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mpResidual_seed_eq, smul_add, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul]
  have h0 : seedFirstOf false l.val = seedFirst l.val \ seedFirstRooted l.val := rfl
  have h1 : seedFirstOf true l.val = seedFirstRooted l.val := rfl
  have hsub : seedFirstRooted l.val ⊆ seedFirst l.val := Finset.filter_subset _ _
  rw [h0, h1, Finset.sum_sdiff hsub]

/-- **The seed as four family sequences, two rests and the polynomial error (exact).** If `G` is
invertible and `γ ≠ 1`, then at cap `L + 2` the seed collision response is `1 − Π` applied to the
two kernel family sequences and to the kernel rest, plus `𝓡` applied to the two image family
sequences and to the image rest, minus `A ((p(G) − G⁻¹) η)`. -/
theorem seedCollisionResponse_eq_families {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) {γ : ℝ} (hγ : γ ≠ 1) (L : ℕ) :
    seedCollisionResponse v γ (L + 2) =
      (seedKernelFamily v γ L false 0 -
          offdiagInverseProjection v (seedKernelFamily v γ L false 0)) +
        (seedKernelFamily v γ L true 0 -
          offdiagInverseProjection v (seedKernelFamily v γ L true 0)) +
        offdiagReceiver v (seedImageFamily v γ L false 0) +
        offdiagReceiver v (seedImageFamily v γ L true 0) +
        (seedRest v γ (L + 2) L (kernelWeight γ) (kernelDeep γ L) -
          offdiagInverseProjection v (seedRest v γ (L + 2) L (kernelWeight γ) (kernelDeep γ L))) +
        offdiagReceiver v (seedRest v γ (L + 3) L (imageWeight γ L) (imageDeep γ L)) -
        offdiagLift v ((aeval (offdiagGram v) (seedRawInversePolynomial γ (L + 2)) -
          (offdiagGram v)⁻¹) *ᵥ eta v) := by
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  have hK : seedKernelFamily v γ L false 0 + seedKernelFamily v γ L true 0 +
      seedRest v γ (L + 2) L (kernelWeight γ) (kernelDeep γ L) =
      ∑ l ∈ Finset.range (L + 2), kernelWeight γ l •
          mpResidual v γ (fun n => (FramedShape.stem n FramedShape.leaf).toShape.matrix v) l +
        ((-1 : ℝ) ^ L * (((L : ℝ) + 2) * (1 - γ) + 1) / (1 - γ) ^ 2) •
          ((FramedShape.stem (L + 2) FramedShape.leaf).toShape.matrix v +
              γ • (FramedShape.stem (L + 1) FramedShape.leaf).toShape.matrix v) := by
    rw [sum_smul_mpResidual_eq v γ (L + 2) (kernelWeight γ), seedRest_eq_sum]
    simp only [seedKernelFamily, Fin.sum_univ_succ, Fin.sum_univ_zero, kernelDeep,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero,
      Fin.val_succ, zero_add, add_zero, seedShape]
    module
  have hI : seedImageFamily v γ L false 0 + seedImageFamily v γ L true 0 +
      seedRest v γ (L + 3) L (imageWeight γ L) (imageDeep γ L) =
      -SeedAlgebra.leafBoundaryCollision v +
        ∑ l ∈ Finset.range (L + 3), imageWeight γ L l •
          mpResidual v γ (fun n => (FramedShape.stem n FramedShape.leaf).toShape.matrix v) l +
        ((-1 : ℝ) ^ L / (1 - γ) ^ 2) •
          ((FramedShape.stem (L + 3) FramedShape.leaf).toShape.matrix v +
            (3 * γ) • (FramedShape.stem (L + 2) FramedShape.leaf).toShape.matrix v +
            (3 * γ ^ 2) • (FramedShape.stem (L + 1) FramedShape.leaf).toShape.matrix v +
            γ ^ 3 • (FramedShape.stem L FramedShape.leaf).toShape.matrix v) := by
    have hb0 : boundaryCoeff d false = -2 := rfl
    have hb1 : boundaryCoeff d true = -(4 / (d : ℝ)) := rfl
    have hs0 : boundaryShape false = GeometricWord.oneSquareFramed 3 1 := rfl
    have hs1 : boundaryShape true = GeometricWord.oneSquareFramed 1 1 := rfl
    rw [sum_smul_mpResidual_eq v γ (L + 3) (imageWeight γ L), seedRest_eq_sum,
      leafBoundaryCollision_eq]
    simp only [seedImageFamily, familyWrap_sum_elim, hb0, hb1, hs0, hs1,
      Fin.sum_univ_succ, Fin.sum_univ_zero, imageDeep, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, zero_add,
      add_zero, seedShape]
    module
  have hP := congrArg (offdiagInverseProjection v) hK
  have hRI := congrArg R hI
  simp only [map_add, map_sum, map_smul] at hP
  simp only [map_add, map_neg, map_sum, map_smul] at hRI
  simp only [hR] at hRI
  have hsumK : -((1 - γ)⁻¹ • ∑ l ∈ Finset.range (L + 2), (((l : ℝ) + 1) * (-1 : ℝ) ^ l) •
          (mpResidual v γ (fun n => (FramedShape.stem n FramedShape.leaf).toShape.matrix v) l -
            offdiagInverseProjection v
              (mpResidual v γ (fun n => (FramedShape.stem n FramedShape.leaf).toShape.matrix v)
                l))) =
      ∑ l ∈ Finset.range (L + 2), kernelWeight γ l •
          mpResidual v γ (fun n => (FramedShape.stem n FramedShape.leaf).toShape.matrix v) l -
        ∑ l ∈ Finset.range (L + 2), kernelWeight γ l • offdiagInverseProjection v
          (mpResidual v γ (fun n => (FramedShape.stem n FramedShape.leaf).toShape.matrix v) l) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [kernelWeight]
    module
  have hsumI : ∑ l ∈ Finset.range (L + 3), (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) •
        offdiagReceiver v
          (mpResidual v γ (fun n => (FramedShape.stem n FramedShape.leaf).toShape.matrix v) l) =
      ∑ l ∈ Finset.range (L + 3), imageWeight γ L l • offdiagReceiver v
          (mpResidual v γ (fun n => (FramedShape.stem n FramedShape.leaf).toShape.matrix v) l) :=
    rfl
  have hPD : offdiagInverseProjection v
        ((FramedShape.stem (L + 2) FramedShape.leaf).toShape.matrix v +
          γ • (FramedShape.stem (L + 1) FramedShape.leaf).toShape.matrix v) =
      offdiagInverseProjection v ((FramedShape.stem (L + 2) FramedShape.leaf).toShape.matrix v) +
        γ • offdiagInverseProjection v
          ((FramedShape.stem (L + 1) FramedShape.leaf).toShape.matrix v) := by
    rw [map_add, map_smul]
  have hRD : offdiagReceiver v
        ((FramedShape.stem (L + 3) FramedShape.leaf).toShape.matrix v +
          (3 * γ) • (FramedShape.stem (L + 2) FramedShape.leaf).toShape.matrix v +
          (3 * γ ^ 2) • (FramedShape.stem (L + 1) FramedShape.leaf).toShape.matrix v +
          γ ^ 3 • (FramedShape.stem L FramedShape.leaf).toShape.matrix v) =
      offdiagReceiver v ((FramedShape.stem (L + 3) FramedShape.leaf).toShape.matrix v) +
        (3 * γ) • offdiagReceiver v ((FramedShape.stem (L + 2) FramedShape.leaf).toShape.matrix v) +
        (3 * γ ^ 2) •
          offdiagReceiver v ((FramedShape.stem (L + 1) FramedShape.leaf).toShape.matrix v) +
        γ ^ 3 • offdiagReceiver v ((FramedShape.stem L FramedShape.leaf).toShape.matrix v) := by
    simp only [← hR, map_add, map_smul]
  rw [seedCollisionResponse_eq v hG hγ L]
  linear_combination (norm := module) hsumK - hK + hP -
    ((-1 : ℝ) ^ L * (((L : ℝ) + 2) * (1 - γ) + 1) / (1 - γ) ^ 2) • hPD - hRI +
    ((-1 : ℝ) ^ L / (1 - γ) ^ 2) • hRD + hsumI

end RemainingScaffold

namespace GeometricWord

open OriginalEstimatesProof PatternExpansion

/-- The traversals of the rest members: the seed-term traversals and the leaf-rooted stem
traversals of the deep stems. -/
private noncomputable def seedRestTraversal (n L : ℕ) :
    ∀ j : SeedRestIdx n, Traversal (seedRestShape n L j)
  | .inl ⟨l, i⟩ => seedTermTraversal l.val i
  | .inr i => stemTraversal FramedShape.leaf leafTraversal (L + i.val)

/-- Deep stems: `γ^{(k+1)/2} ≤ (√γ)^L ≤ (87/100)^L ≤ d⁻¹` for `k ≥ L ≥ 8 log d`. -/
private theorem rpow_add_one_div_two_le_inv {d : ℕ} {γ : ℝ} (hx0 : (0 : ℝ) < d) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 3 / 4) {L k : ℕ} (hL8 : 8 * Real.log d ≤ L) (hk : L ≤ k) :
    γ ^ (((k : ℝ) + 1) / 2) ≤ (d : ℝ)⁻¹ := by
  have hs : γ ^ (((k : ℝ) + 1) / 2) = Real.sqrt γ ^ (k + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hγ0]
    congr 1
    push_cast
    ring
  have hsq : Real.sqrt γ ≤ 87 / 100 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  rw [hs]
  calc Real.sqrt γ ^ (k + 1) ≤ (87 / 100 : ℝ) ^ (k + 1) :=
        pow_le_pow_left₀ (Real.sqrt_nonneg γ) hsq _
    _ ≤ (87 / 100 : ℝ) ^ L := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ (d : ℝ)⁻¹ := pow_le_inv_of_eight_mul_log_le hx0 hL8

/-- **The seed rests are Frobenius-small.** For `n, L + 3 ≤ κ log d`, `L ≥ 8 log d` and weights
`|w l| ≤ B (l + 1)`, `|δ i| ≤ B (L + 1)`, a seed rest has Frobenius norm `≤ d^e` except with
probability `d^(-5)`, eventually in `d`: the second-order terms have `effTwice ≤ −2`, the defects
are `O((l+1)/d)` and the deep stems weigh `γ^{L/2} ≤ d^{-1.15}`. -/
theorem eventually_seedRest_frob_failure_le_rate (κ B : ℝ)
    (e : ℝ) (he : -(1/2) < e) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ (n L : ℕ) (w : ℕ → ℝ) (δ : Fin 4 → ℝ), (n : ℝ) ≤ κ * Real.log d →
        8 * Real.log d ≤ L → (L : ℝ) + 3 ≤ κ * Real.log d →
        (∀ l, |w l| ≤ B * ((l : ℝ) + 1)) → (∀ i, |δ i| ≤ B * ((L : ℝ) + 1)) →
        gaussianSample d m {v | ¬frobInner (seedRest v γ n L w δ) (seedRest v γ n L w δ) ≤
          ((d : ℝ) ^ e) ^ 2} ≤ ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) := by
  obtain ⟨C₀, hC₀, hC₀m⟩ := seedTerm_mass_le
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 10000 * max κ 0 + 3 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |κ| + 2 := ⟨_, rfl⟩
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = |B| * (C₀ + 6) * K ^ 5 := ⟨_, rfl⟩
  obtain ⟨q,hq,hgap,-⟩ := exists_family_trace_order he
  filter_upwards [eventually_combination_frob_failure_le 8 6 5 9 q 5 hq (3 * κ) 7 Cst
      1 (-e) 5 hgap, Filter.eventually_ge_atTop (1 : ℕ),
    eventually_const_le_rpow (C₀ * A) (by norm_num : (0 : ℝ) < 1 / 10000)] with d hL1 hd1 hd2
  intro m γ hcal hγ hγ1 n L w δ hn hL8 hL3 hw hδ
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  have hγ0 : 0 < γ := by linarith
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hx1
  have hd0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr hx0.le
  have hB0 : 0 ≤ B := by
    have h := hw 0
    rw [Nat.cast_zero, zero_add, mul_one] at h
    exact (abs_nonneg _).trans h
  -- `C₀ (l + 1) ≤ d` for every level `l < n`
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (d : ℝ) ^ (1 / 10000 : ℝ) := ⟨_, rfl⟩
  rw [← hy] at hd2
  have hy1 : 1 ≤ y := by
    rw [hy]
    exact Real.one_le_rpow hx1 (by norm_num)
  have hyd : y ^ 10000 = (d : ℝ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hnA : (n : ℝ) + 3 ≤ A * y := by
    rw [hA, hy]
    exact add_three_le_mul_rpow_of_le_mul_log hd1 hn
  have hCl : ∀ l : ℕ, l < n → C₀ * ((l : ℝ) + 1) ≤ d := by
    intro l hl
    have hl1 : l + 1 ≤ n := hl
    have hl' : (l : ℝ) + 1 ≤ (n : ℝ) + 3 := by
      have : ((l + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hl1
      push_cast at this
      linarith
    calc C₀ * ((l : ℝ) + 1) ≤ C₀ * (A * y) := mul_le_mul_of_nonneg_left (hl'.trans hnA) hC₀.le
      _ = (C₀ * A) * y := by ring
      _ ≤ y * y := mul_le_mul_of_nonneg_right hd2 (by linarith)
      _ = y ^ 2 := by ring
      _ ≤ y ^ 10000 := pow_le_pow_right₀ hy1 (by norm_num)
      _ = d := hyd
  -- the GW data of the members
  have hadm : ∀ j, seedRestCoeff d m γ n w δ j ≠ 0 → Admissible (seedRestShape n L j) := by
    rintro (⟨l, i⟩ | i) hj
    · change w l.val * seedTermCoeff d m γ l.val i ≠ 0 at hj
      exact seedTermShape_admissible l.val i (right_ne_zero_of_mul hj)
    · exact seed_admissible (L + i.val)
  have hdeg : ∀ j x, activeDegree (seedRestShape n L j) x ≤ 8 := by
    rintro (⟨l, i⟩ | i) x
    · exact seedTermShape_activeDegree_le l.val i x
    · exact (seed_activeDegree_le (L + i.val) x).trans (by norm_num)
  have hidx : ∀ j s t, (seedRestShape n L j).index s t ≤ 6 := by
    rintro (⟨l, i⟩ | i) s t
    · exact seedTermShape_index_le l.val i s t
    · exact (seed_index_le (L + i.val) s t).trans (by norm_num)
  have hsize : ∀ j, (((seedRestShape n L j).squares + (seedRestShape n L j).circles : ℕ) : ℝ) ≤
      3 * κ * Real.log d + 7 := by
    rintro (⟨l, i⟩ | i)
    · have h1 := seedTermShape_size_le l.val i
      have h2 : (seedTermShape l.val i).squares + (seedTermShape l.val i).circles ≤ 3 * n + 7 := by
        omega
      have h3 : (((seedTermShape l.val i).squares + (seedTermShape l.val i).circles : ℕ) : ℝ) ≤
          3 * (n : ℝ) + 7 := by exact_mod_cast h2
      show (((seedTermShape l.val i).squares + (seedTermShape l.val i).circles : ℕ) : ℝ) ≤ _
      linarith
    · have h1 := seed_size (L + i.val)
      have h2 : (seedShape (L + i.val)).squares + (seedShape (L + i.val)).circles ≤ 3 * L + 13 := by
        omega
      have h3 : (((seedShape (L + i.val)).squares + (seedShape (L + i.val)).circles : ℕ) : ℝ) ≤
          3 * (L : ℝ) + 13 := by exact_mod_cast h2
      show (((seedShape (L + i.val)).squares + (seedShape (L + i.val)).circles : ℕ) : ℝ) ≤ _
      linarith
  have hexc : ∀ j, (seedRestTraversal n L j).exceptionalCount ≤ 5 := by
    rintro (⟨l, i⟩ | i)
    · exact seedTermTraversal_exceptionalCount_le l.val i
    · exact (stem_leafTraversal_spec (L + i.val)).1.le.trans (Nat.zero_le _)
  have hroots : ∀ j, (seedRestTraversal n L j).roots.card ≤ 9 := by
    rintro (⟨l, i⟩ | i)
    · exact seedTermTraversal_roots_card_le l.val i
    · exact (stem_leafTraversal_spec (L + i.val)).2.trans (by norm_num)
  -- the mass
  have hterm : ∀ l : Fin n, ∑ i : SeedTerm l.val, |seedRestCoeff d m γ n w δ (.inl ⟨l, i⟩)| *
      shapeWeight d γ (seedRestShape n L (.inl ⟨l, i⟩)) ≤
        B * C₀ * ((n : ℝ) + 2) ^ 4 * (d : ℝ)⁻¹ := by
    intro l
    have hl1 : l.val + 1 ≤ n := l.isLt
    have hl : (l.val : ℝ) + 1 ≤ n := by
      have : ((l.val + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hl1
      push_cast at this
      exact this
    have h1 : ∑ i : SeedTerm l.val, |seedRestCoeff d m γ n w δ (.inl ⟨l, i⟩)| *
        shapeWeight d γ (seedRestShape n L (.inl ⟨l, i⟩)) =
        |w l.val| * ∑ i : SeedTerm l.val, |seedTermCoeff d m γ l.val i| *
          shapeWeight d γ (seedTermShape l.val i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show |w l.val * seedTermCoeff d m γ l.val i| * shapeWeight d γ (seedTermShape l.val i) = _
      rw [abs_mul, mul_assoc]
    have h2 := hC₀m l.val hcal hγ hγ1 (hCl l.val l.isLt)
    have hγl : γ ^ ((l.val : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one hγ0.le (by linarith) (by positivity)
    have hγl0 : 0 ≤ γ ^ ((l.val : ℝ) / 2) := Real.rpow_nonneg hγ0.le _
    have hl2 : (l.val : ℝ) + 2 ≤ n + 2 := by linarith
    have e1 : ((l.val : ℝ) + 2) ^ 3 ≤ ((n : ℝ) + 2) ^ 3 := pow_le_pow_left₀ (by positivity) hl2 3
    have e2 : ((l.val : ℝ) + 1) * ((l.val : ℝ) + 2) ^ 3 * γ ^ ((l.val : ℝ) / 2) ≤
        ((n : ℝ) + 2) ^ 4 := by
      calc ((l.val : ℝ) + 1) * ((l.val : ℝ) + 2) ^ 3 * γ ^ ((l.val : ℝ) / 2)
          ≤ ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ 3 * 1 :=
            mul_le_mul (mul_le_mul (by linarith) e1 (by positivity) (by positivity)) hγl hγl0
              (by positivity)
        _ = ((n : ℝ) + 2) ^ 4 := by ring
    have e3 : 0 ≤ B * C₀ * (d : ℝ)⁻¹ := mul_nonneg (mul_nonneg hB0 hC₀.le) hd0
    have e4 : 0 ≤ C₀ * ((l.val : ℝ) + 2) ^ 3 * γ ^ ((l.val : ℝ) / 2) * (d : ℝ)⁻¹ :=
      mul_nonneg (mul_nonneg (mul_nonneg hC₀.le (by positivity)) hγl0) hd0
    rw [h1]
    calc |w l.val| * ∑ i : SeedTerm l.val, |seedTermCoeff d m γ l.val i| *
          shapeWeight d γ (seedTermShape l.val i)
        ≤ |w l.val| * (C₀ * ((l.val : ℝ) + 2) ^ 3 * γ ^ ((l.val : ℝ) / 2) * (d : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ ≤ (B * ((l.val : ℝ) + 1)) *
            (C₀ * ((l.val : ℝ) + 2) ^ 3 * γ ^ ((l.val : ℝ) / 2) * (d : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (hw l.val) e4
      _ = (B * C₀ * (d : ℝ)⁻¹) *
            (((l.val : ℝ) + 1) * ((l.val : ℝ) + 2) ^ 3 * γ ^ ((l.val : ℝ) / 2)) := by ring
      _ ≤ (B * C₀ * (d : ℝ)⁻¹) * ((n : ℝ) + 2) ^ 4 := mul_le_mul_of_nonneg_left e2 e3
      _ = B * C₀ * ((n : ℝ) + 2) ^ 4 * (d : ℝ)⁻¹ := by ring
  have hfirst : ∑ l : Fin n, ∑ i : SeedTerm l.val,
      |seedRestCoeff d m γ n w δ (.inl ⟨l, i⟩)| *
        shapeWeight d γ (seedRestShape n L (.inl ⟨l, i⟩)) ≤
        B * C₀ * ((n : ℝ) + 2) ^ 5 * (d : ℝ)⁻¹ := by
    have e3 : 0 ≤ B * C₀ * ((n : ℝ) + 2) ^ 4 * (d : ℝ)⁻¹ :=
      mul_nonneg (mul_nonneg (mul_nonneg hB0 hC₀.le) (by positivity)) hd0
    calc _ ≤ ∑ _l : Fin n, B * C₀ * ((n : ℝ) + 2) ^ 4 * (d : ℝ)⁻¹ :=
          Finset.sum_le_sum fun l _ => hterm l
      _ = (n : ℝ) * (B * C₀ * ((n : ℝ) + 2) ^ 4 * (d : ℝ)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 2) * (B * C₀ * ((n : ℝ) + 2) ^ 4 * (d : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (by linarith) e3
      _ = B * C₀ * ((n : ℝ) + 2) ^ 5 * (d : ℝ)⁻¹ := by ring
  have hsecond : ∑ i : Fin 4, |seedRestCoeff d m γ n w δ (.inr i)| *
      shapeWeight d γ (seedRestShape n L (.inr i)) ≤
        4 * (B * ((L : ℝ) + 1) * (Real.sqrt 2 * (d : ℝ)⁻¹)) := by
    have hBL : 0 ≤ B * ((L : ℝ) + 1) := mul_nonneg hB0 (by positivity)
    calc _ ≤ ∑ _i : Fin 4, B * ((L : ℝ) + 1) * (Real.sqrt 2 * (d : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun i _ => ?_
          show |δ i| * shapeWeight d γ (seedShape (L + i.val)) ≤ _
          rw [seed_shapeWeight]
          have h1 := rpow_add_one_div_two_le_inv hx0 hγ0.le hγ1 hL8 (Nat.le_add_right L i.val)
          calc |δ i| * (γ ^ ((((L + i.val : ℕ) : ℝ) + 1) / 2) * Real.sqrt 2)
              ≤ (B * ((L : ℝ) + 1)) * ((d : ℝ)⁻¹ * Real.sqrt 2) :=
                mul_le_mul (hδ i) (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
                  (mul_nonneg (Real.rpow_nonneg hγ0.le _) (Real.sqrt_nonneg _)) hBL
            _ = B * ((L : ℝ) + 1) * (Real.sqrt 2 * (d : ℝ)⁻¹) := by ring
      _ = 4 * (B * ((L : ℝ) + 1) * (Real.sqrt 2 * (d : ℝ)⁻¹)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  have hK0 : 0 ≤ |κ| := abs_nonneg κ
  have hX1 : (n : ℝ) + 2 ≤ K * (Real.log d + 1) := by
    have h1 : κ * Real.log d ≤ |κ| * Real.log d := mul_le_mul_of_nonneg_right (le_abs_self κ) hlog0
    have h2 : K * (Real.log d + 1) = |κ| * Real.log d + |κ| + 2 * Real.log d + 2 := by
      rw [hK]; ring
    rw [h2]
    linarith
  have hX2 : (L : ℝ) + 1 ≤ K * (Real.log d + 1) := by
    have h1 : κ * Real.log d ≤ |κ| * Real.log d := mul_le_mul_of_nonneg_right (le_abs_self κ) hlog0
    have h2 : K * (Real.log d + 1) = |κ| * Real.log d + |κ| + 2 * Real.log d + 2 := by
      rw [hK]; ring
    rw [h2]
    linarith
  have hX0 : 1 ≤ K * (Real.log d + 1) := by
    have h2 : K * (Real.log d + 1) = |κ| * Real.log d + |κ| + 2 * Real.log d + 2 := by
      rw [hK]; ring
    rw [h2]
    linarith [abs_nonneg κ, mul_nonneg (abs_nonneg κ) hlog0]
  have hS2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hXn : ((n : ℝ) + 2) ^ 5 ≤ (K * (Real.log d + 1)) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hX1 5
  have hXL : (L : ℝ) + 1 ≤ (K * (Real.log d + 1)) ^ 5 :=
    hX2.trans (le_self_pow₀ hX0 (by norm_num))
  have hmass : ∑ j, |seedRestCoeff d m γ n w δ j| * shapeWeight d γ (seedRestShape n L j) ≤
      Cst * (Real.log d + 1) ^ 5 * (d : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one, Fintype.sum_sum_type, Fintype.sum_sigma]
    have hBC : 0 ≤ B * C₀ * (d : ℝ)⁻¹ := mul_nonneg (mul_nonneg hB0 hC₀.le) hd0
    have hB4 : 0 ≤ 4 * B * (d : ℝ)⁻¹ := mul_nonneg (mul_nonneg (by norm_num) hB0) hd0
    have hS0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    calc _ ≤ B * C₀ * ((n : ℝ) + 2) ^ 5 * (d : ℝ)⁻¹ +
          4 * (B * ((L : ℝ) + 1) * (Real.sqrt 2 * (d : ℝ)⁻¹)) := add_le_add hfirst hsecond
      _ = (B * C₀ * (d : ℝ)⁻¹) * ((n : ℝ) + 2) ^ 5 +
          (4 * B * (d : ℝ)⁻¹) * (((L : ℝ) + 1) * Real.sqrt 2) := by ring
      _ ≤ (B * C₀ * (d : ℝ)⁻¹) * (K * (Real.log d + 1)) ^ 5 +
          (4 * B * (d : ℝ)⁻¹) * ((K * (Real.log d + 1)) ^ 5 * (3 / 2)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hXn hBC)
            (mul_le_mul_of_nonneg_left (mul_le_mul hXL hS2 hS0 ?_) hB4)
          exact (by positivity : (0 : ℝ) ≤ (L : ℝ) + 1).trans hXL
      _ = Cst * (Real.log d + 1) ^ 5 * (d : ℝ)⁻¹ := by
          rw [hCst, abs_of_nonneg hB0]
          ring
  have key := hL1 m γ hcal hγ hγ1 (seedRestShape n L) (seedRestTraversal n L)
    (seedRestCoeff d m γ n w δ) (fun v => seedRest_isSymm v γ n L w δ) hadm hdeg hidx hsize
    hexc hroots hmass
  simp only [neg_neg] at key
  exact key

/-- The original quarter-power radius as a specialization of the trace-order estimate. -/
theorem eventually_seedRest_frob_failure_le (κ B : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ (n L : ℕ) (w : ℕ → ℝ) (δ : Fin 4 → ℝ), (n : ℝ) ≤ κ * Real.log d →
        8 * Real.log d ≤ L → (L : ℝ) + 3 ≤ κ * Real.log d →
        (∀ l, |w l| ≤ B * ((l : ℝ) + 1)) → (∀ i, |δ i| ≤ B * ((L : ℝ) + 1)) →
        gaussianSample d m {v | ¬frobInner (seedRest v γ n L w δ) (seedRest v γ n L w δ) ≤
          ((d : ℝ) ^ (-1 / 4 : ℝ)) ^ 2} ≤ ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) :=
  eventually_seedRest_frob_failure_le_rate κ B (-1/4) (by norm_num)

end GeometricWord

end EllipsoidFitting.Graph
