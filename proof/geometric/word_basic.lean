import graph.dimension_deficit
import random_matrix.hermite_wick

/-!
# Generic geometric word bound: shapes, traversals and the separator

For arbitrary bipartite shapes (any Hermite indices), a nonzero Gaussian overlap pattern of a
trace word repeats every active edge class in two blocks. For admissible shapes, every interior
block also carries a middle occurrence, and the weighted middle total plus twice the weighted class
count equals the total weighted occurrence count. A traversal of a shape is a spanning forest of
its active graph with arbitrary roots and an injective visit rank; its roots, branching factors and
exceptional vertices are the only traversal data entering the geometric word bound.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.GeometricWord
open OriginalEstimatesProof

/-- For `n > 0` the sample Hermite polynomial `h_n` has Gaussian mean zero. -/
theorem integral_sampleHermite_eq_zero_of_pos (d n : ℕ) (hn : 0 < n) :
    (∫ x : ℝ, (sampleHermite d n).eval x ∂gaussianReal 0 (d : ℝ≥0)⁻¹) = 0 := by
  have h := Wick.hermite_product_wick_expansion_fintype d (fun _ : Unit => n)
  simp only [Fintype.prod_unique, Fintype.sum_unique] at h
  rw [h]
  have hempty : IsEmpty (Wick.Pairing (fun s : (Σ _ : Unit, Fin n) => s.1)) := by
    constructor
    intro e
    exact e.property.2 ⟨(), ⟨0, hn⟩⟩ rfl
  rw [Nat.card_of_isEmpty]
  simp

/-- In a nonzero overlap pattern (any Hermite indices), the coordinate class of an edge of
positive index in block `i` carries an edge of positive index in another block. -/
theorem active_coordinate_repeats_any {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (b : Fin (τ i).squares) (e : Fin (τ i).circles)
    (hpos : 0 < (τ i).index b e) :
    ∃ j, j ≠ i ∧ ActiveCoordinateAt p
      (Quotient.mk p.square ⟨i, b⟩) (Quotient.mk p.circle ⟨i, e⟩) j := by
  classical
  by_contra hn
  have hunique : ∀ j, ActiveCoordinateAt p
      (Quotient.mk p.square ⟨i, b⟩) (Quotient.mk p.circle ⟨i, e⟩) j → j = i := by
    intro j hj
    by_contra hji
    exact hn ⟨j, hji, hj⟩
  have hz : overlapCoordinateMoment d p
      (Quotient.mk p.square ⟨i, b⟩) (Quotient.mk p.circle ⟨i, e⟩) = 0 := by
    unfold overlapCoordinateMoment
    simp_rw [coordinateProduct_eq_singleton d p _ _ i b e rfl rfl hunique]
    exact integral_sampleHermite_eq_zero_of_pos d _ hpos
  exact overlapCoordinateMoment_ne_zero p h _ _ hz

/-- Circles reachable from the left boundary through positive-index edges. -/
inductive Reach (τ : BipartiteShape) : Fin τ.circles → Prop
  | base : Reach τ τ.left
  | step {c c' : Fin τ.circles} (s : Fin τ.squares) :
      Reach τ c → 0 < τ.index s c → 0 < τ.index s c' → Reach τ c'

/-- Admissibility, the structural hypotheses of the geometric word bound: every square and every
circle is active, and the right boundary circle is reachable from the left one. -/
structure Admissible (τ : BipartiteShape) : Prop where
  square_active : ∀ s, ∃ c, τ.index s c ≠ 0
  circle_active : ∀ c, ∃ s, τ.index s c ≠ 0
  connected : Reach τ τ.right

/-- In a nonzero overlap pattern of an admissible word, every square class occurs in at least two
blocks. -/
theorem square_repeats {k : ℕ} {τ : Fin k → BipartiteShape} (d : ℕ)
    (p : TraceOverlapPattern τ) (hadm : ∀ i, Admissible (τ i)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (b : Fin (τ i).squares) :
    ∃ j, j ≠ i ∧ ∃ b', p.square.r ⟨i, b⟩ ⟨j, b'⟩ := by
  obtain ⟨e, he⟩ := (hadm i).square_active b
  obtain ⟨j, hji, b', e', _, hbs, _⟩ :=
    active_coordinate_repeats_any d p h i b e (Nat.pos_of_ne_zero he)
  exact ⟨j, hji, b', Quotient.exact hbs.symm⟩

/-- In a nonzero overlap pattern of an admissible word, every circle class occurs in at least two
blocks. -/
theorem circle_repeats {k : ℕ} {τ : Fin k → BipartiteShape} (d : ℕ)
    (p : TraceOverlapPattern τ) (hadm : ∀ i, Admissible (τ i)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (e : Fin (τ i).circles) :
    ∃ j, j ≠ i ∧ ∃ e', p.circle.r ⟨i, e⟩ ⟨j, e'⟩ := by
  obtain ⟨b, hb⟩ := (hadm i).circle_active e
  obtain ⟨j, hji, b', e', _, _, hec⟩ :=
    active_coordinate_repeats_any d p h i b e (Nat.pos_of_ne_zero hb)
  exact ⟨j, hji, e', Quotient.exact hec.symm⟩

/-- A circle occurrence that is not a middle occurrence lies in the first or the last block of its
class. -/
theorem circle_first_or_last_of_not_middle {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (e : Fin (τ i).circles)
    (h : ¬BlockMiddleCircle p i e) :
    circleFirst p ⟨i, e⟩ = i ∨ circleLast p ⟨i, e⟩ = i := by
  classical
  by_cases hf : circleFirst p ⟨i, e⟩ = i
  · exact Or.inl hf
  · by_cases hr : circleLast p ⟨i, e⟩ = i
    · exact Or.inr hr
    · exact False.elim (h ⟨lt_of_le_of_ne (circleFirst_le_block p i e) hf,
        lt_of_le_of_ne (block_le_circleLast p i e) (Ne.symm hr)⟩)

/-- Separator lemma: every interior block of a nonzero overlap pattern of an
admissible word carries a middle occurrence. -/
theorem interior_block_has_middle {k : ℕ} {τ : Fin k → BipartiteShape} (d : ℕ)
    (p : TraceOverlapPattern τ) (hadm : ∀ i, Admissible (τ i)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hi0 : 0 < i.val) (hi1 : i.val + 1 < k) :
    1 ≤ 2 * (middleSquares p i).card + (middleCircles p i).card := by
  classical
  by_contra hnot
  have hnoSq : ∀ b, ¬ BlockMiddleSquare p i b := by
    intro b hb
    have : 0 < (middleSquares p i).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    omega
  have hnoCi : ∀ e, ¬ BlockMiddleCircle p i e := by
    intro e he
    have : 0 < (middleCircles p i).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    omega
  -- an active edge cannot join a first-appearing endpoint to a last-appearing one
  have hFL : ∀ b e, 0 < (τ i).index b e → squareFirst p ⟨i, b⟩ = i →
      circleLast p ⟨i, e⟩ = i → False := by
    intro b e hpos hsf hcl
    obtain ⟨j, hji, b', e', _, hbs, hce⟩ := active_coordinate_repeats_any d p h i b e hpos
    have h1 : i ≤ j := by
      have hle := firstAppearance_le p.square Sigma.fst ⟨j, b'⟩
      rw [hbs] at hle
      change squareFirst p ⟨i, b⟩ ≤ j at hle
      rw [hsf] at hle
      exact hle
    have h2 : j ≤ i := by
      have hle := le_lastAppearance p.circle Sigma.fst ⟨j, e'⟩
      rw [hce] at hle
      change j ≤ circleLast p ⟨i, e⟩ at hle
      rw [hcl] at hle
      exact hle
    exact hji (le_antisymm h2 h1)
  have hLF : ∀ b e, 0 < (τ i).index b e → squareLast p ⟨i, b⟩ = i →
      circleFirst p ⟨i, e⟩ = i → False := by
    intro b e hpos hsl hcf
    obtain ⟨j, hji, b', e', _, hbs, hce⟩ := active_coordinate_repeats_any d p h i b e hpos
    have h1 : j ≤ i := by
      have hle := le_lastAppearance p.square Sigma.fst ⟨j, b'⟩
      rw [hbs] at hle
      change j ≤ squareLast p ⟨i, b⟩ at hle
      rw [hsl] at hle
      exact hle
    have h2 : i ≤ j := by
      have hle := firstAppearance_le p.circle Sigma.fst ⟨j, e'⟩
      rw [hce] at hle
      change circleFirst p ⟨i, e⟩ ≤ j at hle
      rw [hcf] at hle
      exact hle
    exact hji (le_antisymm h1 h2)
  -- the left boundary of an interior block appeared in the previous block
  have hleftFirst : circleFirst p ⟨i, (τ i).left⟩ < i := by
    let j : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hji : j < i := by change i.val - 1 < i.val; omega
    have hnext : nextIndex j = i := by
      apply Fin.ext
      change (i.val - 1 + 1) % k = i.val
      have hp : i.val - 1 + 1 = i.val := by omega
      rw [hp, Nat.mod_eq_of_lt i.isLt]
    have hrel := p.trace_boundary j
    rw [hnext] at hrel
    have heq : circleFirst p ⟨j, (τ j).right⟩ = circleFirst p ⟨i, (τ i).left⟩ :=
      congrArg (firstAppearance p.circle Sigma.fst) (Quotient.sound hrel)
    have hmin := circleFirst_le_block p j (τ j).right
    rw [heq] at hmin
    exact lt_of_le_of_lt hmin hji
  -- the right boundary of an interior block reappears in the next block
  have hrightLast : i < circleLast p ⟨i, (τ i).right⟩ := by
    have hij : i < nextIndex i := by
      change i.val < (i.val + 1) % k
      rw [Nat.mod_eq_of_lt hi1]
      omega
    have heq : circleLast p ⟨i, (τ i).right⟩ =
        circleLast p ⟨nextIndex i, (τ (nextIndex i)).left⟩ :=
      congrArg (lastAppearance p.circle Sigma.fst) (Quotient.sound (p.trace_boundary i))
    have hmax := block_le_circleLast p (nextIndex i) (τ (nextIndex i)).left
    rw [← heq] at hmax
    exact lt_of_lt_of_le hij hmax
  -- every circle reachable from the left boundary is last-appearing in block i
  have hreach : ∀ c, Reach (τ i) c → circleLast p ⟨i, c⟩ = i := by
    intro c hc
    induction hc with
    | base =>
      rcases circle_first_or_last_of_not_middle p i (τ i).left (hnoCi _) with hf | hl
      · exact absurd hf (ne_of_lt hleftFirst)
      · exact hl
    | @step c₀ c₁ s _ hpos hpos' ih =>
      have hsl : squareLast p ⟨i, s⟩ = i := by
        rcases square_first_or_last_of_not_middle p i s (hnoSq s) with hf | hl
        · exact False.elim (hFL s c₀ hpos hf ih)
        · exact hl
      rcases circle_first_or_last_of_not_middle p i c₁ (hnoCi c₁) with hf | hl
      · exact False.elim (hLF s c₁ hpos' hsl hf)
      · exact hl
  have hr := hreach _ (hadm i).connected
  rw [hr] at hrightLast
  exact lt_irrefl _ hrightLast

/-- For admissible words with a nonzero overlap moment, the weighted middle total plus twice the
weighted class count is the total weighted occurrence count. -/
theorem weightedMiddleTotal_class_count_generic {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hadm : ∀ i, Admissible (τ i))
    (h : overlapMoment d p ≠ 0) :
    weightedMiddleTotal p + 2 *
      (2 * Nat.card (Quotient p.square) + Nat.card (Quotient p.circle)) =
      ∑ i, (2 * (τ i).squares + (τ i).circles) := by
  classical
  have hsq := middle_occurrence_card p.square Sigma.fst (by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij hab
    change i = j at hij
    subst j
    have heq := p.square_injective i a b hab
    subst b
    rfl) (fun C => firstAppearance_lt_lastAppearance p.square Sigma.fst (by
      intro a
      obtain ⟨j, hji, b, hab⟩ := square_repeats d p hadm h a.1 a.2
      exact ⟨⟨j, b⟩, hji, hab⟩) C)
  have hci := middle_occurrence_card p.circle Sigma.fst (by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij hab
    change i = j at hij
    subst j
    have heq := p.circle_injective i a b hab
    subst b
    rfl) (fun C => firstAppearance_lt_lastAppearance p.circle Sigma.fst (by
      intro a
      obtain ⟨j, hji, e, hae⟩ := circle_repeats d p hadm h a.1 a.2
      exact ⟨⟨j, e⟩, hji, hae⟩) C)
  -- count the middle appearances block by block
  rw [← Finset.univ_sigma_univ, Finset.filter_sigma, Finset.card_sigma] at hsq hci
  change ∑ i, (middleSquares p i).card + _ = _ at hsq
  change ∑ i, (middleCircles p i).card + _ = _ at hci
  simp only [Fintype.card_sigma, Fintype.card_fin] at hsq hci
  have htotal : weightedMiddleTotal p =
      2 * (∑ i : Fin k, (middleSquares p i).card) +
        (∑ i : Fin k, (middleCircles p i).card) := by
    simp only [weightedMiddleTotal, Finset.sum_add_distrib, Finset.mul_sum]
  have hsplit : (∑ i, (2 * (τ i).squares + (τ i).circles)) =
      2 * (∑ i, (τ i).squares) + ∑ i, (τ i).circles := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit]
  omega

/-- For admissible words with a nonzero overlap moment, the weighted middle total is at least
`k − 2`. -/
theorem weightedMiddleTotal_ge_generic {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hadm : ∀ i, Admissible (τ i))
    (h : overlapMoment d p ≠ 0) : k - 2 ≤ weightedMiddleTotal p := by
  classical
  let P : Fin k → Prop := fun i => 0 < i.val ∧ i.val + 1 < k
  have hle : (Finset.univ.filter P).card ≤ weightedMiddleTotal p := by
    unfold weightedMiddleTotal
    calc (Finset.univ.filter P).card = ∑ i ∈ Finset.univ.filter P, 1 := by simp
      _ ≤ ∑ i ∈ Finset.univ.filter P,
            (2 * (middleSquares p i).card + (middleCircles p i).card) := by
          apply Finset.sum_le_sum
          intro i hi
          have hP := (Finset.mem_filter.mp hi).2
          exact interior_block_has_middle d p hadm h i hP.1 hP.2
      _ ≤ ∑ i, (2 * (middleSquares p i).card + (middleCircles p i).card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.zero_le _)
  have hcompl : (Finset.univ.filter (fun i : Fin k => ¬ P i)).card ≤ 2 := by
    have hsub : Finset.univ.filter (fun i : Fin k => ¬ P i) ⊆
        Finset.univ.filter (fun i : Fin k => i.val = 0) ∪
          Finset.univ.filter (fun i : Fin k => i.val + 1 = k) := by
      intro i hi
      have hnP := (Finset.mem_filter.mp hi).2
      have hlt := i.isLt
      simp only [P, not_and_or, not_lt] at hnP
      rcases hnP with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have h0 : (Finset.univ.filter (fun i : Fin k => i.val = 0)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      apply Fin.ext
      have := (Finset.mem_filter.mp ha).2
      have := (Finset.mem_filter.mp hb).2
      omega
    have h1 : (Finset.univ.filter (fun i : Fin k => i.val + 1 = k)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      apply Fin.ext
      have := (Finset.mem_filter.mp ha).2
      have := (Finset.mem_filter.mp hb).2
      omega
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) P
  simp only [Finset.card_univ, Fintype.card_fin] at htot
  omega

/-! ## Traversals -/

/-- Number of active neighbors of a vertex. -/
noncomputable def activeDegree (τ : BipartiteShape) (x : τ.Vertex) : ℕ :=
  (Finset.univ.filter (fun y => τ.Adjacent x y)).card

/-- A spanning forest of the active graph with an injective visit rank: every vertex outside
`roots` has an adjacent parent visited earlier. The roots are arbitrary vertices; each root costs a
factor `(4n+1)·n` in the geometric word bound, with `n` the number of vertex occurrences. -/
structure Traversal (τ : BipartiteShape) where
  roots : Finset τ.Vertex
  rank : τ.Vertex → ℕ
  rank_injective : Function.Injective rank
  parent : τ.Vertex → τ.Vertex
  parent_adj : ∀ x, x ∉ roots → τ.Adjacent (parent x) x
  parent_lt : ∀ x, x ∉ roots → rank (parent x) < rank x

/-- `n.descFactorial` is monotone in the number of factors as long as it stays `≤ n`. -/
private theorem descFactorial_le_descFactorial_of_le {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    n.descFactorial a ≤ n.descFactorial b := by
  rw [← Nat.descFactorial_mul_descFactorial hab]
  exact Nat.le_mul_of_pos_left _ (Nat.descFactorial_pos.mpr (by omega))

namespace Traversal

variable {τ : BipartiteShape} (T : Traversal τ)

/-- The number of active neighbors of `u` visited after `u`. -/
noncomputable def laterDegree (u : τ.Vertex) : ℕ :=
  (Finset.univ.filter (fun y => τ.Adjacent u y ∧ T.rank u < T.rank y)).card

/-- The number of non-root vertices whose parent is `u`. -/
noncomputable def childCount (u : τ.Vertex) : ℕ :=
  (Finset.univ.filter (fun x => x ∉ T.roots ∧ T.parent x = u)).card

/-- The branching factor `ℓ!/(ℓ − c)!` of `u`, with `ℓ = laterDegree u` and `c = childCount u`. -/
noncomputable def branching (u : τ.Vertex) : ℕ :=
  (T.laterDegree u).descFactorial (T.childCount u)

/-- Squares of branching above two and circles of branching above one. -/
def IsExceptional (u : τ.Vertex) : Prop :=
  match u with
  | .inl _ => 2 < T.branching u
  | .inr _ => 1 < T.branching u

/-- The number of exceptional vertices. -/
noncomputable def exceptionalCount : ℕ :=
  (Finset.univ.filter T.IsExceptional).card

/-- The number of active neighbors of the parent of `x` not visited before `x` (`x` included). -/
noncomputable def laterFrom (x : τ.Vertex) : ℕ :=
  (Finset.univ.filter (fun w => τ.Adjacent (T.parent x) w ∧ T.rank x ≤ T.rank w)).card

theorem childCount_le_laterDegree (u : τ.Vertex) : T.childCount u ≤ T.laterDegree u := by
  unfold childCount laterDegree
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨hxr, hxp⟩ := hx
  have hadj := T.parent_adj x hxr
  have hlt := T.parent_lt x hxr
  rw [hxp] at hadj hlt
  exact ⟨hadj, hlt⟩

theorem laterDegree_le_activeDegree (u : τ.Vertex) : T.laterDegree u ≤ activeDegree τ u := by
  unfold laterDegree activeDegree
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact hy.1

theorem branching_le_factorial {Δ : ℕ} (hdeg : ∀ x, activeDegree τ x ≤ Δ) (u : τ.Vertex) :
    T.branching u ≤ Δ.factorial := by
  unfold branching
  calc (T.laterDegree u).descFactorial (T.childCount u)
      ≤ (T.laterDegree u).descFactorial (T.laterDegree u) :=
        descFactorial_le_descFactorial_of_le (T.childCount_le_laterDegree u) le_rfl
    _ = (T.laterDegree u).factorial := Nat.descFactorial_self _
    _ ≤ Δ.factorial := Nat.factorial_le ((T.laterDegree_le_activeDegree u).trans (hdeg u))

/-- For a set `S` of children of `u`, `∏_{x ∈ S} laterFrom x` is at most `laterDegree u` falling
`#S`. -/
private theorem prod_laterFrom_le_descFactorial (u : τ.Vertex) (S : Finset τ.Vertex)
    (hS : ∀ x ∈ S, x ∉ T.roots ∧ T.parent x = u) :
    ∏ x ∈ S, T.laterFrom x ≤ (T.laterDegree u).descFactorial S.card := by
  revert hS
  refine Finset.induction_on_max_value (motive := fun S : Finset τ.Vertex =>
      (∀ x ∈ S, x ∉ T.roots ∧ T.parent x = u) →
        ∏ x ∈ S, T.laterFrom x ≤ (T.laterDegree u).descFactorial S.card) T.rank S ?_ ?_
  · intro _
    simp
  · intro a s has hmax ih hS
    have hs : ∀ x ∈ s, x ∉ T.roots ∧ T.parent x = u :=
      fun x hx => hS x (Finset.mem_insert_of_mem hx)
    obtain ⟨har, hap⟩ := hS a (Finset.mem_insert_self a s)
    have hua : T.rank u < T.rank a := by
      have := T.parent_lt a har
      rw [hap] at this
      exact this
    have hla : T.laterFrom a + s.card ≤ T.laterDegree u := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun w => τ.Adjacent (T.parent a) w ∧ T.rank a ≤ T.rank w)) s := by
        rw [Finset.disjoint_left]
        intro w hw hws
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hle := hmax w hws
        have heq : T.rank w = T.rank a := le_antisymm hle hw.2
        have hwa : w = a := T.rank_injective heq
        rw [hwa] at hws
        exact has hws
      unfold laterFrom laterDegree
      rw [← Finset.card_union_of_disjoint hdisj]
      apply Finset.card_le_card
      intro w hw
      rw [Finset.mem_union] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with hw | hw
      · rw [hap] at hw
        exact ⟨hw.1, lt_of_lt_of_le hua hw.2⟩
      · obtain ⟨hwr, hwp⟩ := hs w hw
        have hadj := T.parent_adj w hwr
        have hlt := T.parent_lt w hwr
        rw [hwp] at hadj hlt
        exact ⟨hadj, hlt⟩
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (by omega) (ih hs)

/-- For a set `S` of children of `u`, `∏_{x ∈ S} laterFrom x ≤ branching u`. -/
theorem prod_laterFrom_children_le (u : τ.Vertex) (S : Finset τ.Vertex)
    (hS : ∀ x ∈ S, x ∉ T.roots ∧ T.parent x = u) :
    ∏ x ∈ S, T.laterFrom x ≤ T.branching u := by
  have hSc : S.card ≤ T.childCount u := by
    unfold childCount
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hS x hx
  exact (prod_laterFrom_le_descFactorial T u S hS).trans
    (descFactorial_le_descFactorial_of_le hSc (T.childCount_le_laterDegree u))

end Traversal

/-! ## Shape weights -/

/-- Total Hermite index of a shape. -/
noncomputable def totalIndex (τ : BipartiteShape) : ℕ := ∑ s, ∑ c, τ.index s c

/-- Twice the operator-norm exponent: `2·squares + circles - 1 - totalIndex`. -/
noncomputable def twiceExponent (τ : BipartiteShape) : ℤ :=
  2 * (τ.squares : ℤ) + τ.circles - 1 - totalIndex τ

/-- The Hermite factorial weight `∏ index!`; it enters with exponent `1/2`. -/
noncomputable def hermiteFactorialWeight (τ : BipartiteShape) : ℕ :=
  ∏ s, ∏ c, (τ.index s c).factorial

end EllipsoidFitting.Graph.GeometricWord
