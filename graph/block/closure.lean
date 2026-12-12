import graph.block.appearances
import graph.cactus_separator

/-!
# Closure

This module collects the following parts, each in its own section:

- `middle_separator`: A genuine middle-appearance gap at every S block
- `closure`: Charging a partially reused F block to an actual later gap
-/

/-! ## `middle_separator` -/

section

/-!
# A genuine middle-appearance gap at every S block

Nonzero Gaussian overlaps force every active edge to repeat. Coloring edges by
whether their square endpoint first appears in the current block converts a
mixed first/last block into the checked cactus two-color separator. If that
coloring is monochromatic, the trace boundary forces the only possible middle
circle to be the incoming (F) or outgoing (R) boundary.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

def BlockMiddleSquare {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (b : Fin (τ i).squares) : Prop :=
  squareFirst p ⟨i, b⟩ < i ∧ i < squareLast p ⟨i, b⟩

def BlockMiddleCircle {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (e : Fin (τ i).circles) : Prop :=
  circleFirst p ⟨i, e⟩ < i ∧ i < circleLast p ⟨i, e⟩

noncomputable def middleSquares {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Finset (Fin (τ i).squares) :=
  Finset.univ.filter (BlockMiddleSquare p i)

noncomputable def middleCircles {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Finset (Fin (τ i).circles) :=
  Finset.univ.filter (BlockMiddleCircle p i)

theorem two_le_card_of_mem_ne {α : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : 2 ≤ s.card := by
  have hsub : ({a, b} : Finset α) ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact h.symm ▸ ha
    · exact (Finset.mem_singleton.mp h).symm ▸ hb
  simpa [hab] using Finset.card_le_card hsub

theorem circleFirst_le_block {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (e : Fin (τ i).circles) :
    circleFirst p ⟨i, e⟩ ≤ i := firstAppearance_le p.circle Sigma.fst ⟨i, e⟩

theorem block_le_circleLast {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (e : Fin (τ i).circles) :
    i ≤ circleLast p ⟨i, e⟩ := le_lastAppearance p.circle Sigma.fst ⟨i, e⟩

theorem square_first_or_last_of_not_middle {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (b : Fin (τ i).squares)
    (h : ¬BlockMiddleSquare p i b) :
    squareFirst p ⟨i, b⟩ = i ∨ squareLast p ⟨i, b⟩ = i := by
  classical
  by_cases hf : squareFirst p ⟨i, b⟩ = i
  · exact Or.inl hf
  · by_cases hr : squareLast p ⟨i, b⟩ = i
    · exact Or.inr hr
    · exact False.elim (h ⟨lt_of_le_of_ne
        (firstAppearance_le p.square Sigma.fst ⟨i, b⟩) hf,
        lt_of_le_of_ne (le_lastAppearance p.square Sigma.fst ⟨i, b⟩) (Ne.symm hr)⟩)

theorem firstBlock_of_all_squares_first {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ i b e, (τ i).index b e ≤ 2)
    (hnonisolated : ∀ i e, ∃ b, (τ i).index b e ≠ 0)
    (h : overlapMoment d p ≠ 0) (i : Fin k)
    (hf : ∀ b, squareFirst p ⟨i, b⟩ = i)
    (hsmall : (middleCircles p i).card ≤ 1) : FirstBlockStep p i := by
  classical
  have hfuture (e : Fin (τ i).circles) : i < circleLast p ⟨i, e⟩ := by
    obtain ⟨b, hb⟩ := hnonisolated i e
    exact first_square_forces_circle_future d p hindex h i b e
      (Nat.pos_of_ne_zero hb) (hf b)
  refine ⟨hf, ?_⟩
  by_cases hprev : 0 < i.val
  · let j : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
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
    have hleft : BlockMiddleCircle p i (τ i).left := ⟨hmin.trans_lt hji, hfuture _⟩
    intro e he
    by_contra hne
    have heMiddle : BlockMiddleCircle p i e :=
      ⟨lt_of_le_of_ne (circleFirst_le_block p i e) hne, hfuture e⟩
    have htwo := two_le_card_of_mem_ne
      (s := middleCircles p i)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heMiddle⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft⟩) he
    omega
  · intro e _
    apply Fin.ext
    have hmin := circleFirst_le_block p i e
    change (circleFirst p ⟨i, e⟩).val ≤ i.val at hmin
    omega

theorem lastBlock_of_all_squares_last {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ i b e, (τ i).index b e ≤ 2)
    (hnonisolated : ∀ i e, ∃ b, (τ i).index b e ≠ 0)
    (h : overlapMoment d p ≠ 0) (i : Fin k)
    (hr : ∀ b, squareLast p ⟨i, b⟩ = i)
    (hsmall : (middleCircles p i).card ≤ 1) : LastBlockStep p i := by
  classical
  have hpast (e : Fin (τ i).circles) : circleFirst p ⟨i, e⟩ < i := by
    obtain ⟨b, hb⟩ := hnonisolated i e
    exact last_square_forces_circle_past d p hindex h i b e
      (Nat.pos_of_ne_zero hb) (hr b)
  refine ⟨hr, ?_⟩
  by_cases hnext : i.val + 1 < k
  · have hij : i < nextIndex i := by
      change i.val < (i.val + 1) % k
      rw [Nat.mod_eq_of_lt hnext]
      omega
    have heq : circleLast p ⟨i, (τ i).right⟩ =
        circleLast p ⟨nextIndex i, (τ (nextIndex i)).left⟩ :=
      congrArg (lastAppearance p.circle Sigma.fst) (Quotient.sound (p.trace_boundary i))
    have hmax := block_le_circleLast p (nextIndex i) (τ (nextIndex i)).left
    rw [← heq] at hmax
    have hright : BlockMiddleCircle p i (τ i).right := ⟨hpast _, hij.trans_le hmax⟩
    intro e he
    by_contra hne
    have heMiddle : BlockMiddleCircle p i e :=
      ⟨hpast e, lt_of_le_of_ne (block_le_circleLast p i e) (Ne.symm hne)⟩
    have htwo := two_le_card_of_mem_ne
      (s := middleCircles p i)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heMiddle⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hright⟩) he
    omega
  · intro e _
    apply Fin.ext
    have hmax := block_le_circleLast p i e
    change i.val ≤ (circleLast p ⟨i, e⟩).val at hmax
    have hbound := (circleLast p ⟨i, e⟩).isLt
    have hibound := i.isLt
    omega

/-- Every S block in a nonzero encoded-cactus overlap has a weighted middle
separator of size at least two: a middle square costs two and a middle circle
costs one. This is an actual local gap, before any counting of block encodings. -/
theorem encoded_S_step_weighted_middle_separator {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun j => (Cactus.encode (ts j)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hS : MiddleBlockStep p i) :
    2 * (middleSquares p i).card + (middleCircles p i).card ≥ 2 := by
  classical
  have hindex : ∀ j b e, (Cactus.encode (ts j)).toShape.index b e ≤ 2 :=
    fun j => Cactus.encode_index_le_two (ts j)
  have hcircle : ∀ j e, ∃ b, (Cactus.encode (ts j)).toShape.index b e ≠ 0 :=
    fun j => Cactus.encode_circle_not_isolated (ts j)
  by_contra hnot
  have hsmall : (middleCircles p i).card ≤ 1 := by omega
  have hnoSquare (b : Fin (Cactus.encode (ts i)).toShape.squares) :
      ¬BlockMiddleSquare p i b := by
    intro hb
    have hpos : 0 < (middleSquares p i).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    omega
  have hchoice (b : Fin (Cactus.encode (ts i)).toShape.squares) :
      squareFirst p ⟨i, b⟩ = i ∨ squareLast p ⟨i, b⟩ = i :=
    square_first_or_last_of_not_middle p i b (hnoSquare b)
  by_cases hallF : ∀ b, squareFirst p ⟨i, b⟩ = i
  · exact hS.1 (firstBlock_of_all_squares_first d p hindex hcircle h i hallF hsmall)
  · obtain ⟨r, hr⟩ := not_forall.mp hallF
    by_cases hexF : ∃ b, squareFirst p ⟨i, b⟩ = i
    · obtain ⟨f, hf⟩ := hexF
      obtain ⟨ef, hef⟩ := Cactus.encode_square_not_isolated (ts i) f
      obtain ⟨er, her⟩ := Cactus.encode_square_not_isolated (ts i) r
      let color (b : Fin (Cactus.encode (ts i)).toShape.squares)
          (_e : Fin (Cactus.encode (ts i)).toShape.circles) : Bool :=
        decide (squareFirst p ⟨i, b⟩ = i)
      have hcolor : ∃ s b u c,
          0 < (Cactus.encode (ts i)).toShape.index s b ∧
          0 < (Cactus.encode (ts i)).toShape.index u c ∧ color s b ≠ color u c := by
        refine ⟨f, ef, r, er, Nat.pos_of_ne_zero hef, Nat.pos_of_ne_zero her, ?_⟩
        intro heq
        have hiff : (squareFirst p ⟨i, f⟩ = i) ↔ (squareFirst p ⟨i, r⟩ = i) :=
          decide_eq_decide.mp heq
        exact hr (hiff.mp hf)
      have hseparator := CactusSeparatorProof.cactus_two_color_separator (ts i) color hcolor
      have hnoMixedSquare : Finset.univ.filter
          (CactusSeparatorProof.SquareMixed (Cactus.encode (ts i)).toShape color) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro b _
        rintro ⟨e, e', _, _, hne⟩
        exact hne rfl
      have hsub : Finset.univ.filter
          (CactusSeparatorProof.CircleMixed (Cactus.encode (ts i)).toShape color) ⊆
          middleCircles p i := by
        intro e he
        obtain ⟨b, b', hb, hb', hcol⟩ := (Finset.mem_filter.mp he).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hbf : squareFirst p ⟨i, b⟩ = i
        · have hb'f : squareFirst p ⟨i, b'⟩ ≠ i := by
            intro h'
            exact hcol (decide_eq_decide.mpr ⟨fun _ => h', fun _ => hbf⟩)
          have hb'r := (hchoice b').resolve_left hb'f
          exact ⟨last_square_forces_circle_past d p hindex h i b' e hb' hb'r,
            first_square_forces_circle_future d p hindex h i b e hb hbf⟩
        · have hb'f : squareFirst p ⟨i, b'⟩ = i := by
            by_contra h'
            exact hcol (decide_eq_decide.mpr
              ⟨fun hb => False.elim (hbf hb), fun hb' => False.elim (h' hb')⟩)
          have hbr := (hchoice b).resolve_left hbf
          exact ⟨last_square_forces_circle_past d p hindex h i b e hb hbr,
            first_square_forces_circle_future d p hindex h i b' e hb' hb'f⟩
      have hcard := Finset.card_le_card hsub
      rw [hnoMixedSquare] at hseparator
      simp only [Finset.card_empty, mul_zero, zero_add] at hseparator
      omega
    · have hallR : ∀ b, squareLast p ⟨i, b⟩ = i := by
        intro b
        exact (hchoice b).resolve_left (fun hb => hexF ⟨b, hb⟩)
      exact hS.2 (lastBlock_of_all_squares_last d p hindex hcircle h i hallR hsmall)

theorem encoded_nonzero_S_step_weighted_middle_separator {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d m : ℕ)
    (p : TraceOverlapPattern (fun j => (Cactus.encode (ts j)).toShape))
    (h : overlapWeight d m p ≠ 0) (i : Fin k) (hS : MiddleBlockStep p i) :
    2 * (middleSquares p i).card + (middleCircles p i).card ≥ 2 :=
  encoded_S_step_weighted_middle_separator ts d p
    (overlapMoment_ne_zero_of_weight_ne_zero d m p h) i hS

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `closure` -/

section

/-!
# Charging a partially reused F block to an actual later gap

At the first later block using an active coordinate of an F block, either all
of its active coordinates are reused, or a two-color separator gives an actual
weighted middle-appearance gap. One separator class first appeared in the F
block, so it witnesses that coefficient's charge. Containment is deliberately
kept distinct from equality of complete labeled graphs.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- The active coordinate of one block occurs in another block. -/
def CoordinateReusedAt {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (b : Fin (τ i).squares)
    (e : Fin (τ i).circles) (j : Fin k) : Prop :=
  ActiveCoordinateAt p (Quotient.mk p.square ⟨i, b⟩)
    (Quotient.mk p.circle ⟨i, e⟩) j

/-- No active coordinate of the source block is used strictly between the two times. -/
def NoIntermediateReuse {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) : Prop :=
  ∀ t, i < t → t < j → ∀ b e, 0 < (τ i).index b e →
    ¬CoordinateReusedAt p i b e t

/-- A vertex first introduced at the source block is a middle vertex later. -/
def FirstGapWitness {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) : Prop :=
  (∃ b : Fin (τ j).squares, squareFirst p ⟨j, b⟩ = i ∧ BlockMiddleSquare p j b) ∨
  (∃ e : Fin (τ j).circles, circleFirst p ⟨j, e⟩ = i ∧ BlockMiddleCircle p j e)

theorem mixed_decide_red_blue {α : Type*} (w : α → ℕ) (P : α → Prop)
    (h : CactusSeparatorProof.ColorMixed w (fun x => decide (P x))) :
    ∃ r b, 0 < w r ∧ 0 < w b ∧ P r ∧ ¬P b := by
  classical
  obtain ⟨a, b, ha, hb, hne⟩ := h
  by_cases hpa : P a
  · refine ⟨a, b, ha, hb, hpa, ?_⟩
    intro hpb
    exact hne (decide_eq_decide.mpr ⟨fun _ => hpb, fun _ => hpa⟩)
  · have hpb : P b := by
      by_contra hpb
      exact hne (decide_eq_decide.mpr
        ⟨fun hp => False.elim (hpa hp), fun hp => False.elim (hpb hp)⟩)
    exact ⟨b, a, hb, ha, hpb, hpa⟩

/-- A source coordinate absent at the first later reuse must occur strictly afterward. -/
theorem unreused_coordinate_occurs_later {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ t b e, (τ t).index b e ≤ 2) (h : overlapMoment d p ≠ 0)
    (i j : Fin k) (hF : FirstBlockStep p i) (_hij : i < j)
    (hmin : NoIntermediateReuse p i j)
    (b : Fin (τ i).squares) (e : Fin (τ i).circles)
    (he : 0 < (τ i).index b e) (hn : ¬CoordinateReusedAt p i b e j) :
    ∃ t, j < t ∧ CoordinateReusedAt p i b e t := by
  obtain ⟨t, hti, ht⟩ := active_coordinate_repeats d p hindex h i b e he
  obtain ⟨b', e', he', hbs, hcs⟩ := ht
  have hfirst := firstAppearance_le p.square Sigma.fst
    (⟨t, b'⟩ : SquareOccurrence τ)
  have heq : squareFirst p ⟨t, b'⟩ = squareFirst p ⟨i, b⟩ :=
    congrArg (firstAppearance p.square Sigma.fst) hbs
  change squareFirst p ⟨t, b'⟩ ≤ t at hfirst
  rw [heq, hF.1 b] at hfirst
  have hit : i < t := lt_of_le_of_ne hfirst (Ne.symm hti)
  have hreused : CoordinateReusedAt p i b e t := ⟨b', e', he', hbs, hcs⟩
  have hnotlt : ¬t < j := fun htj => hmin t hit htj b e he hreused
  have hne : t ≠ j := by
    intro htj
    subst t
    exact hn hreused
  exact ⟨t, lt_of_le_of_ne (le_of_not_gt hnotlt) (Ne.symm hne), hreused⟩

private theorem mixed_square_transfers {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ t b e, (τ t).index b e ≤ 2) (h : overlapMoment d p ≠ 0)
    (i j : Fin k) (hF : FirstBlockStep p i) (hij : i < j)
    (hmin : NoIntermediateReuse p i j) (b : Fin (τ i).squares)
    (hm : CactusSeparatorProof.SquareMixed (τ i)
      (fun b e => decide (CoordinateReusedAt p i b e j)) b) :
    ∃ b' : Fin (τ j).squares,
      Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩ ∧
      BlockMiddleSquare p j b' := by
  classical
  obtain ⟨r, blue, _, hblue, hr, hn⟩ := mixed_decide_red_blue _ _ hm
  obtain ⟨b', e', _, hbs, _⟩ := hr
  obtain ⟨t, hjt, b'', e'', _, hb'', _⟩ :=
    unreused_coordinate_occurs_later d p hindex h i j hF hij hmin b blue hblue hn
  refine ⟨b', hbs, ?_⟩
  have hfirst : squareFirst p ⟨j, b'⟩ = i := by
    change firstAppearance p.square Sigma.fst (Quotient.mk p.square ⟨j, b'⟩) = i
    rw [hbs]
    exact hF.1 b
  have hlast := le_lastAppearance p.square Sigma.fst
    (⟨t, b''⟩ : SquareOccurrence τ)
  have heq : squareLast p ⟨t, b''⟩ = squareLast p ⟨j, b'⟩ :=
    congrArg (lastAppearance p.square Sigma.fst) (hb''.trans hbs.symm)
  change t ≤ squareLast p ⟨t, b''⟩ at hlast
  rw [heq] at hlast
  exact ⟨by rw [hfirst]; exact hij, hjt.trans_le hlast⟩

private theorem mixed_circle_transfers {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ t b e, (τ t).index b e ≤ 2) (h : overlapMoment d p ≠ 0)
    (i j : Fin k) (hF : FirstBlockStep p i) (hij : i < j)
    (hmin : NoIntermediateReuse p i j) (e : Fin (τ i).circles)
    (hm : CactusSeparatorProof.CircleMixed (τ i)
      (fun b e => decide (CoordinateReusedAt p i b e j)) e) :
    ∃ e' : Fin (τ j).circles,
      Quotient.mk p.circle ⟨j, e'⟩ = Quotient.mk p.circle ⟨i, e⟩ ∧
      BlockMiddleCircle p j e' := by
  classical
  obtain ⟨r, blue, _, hblue, hr, hn⟩ := mixed_decide_red_blue _ _ hm
  obtain ⟨b', e', _, _, hcs⟩ := hr
  obtain ⟨t, hjt, b'', e'', _, _, hc''⟩ :=
    unreused_coordinate_occurs_later d p hindex h i j hF hij hmin blue e hblue hn
  refine ⟨e', hcs, ?_⟩
  have hfirst := circleFirst_le_block p i e
  have hfirst_eq : circleFirst p ⟨i, e⟩ = circleFirst p ⟨j, e'⟩ :=
    congrArg (firstAppearance p.circle Sigma.fst) hcs.symm
  rw [hfirst_eq] at hfirst
  have hlast := block_le_circleLast p t e''
  have heq : circleLast p ⟨t, e''⟩ = circleLast p ⟨j, e'⟩ :=
    congrArg (lastAppearance p.circle Sigma.fst) (hc''.trans hcs.symm)
  rw [heq] at hlast
  exact ⟨hfirst.trans_lt hij, hjt.trans_le hlast⟩

theorem finite_card_le_of_matching {α β Q : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → Q) (g : β → Q)
    (hf : Function.Injective f) (h : ∀ a ∈ s, ∃ b ∈ t, g b = f a) : s.card ≤ t.card := by
  classical
  let F : s → t := fun a => ⟨(h a a.property).choose, (h a a.property).choose_spec.1⟩
  apply Finset.card_le_card_of_injective (f := F)
  intro a b hab
  apply Subtype.ext
  apply hf
  calc
    f a = g (F a) := (h a a.property).choose_spec.2.symm
    _ = g (F b) := congrArg (fun x : t => g x) hab
    _ = f b := (h b b.property).choose_spec.2

/-- A partial first reuse of an F block has a real later gap, with an actual
first-appearance witness from the source block. -/
theorem partial_first_reuse_has_gap {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hF : FirstBlockStep p i)
    (hij : i < j) (hmin : NoIntermediateReuse p i j)
    (hsome : ∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
      CoordinateReusedAt p i b e j)
    (hmiss : ∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
      ¬CoordinateReusedAt p i b e j) :
    2 * (middleSquares p j).card + (middleCircles p j).card ≥ 2 ∧
      FirstGapWitness p i j := by
  classical
  let color (b : Fin (Cactus.encode (ts i)).toShape.squares)
      (e : Fin (Cactus.encode (ts i)).toShape.circles) : Bool :=
    decide (CoordinateReusedAt p i b e j)
  have hindex : ∀ t b e, (Cactus.encode (ts t)).toShape.index b e ≤ 2 :=
    fun t => Cactus.encode_index_le_two (ts t)
  obtain ⟨br, er, hred, hr⟩ := hsome
  obtain ⟨bb, eb, hblue, hb⟩ := hmiss
  have hcolor : ∃ s b u c,
      0 < (Cactus.encode (ts i)).toShape.index s b ∧
      0 < (Cactus.encode (ts i)).toShape.index u c ∧ color s b ≠ color u c := by
    refine ⟨br, er, bb, eb, hred, hblue, ?_⟩
    intro heq
    exact hb ((decide_eq_decide.mp heq).mp hr)
  let S := Finset.univ.filter (CactusSeparatorProof.SquareMixed
    (Cactus.encode (ts i)).toShape color)
  let T := Finset.univ.filter (CactusSeparatorProof.CircleMixed
    (Cactus.encode (ts i)).toShape color)
  have hsep : 2 * S.card + T.card ≥ 2 :=
    CactusSeparatorProof.cactus_two_color_separator (ts i) color hcolor
  have hsq (b) (hb : b ∈ S) := mixed_square_transfers d p hindex h i j hF hij hmin b
    (Finset.mem_filter.mp hb).2
  have hci (e) (he : e ∈ T) := mixed_circle_transfers d p hindex h i j hF hij hmin e
    (Finset.mem_filter.mp he).2
  have hsq_card : S.card ≤ (middleSquares p j).card := by
    apply finite_card_le_of_matching S (middleSquares p j)
      (fun b => Quotient.mk p.square ⟨i, b⟩) (fun b => Quotient.mk p.square ⟨j, b⟩)
    · intro a b hab
      exact p.square_injective i a b (Quotient.exact hab)
    · intro b hb
      obtain ⟨b', heq, hmid⟩ := hsq b hb
      exact ⟨b', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmid⟩, heq⟩
  have hci_card : T.card ≤ (middleCircles p j).card := by
    apply finite_card_le_of_matching T (middleCircles p j)
      (fun e => Quotient.mk p.circle ⟨i, e⟩) (fun e => Quotient.mk p.circle ⟨j, e⟩)
    · intro a b hab
      exact p.circle_injective i a b (Quotient.exact hab)
    · intro e he
      obtain ⟨e', heq, hmid⟩ := hci e he
      exact ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmid⟩, heq⟩
  refine ⟨by omega, ?_⟩
  by_cases hs : S.Nonempty
  · obtain ⟨b, hb⟩ := hs
    obtain ⟨b', heq, hmid⟩ := hsq b hb
    left
    refine ⟨b', ?_, hmid⟩
    change firstAppearance p.square Sigma.fst (Quotient.mk p.square ⟨j, b'⟩) = i
    rw [heq]
    exact hF.1 b
  · have hS : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hs)
    have htwo : 2 ≤ T.card := by omega
    have hex : ∃ e ∈ T, e ≠ (Cactus.encode (ts i)).toShape.left := by
      by_contra hn
      have hsub : T ⊆ {(Cactus.encode (ts i)).toShape.left} := by
        intro e he
        have heq : e = (Cactus.encode (ts i)).toShape.left := by
          by_contra hne
          exact hn ⟨e, he, hne⟩
        simpa only [Finset.mem_singleton] using heq
      have := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at this
      omega
    obtain ⟨e, he, hne⟩ := hex
    obtain ⟨e', heq, hmid⟩ := hci e he
    right
    refine ⟨e', ?_, hmid⟩
    change firstAppearance p.circle Sigma.fst (Quotient.mk p.circle ⟨j, e'⟩) = i
    rw [heq]
    exact hF.2 e hne

/-- Every F block admits a first later active-coordinate reuse. At that block,
either all source coordinates are present or its coefficient has an actual
gap witness there. The first alternative asserts containment, not ideal pairing. -/
theorem first_reuse_containment_or_gap {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hF : FirstBlockStep p i) :
    ∃ j, i < j ∧ NoIntermediateReuse p i j ∧
      ((∀ b e, 0 < (Cactus.encode (ts i)).toShape.index b e →
          CoordinateReusedAt p i b e j) ∨
       (2 * (middleSquares p j).card + (middleCircles p j).card ≥ 2 ∧
          FirstGapWitness p i j)) := by
  classical
  have hsq : 0 < (Cactus.encode (ts i)).toShape.squares := by
    simpa only [FramedShape.toShape_squares, Cactus.encode_squares] using (ts i).cost_pos
  let b : Fin (Cactus.encode (ts i)).toShape.squares := ⟨0, hsq⟩
  obtain ⟨e, he⟩ := Cactus.encode_square_not_isolated (ts i) b
  obtain ⟨t, hti, b', e', hp, hbs, hcs⟩ :=
    active_coordinate_repeats d p (fun t => Cactus.encode_index_le_two (ts t)) h i b e
      (Nat.pos_of_ne_zero he)
  have hfirst := firstAppearance_le p.square Sigma.fst (⟨t, b'⟩ : SquareOccurrence _)
  have heq : squareFirst p ⟨t, b'⟩ = squareFirst p ⟨i, b⟩ :=
    congrArg (firstAppearance p.square Sigma.fst) hbs
  change squareFirst p ⟨t, b'⟩ ≤ t at hfirst
  rw [heq, hF.1 b] at hfirst
  have hit : i < t := lt_of_le_of_ne hfirst (Ne.symm hti)
  let U : Finset (Fin k) := Finset.univ.filter fun j => i < j ∧
    ∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧ CoordinateReusedAt p i b e j
  have hU : U.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit,
    b, e, Nat.pos_of_ne_zero he, b', e', hp, hbs, hcs⟩⟩
  let j := U.min' hU
  have hj := (Finset.mem_filter.mp (Finset.min'_mem U hU)).2
  have hmin : NoIntermediateReuse p i j := by
    intro t hit htj b e hp hreused
    have hmem : t ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit, b, e, hp, hreused⟩
    have hle := Finset.min'_le U t hmem
    exact (not_lt_of_ge hle) htj
  refine ⟨j, hj.1, hmin, ?_⟩
  by_cases hall : ∀ b e, 0 < (Cactus.encode (ts i)).toShape.index b e →
      CoordinateReusedAt p i b e j
  · exact Or.inl hall
  · right
    have hmiss : ∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
        ¬CoordinateReusedAt p i b e j := by
      obtain ⟨b, hb⟩ := not_forall.mp hall
      obtain ⟨e, he⟩ := not_forall.mp hb
      exact ⟨b, e, not_imp.mp he⟩
    exact partial_first_reuse_has_gap ts d p h i j hF hj.1 hmin hj.2 hmiss

/-- Charging to first-appearance witnesses has capacity one per receiving
middle vertex, even when the witness choices are not fixed in advance. -/
theorem firstGapWitness_charge_count {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (j : Fin k) (sources : Finset (Fin k))
    (h : ∀ i ∈ sources, FirstGapWitness p i j) :
    sources.card ≤ (middleSquares p j).card + (middleCircles p j).card := by
  classical
  let S := (middleSquares p j).image (fun b => squareFirst p ⟨j, b⟩)
  let T := (middleCircles p j).image (fun e => circleFirst p ⟨j, e⟩)
  have hsub : sources ⊆ S ∪ T := by
    intro i hi
    rcases h i hi with ⟨b, hfirst, hmiddle⟩ | ⟨e, hfirst, hmiddle⟩
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_image.mpr ⟨b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiddle⟩, hfirst⟩
    · apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr ⟨e,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiddle⟩, hfirst⟩
  calc
    sources.card ≤ (S ∪ T).card := Finset.card_le_card hsub
    _ ≤ S.card + T.card := Finset.card_union_le S T
    _ ≤ (middleSquares p j).card + (middleCircles p j).card :=
      Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le)

/-- All partial first-reuse F coefficients charged to one target have at most
one source for each actual receiving middle vertex. -/
theorem partial_first_reuse_charge_count {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (j : Fin k) :
    (Finset.univ.filter (fun i => FirstBlockStep p i ∧ i < j ∧
      NoIntermediateReuse p i j ∧
      (∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
        CoordinateReusedAt p i b e j) ∧
      (∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
        ¬CoordinateReusedAt p i b e j))).card ≤
      (middleSquares p j).card + (middleCircles p j).card := by
  apply firstGapWitness_charge_count
  intro i hi
  obtain ⟨hF, hij, hmin, hsome, hmiss⟩ := (Finset.mem_filter.mp hi).2
  exact (partial_first_reuse_has_gap ts d p h i j hF hij hmin hsome hmiss).2

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
