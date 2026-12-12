import proof.geometric.word_basic

/-!
# Word

This module collects the following parts, each in its own section:

- `word_order`: Generic geometric word bound: occurrences, classes and the global visit order
- `word_letters`: Generic geometric word bound: letters of a pattern
-/

/-! ## `word_order` -/

section

/-!
# Generic geometric word bound: occurrences, classes and the global visit order

All vertex occurrences of a trace word form one type. An overlap pattern relates two
occurrences when they carry the same label class; occurrences are visited block by block,
in the traversal order of each block. Middle occurrences and the repetition of active edge
classes are expressed on this type.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GeometricWord
open OriginalEstimatesProof

variable {k : ℕ} {τ : Fin k → BipartiteShape}

/-- Vertex occurrences of a word. -/
abbrev Occ (τ : Fin k → BipartiteShape) := Σ i, (τ i).Vertex

/-- Two occurrences carry the same label class of the pattern. -/
def Same (p : TraceOverlapPattern τ) : Occ τ → Occ τ → Prop
  | ⟨i, .inl a⟩, ⟨j, .inl b⟩ => p.square.r ⟨i, a⟩ ⟨j, b⟩
  | ⟨i, .inr a⟩, ⟨j, .inr b⟩ => p.circle.r ⟨i, a⟩ ⟨j, b⟩
  | _, _ => False

theorem same_refl (p : TraceOverlapPattern τ) (x : Occ τ) : Same p x x := by
  rcases x with ⟨i, a | a⟩
  · exact p.square.iseqv.refl _
  · exact p.circle.iseqv.refl _

theorem same_symm (p : TraceOverlapPattern τ) {x y : Occ τ} (h : Same p x y) : Same p y x := by
  rcases x with ⟨i, a | a⟩ <;> rcases y with ⟨j, b | b⟩
  · exact p.square.iseqv.symm h
  · exact False.elim h
  · exact False.elim h
  · exact p.circle.iseqv.symm h

theorem same_trans (p : TraceOverlapPattern τ) {x y z : Occ τ} (h₁ : Same p x y)
    (h₂ : Same p y z) : Same p x z := by
  rcases x with ⟨i, a | a⟩ <;> rcases y with ⟨j, b | b⟩ <;> rcases z with ⟨l, c | c⟩
  · exact p.square.iseqv.trans h₁ h₂
  · exact False.elim h₂
  · exact False.elim h₁
  · exact False.elim h₁
  · exact False.elim h₁
  · exact False.elim h₁
  · exact False.elim h₂
  · exact p.circle.iseqv.trans h₁ h₂

/-- Labelings are injective inside each block. -/
theorem eq_of_same_of_fst_eq (p : TraceOverlapPattern τ) {x y : Occ τ} (h : Same p x y)
    (hb : x.1 = y.1) : x = y := by
  rcases x with ⟨i, a | a⟩ <;> rcases y with ⟨j, b | b⟩
  · change i = j at hb
    subst hb
    have hab : a = b := p.square_injective _ a b h
    subst hab
    rfl
  · exact False.elim h
  · exact False.elim h
  · change i = j at hb
    subst hb
    have hab : a = b := p.circle_injective _ a b h
    subst hab
    rfl

/-- Patterns with the same class relation are equal. -/
theorem pattern_eq_of_same_iff {p p' : TraceOverlapPattern τ}
    (h : ∀ x y : Occ τ, Same p x y ↔ Same p' x y) : p = p' := by
  apply traceOverlapPattern_ext
  · apply Setoid.ext
    rintro ⟨i, a⟩ ⟨j, b⟩
    exact h ⟨i, .inl a⟩ ⟨j, .inl b⟩
  · apply Setoid.ext
    rintro ⟨i, a⟩ ⟨j, b⟩
    exact h ⟨i, .inr a⟩ ⟨j, .inr b⟩

/-! ## The global visit order -/

/-- Position of an occurrence: its block, then its traversal rank. -/
def pos (T : ∀ i, Traversal (τ i)) (x : Occ τ) : ℕ ×ₗ ℕ :=
  toLex (x.1.val, (T x.1).rank x.2)

/-- `x` is visited before `y`. -/
def Before (T : ∀ i, Traversal (τ i)) (x y : Occ τ) : Prop := pos T x < pos T y

theorem pos_injective (T : ∀ i, Traversal (τ i)) : Function.Injective (pos T) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have h' : (i.val, (T i).rank a) = (j.val, (T j).rank b) := toLex_inj.mp h
  have hij : i = j := Fin.ext (congrArg Prod.fst h')
  subst hij
  have hab : a = b := (T _).rank_injective (congrArg Prod.snd h')
  subst hab
  rfl

theorem before_irrefl (T : ∀ i, Traversal (τ i)) (x : Occ τ) : ¬Before T x x :=
  lt_irrefl _

theorem before_trans (T : ∀ i, Traversal (τ i)) {x y z : Occ τ} (h₁ : Before T x y)
    (h₂ : Before T y z) : Before T x z :=
  lt_trans h₁ h₂

theorem before_trichotomy (T : ∀ i, Traversal (τ i)) (x y : Occ τ) :
    Before T x y ∨ x = y ∨ Before T y x := by
  rcases lt_trichotomy (pos T x) (pos T y) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (pos_injective T h))
  · exact Or.inr (Or.inr h)

theorem before_wf (T : ∀ i, Traversal (τ i)) : WellFounded (Before T) := by
  exact InvImage.wf (pos T) wellFounded_lt

theorem before_of_fst_lt (T : ∀ i, Traversal (τ i)) {x y : Occ τ} (h : x.1 < y.1) :
    Before T x y := by
  show toLex (x.1.val, (T x.1).rank x.2) < toLex (y.1.val, (T y.1).rank y.2)
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Fin.lt_def.mp h))

theorem fst_le_of_before (T : ∀ i, Traversal (τ i)) {x y : Occ τ} (h : Before T x y) :
    x.1 ≤ y.1 := by
  have h' : toLex (x.1.val, (T x.1).rank x.2) < toLex (y.1.val, (T y.1).rank y.2) := h
  rcases Prod.Lex.toLex_lt_toLex.mp h' with h1 | ⟨h1, _⟩
  · exact Fin.le_iff_val_le_val.mpr (le_of_lt h1)
  · exact le_of_eq (Fin.ext h1)

/-- Inside one block, the visit order is the traversal rank. -/
theorem before_iff_rank_lt (T : ∀ i, Traversal (τ i)) (i : Fin k) (a b : (τ i).Vertex) :
    Before T ⟨i, a⟩ ⟨i, b⟩ ↔ (T i).rank a < (T i).rank b := by
  show toLex (i.val, (T i).rank a) < toLex (i.val, (T i).rank b) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact absurd h (lt_irrefl _)
    · exact h
  · intro h
    exact Or.inr ⟨rfl, h⟩

/-- The occurrence of the traversal parent, in the same block. -/
def parentOcc (T : ∀ i, Traversal (τ i)) (x : Occ τ) : Occ τ := ⟨x.1, (T x.1).parent x.2⟩

/-- Occurrences that are not roots of the traversal of their block. -/
def NonRoot (T : ∀ i, Traversal (τ i)) (x : Occ τ) : Prop := x.2 ∉ (T x.1).roots

theorem before_parentOcc (T : ∀ i, Traversal (τ i)) {x : Occ τ} (hx : NonRoot T x) :
    Before T (parentOcc T x) x := by
  rcases x with ⟨i, a⟩
  exact (before_iff_rank_lt T i ((T i).parent a) a).mpr ((T i).parent_lt a hx)

/-- The total number of roots of the traversals of a word. -/
def rootCount (T : ∀ i, Traversal (τ i)) : ℕ := ∑ i, (T i).roots.card

/-- Root occurrences number at most `rootCount`. -/
theorem card_le_rootCount (T : ∀ i, Traversal (τ i)) (s : Finset (Occ τ))
    (hs : ∀ x ∈ s, ¬NonRoot T x) : s.card ≤ rootCount T := by
  calc s.card ≤ (Finset.univ.sigma (fun i => (T i).roots)).card := by
        apply Finset.card_le_card
        rintro ⟨i, v⟩ hx
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, not_not.mp (hs _ hx)⟩
    _ = rootCount T := Finset.card_sigma _ _

theorem rootCount_le_card (T : ∀ i, Traversal (τ i)) : rootCount T ≤ Fintype.card (Occ τ) := by
  calc rootCount T = (Finset.univ.sigma (fun i => (T i).roots)).card :=
        (Finset.card_sigma _ _).symm
    _ ≤ Fintype.card (Occ τ) := Finset.card_le_univ _

theorem card_occ (τ : Fin k → BipartiteShape) :
    Fintype.card (Occ τ) = ∑ i, ((τ i).squares + (τ i).circles) := by
  simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]

/-! ## Middle occurrences and repeated edge classes -/

/-- The class of `x` occurs both in an earlier and in a later block. -/
def IsMiddle (p : TraceOverlapPattern τ) (x : Occ τ) : Prop :=
  (∃ y, Same p y x ∧ y.1 < x.1) ∧ ∃ z, Same p z x ∧ x.1 < z.1

/-- The number of middle occurrences. -/
noncomputable def midCount (p : TraceOverlapPattern τ) : ℕ :=
  (Finset.univ.filter (IsMiddle p)).card

/-- An element whose class also occurs in an earlier and in a later block is a middle
appearance of its class. -/
private theorem middleAppearance_of_lt_of_lt {ι : Type*} [Fintype ι] (r : Setoid ι)
    (block : ι → Fin k) {a y z : ι} (hy : r.r y a) (hz : r.r z a) (hya : block y < block a)
    (haz : block a < block z) : MiddleAppearance r block (Quotient.mk r a) (block a) := by
  have h1 := firstAppearance_le r block y
  have h2 := le_lastAppearance r block z
  rw [Quotient.sound hy] at h1
  rw [Quotient.sound hz] at h2
  exact ⟨lt_of_le_of_lt h1 hya, lt_of_lt_of_le haz h2⟩

theorem midCount_le_weightedMiddleTotal (p : TraceOverlapPattern τ) :
    midCount p ≤ weightedMiddleTotal p := by
  have hsub : Finset.univ.filter (IsMiddle p) ⊆
      Finset.univ.sigma (fun i => (middleSquares p i).disjSum (middleCircles p i)) := by
    rintro ⟨i, v⟩ hv
    obtain ⟨⟨⟨j, y⟩, hy, hj⟩, ⟨⟨l, z⟩, hz, hl⟩⟩ := (Finset.mem_filter.mp hv).2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
    -- the earlier and the later occurrence of the class are of the same kind as `v`
    rcases v with b | e <;> rcases y with y | y <;> rcases z with z | z
    all_goals first | exact (hy : False).elim | exact (hz : False).elim | skip
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        middleAppearance_of_lt_of_lt p.square Sigma.fst (a := ⟨i, b⟩) hy hz hj hl⟩)
    · exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        middleAppearance_of_lt_of_lt p.circle Sigma.fst (a := ⟨i, e⟩) hy hz hj hl⟩)
  have hcard : (Finset.univ.sigma
      (fun i => (middleSquares p i).disjSum (middleCircles p i))).card =
      ∑ i, ((middleSquares p i).card + (middleCircles p i).card) := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.card_disjSum _ _
  calc midCount p
      ≤ (Finset.univ.sigma
          (fun i => (middleSquares p i).disjSum (middleCircles p i))).card :=
        Finset.card_le_card hsub
    _ = ∑ i, ((middleSquares p i).card + (middleCircles p i).card) := hcard
    _ ≤ ∑ i, (2 * (middleSquares p i).card + (middleCircles p i).card) :=
        Finset.sum_le_sum (fun i _ => by omega)
    _ = weightedMiddleTotal p := rfl

/-- Every active edge class occurs in at least two blocks. -/
def EdgeRepeats (p : TraceOverlapPattern τ) : Prop :=
  ∀ (i : Fin k) (a b : (τ i).Vertex), (τ i).Adjacent a b →
    ∃ j, j ≠ i ∧ ∃ a' b' : (τ j).Vertex, (τ j).Adjacent a' b' ∧
      Same p ⟨j, a'⟩ ⟨i, a⟩ ∧ Same p ⟨j, b'⟩ ⟨i, b⟩

/-- Nonzero Gaussian overlap moments repeat every active edge class. -/
theorem edgeRepeats_of_overlapMoment_ne_zero (d : ℕ) (p : TraceOverlapPattern τ)
    (h : overlapMoment d p ≠ 0) : EdgeRepeats p := by
  intro i a b hab
  cases a with
  | inl s =>
    cases b with
    | inl _ => exact (hab : False).elim
    | inr c =>
      have hne : (τ i).index s c ≠ 0 := hab
      obtain ⟨j, hji, s', c', hpos', hs, hc⟩ :=
        active_coordinate_repeats_any d p h i s c (Nat.pos_of_ne_zero hne)
      have hadj : (τ j).Adjacent (Sum.inl s') (Sum.inr c') := Nat.ne_of_gt hpos'
      have hss : Same p ⟨j, Sum.inl s'⟩ ⟨i, Sum.inl s⟩ := Quotient.exact hs
      have hcc : Same p ⟨j, Sum.inr c'⟩ ⟨i, Sum.inr c⟩ := Quotient.exact hc
      exact ⟨j, hji, Sum.inl s', Sum.inr c', hadj, hss, hcc⟩
  | inr c =>
    cases b with
    | inr _ => exact (hab : False).elim
    | inl s =>
      have hne : (τ i).index s c ≠ 0 := hab
      obtain ⟨j, hji, s', c', hpos', hs, hc⟩ :=
        active_coordinate_repeats_any d p h i s c (Nat.pos_of_ne_zero hne)
      have hadj : (τ j).Adjacent (Sum.inr c') (Sum.inl s') := Nat.ne_of_gt hpos'
      have hss : Same p ⟨j, Sum.inl s'⟩ ⟨i, Sum.inl s⟩ := Quotient.exact hs
      have hcc : Same p ⟨j, Sum.inr c'⟩ ⟨i, Sum.inr c⟩ := Quotient.exact hc
      exact ⟨j, hji, Sum.inr c', Sum.inl s', hadj, hcc, hss⟩

/-- The non-middle occurrences of a class lie in its first or its last block, one per block,
so there are at most two of them. -/
private theorem card_filter_same_not_isMiddle_le_two (p : TraceOverlapPattern τ) (x : Occ τ) :
    (Finset.univ.filter (fun y => Same p y x ∧ ¬IsMiddle p y)).card ≤ 2 := by
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin k),
      B = Finset.univ.filter (fun j => ∃ y : Occ τ, Same p y x ∧ y.1 = j) := ⟨_, rfl⟩
  have hmemB : ∀ j, j ∈ B ↔ ∃ y : Occ τ, Same p y x ∧ y.1 = j := by
    intro j
    rw [hB, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hBne : B.Nonempty := ⟨x.1, (hmemB _).mpr ⟨x, same_refl p x, rfl⟩⟩
  have hmaps : Set.MapsTo (Sigma.fst : Occ τ → Fin k)
      ↑(Finset.univ.filter (fun y => Same p y x ∧ ¬IsMiddle p y))
      ↑({B.min' hBne, B.max' hBne} : Finset (Fin k)) := by
    intro y hy
    obtain ⟨hyx, hnm⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hyB : y.1 ∈ B := (hmemB _).mpr ⟨y, hyx, rfl⟩
    apply Finset.mem_coe.mpr
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hne
    obtain ⟨hne1, hne2⟩ := not_or.mp hne
    obtain ⟨y₁, hy₁, hy₁e⟩ := (hmemB _).mp (B.min'_mem hBne)
    obtain ⟨y₂, hy₂, hy₂e⟩ := (hmemB _).mp (B.max'_mem hBne)
    apply hnm
    refine ⟨⟨y₁, same_trans p hy₁ (same_symm p hyx), ?_⟩,
      ⟨y₂, same_trans p hy₂ (same_symm p hyx), ?_⟩⟩
    · exact lt_of_eq_of_lt hy₁e (lt_of_le_of_ne (B.min'_le _ hyB) (Ne.symm hne1))
    · exact lt_of_lt_of_eq (lt_of_le_of_ne (B.le_max' _ hyB) hne2) hy₂e.symm
  have hinj : Set.InjOn (Sigma.fst : Occ τ → Fin k)
      ↑(Finset.univ.filter (fun y => Same p y x ∧ ¬IsMiddle p y)) := by
    intro y hy z hz hyz
    have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.1
    have hz' := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2.1
    exact eq_of_same_of_fst_eq p (same_trans p hy' (same_symm p hz')) hyz
  exact (Finset.card_le_card_of_injOn (Sigma.fst : Occ τ → Fin k) hmaps hinj).trans
    Finset.card_le_two

/-- A class without middle occurrences has at most two occurrences. -/
theorem card_class_le_two_of_not_middle (p : TraceOverlapPattern τ) (x : Occ τ)
    (h : ∀ y, Same p y x → ¬IsMiddle p y) :
    (Finset.univ.filter (fun y => Same p y x)).card ≤ 2 := by
  have hsub : Finset.univ.filter (fun y => Same p y x) ⊆
      Finset.univ.filter (fun y => Same p y x ∧ ¬IsMiddle p y) := by
    intro y hy
    have hyx : Same p y x := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx, h y hyx⟩
  exact (Finset.card_le_card hsub).trans (card_filter_same_not_isMiddle_le_two p x)

/-- A class with a middle occurrence has at most three times as many occurrences as middle
occurrences. -/
theorem card_class_le_three_mul_middle (p : TraceOverlapPattern τ) (x : Occ τ)
    (h : ∃ y, Same p y x ∧ IsMiddle p y) :
    (Finset.univ.filter (fun y => Same p y x)).card ≤
      3 * (Finset.univ.filter (fun y => Same p y x ∧ IsMiddle p y)).card := by
  have hsub : Finset.univ.filter (fun y => Same p y x) ⊆
      Finset.univ.filter (fun y => Same p y x ∧ IsMiddle p y) ∪
        Finset.univ.filter (fun y => Same p y x ∧ ¬IsMiddle p y) := by
    intro y hy
    have hyx : Same p y x := (Finset.mem_filter.mp hy).2
    by_cases hm : IsMiddle p y
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx, hm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx, hm⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := card_filter_same_not_isMiddle_le_two p x
  have h1 : 0 < (Finset.univ.filter (fun y => Same p y x ∧ IsMiddle p y)).card := by
    obtain ⟨y, hy⟩ := h
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  omega

/-- Occurrences of classes with a middle occurrence number at most three times the middle
occurrences. -/
theorem card_big_occurrences_le (p : TraceOverlapPattern τ) :
    (Finset.univ.filter (fun x : Occ τ => ∃ y, Same p y x ∧ IsMiddle p y)).card ≤
      3 * midCount p := by
  set Big := Finset.univ.filter (fun x : Occ τ => ∃ y, Same p y x ∧ IsMiddle p y)
  set Mid := Finset.univ.filter (IsMiddle p)
  have hmid : midCount p = Mid.card := rfl
  rw [hmid]
  set cls : Occ τ → Finset (Occ τ) := fun x => Finset.univ.filter (fun y => Same p y x)
  set t := Big.image cls
  have hBigSum : Big.card = ∑ C ∈ t, (Big.filter (fun a => cls a = C)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem cls (Finset.mem_coe.mp hx))
  have hMidSum : Mid.card = ∑ C ∈ t, (Mid.filter (fun a => cls a = C)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    have hxm : IsMiddle p x := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hxB : x ∈ Big := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, same_refl p x, hxm⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem cls hxB)
  have hterm : ∀ C ∈ t, (Big.filter (fun a => cls a = C)).card ≤
      3 * (Mid.filter (fun a => cls a = C)).card := by
    intro C hC
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hC
    have hx₀' : ∃ y, Same p y x₀ ∧ IsMiddle p y := (Finset.mem_filter.mp hx₀).2
    have h1 : Big.filter (fun a => cls a = cls x₀) ⊆
        Finset.univ.filter (fun y => Same p y x₀) := by
      intro y hy
      have hcy : cls y = cls x₀ := (Finset.mem_filter.mp hy).2
      have hyy : y ∈ cls y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, same_refl p y⟩
      rw [hcy] at hyy
      exact hyy
    have h2 : Finset.univ.filter (fun y => Same p y x₀ ∧ IsMiddle p y) ⊆
        Mid.filter (fun a => cls a = cls x₀) := by
      intro y hy
      obtain ⟨hyx, hym⟩ := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hym⟩, ?_⟩
      show Finset.univ.filter (fun w => Same p w y) = Finset.univ.filter (fun w => Same p w x₀)
      apply Finset.filter_congr
      intro w _
      exact ⟨fun hw => same_trans p hw hyx, fun hw => same_trans p hw (same_symm p hyx)⟩
    calc (Big.filter (fun a => cls a = cls x₀)).card
        ≤ (Finset.univ.filter (fun y => Same p y x₀)).card := Finset.card_le_card h1
      _ ≤ 3 * (Finset.univ.filter (fun y => Same p y x₀ ∧ IsMiddle p y)).card :=
          card_class_le_three_mul_middle p x₀ hx₀'
      _ ≤ 3 * (Mid.filter (fun a => cls a = cls x₀)).card :=
          Nat.mul_le_mul_left 3 (Finset.card_le_card h2)
  calc Big.card = ∑ C ∈ t, (Big.filter (fun a => cls a = C)).card := hBigSum
    _ ≤ ∑ C ∈ t, 3 * (Mid.filter (fun a => cls a = C)).card := Finset.sum_le_sum hterm
    _ = 3 * Mid.card := by rw [hMidSum, Finset.mul_sum]

end EllipsoidFitting.Graph.GeometricWord

end

/-! ## `word_letters` -/

section

/-!
# Generic geometric word bound: letters of a pattern

Each occurrence gets a letter: `new` (first occurrence of its class), `edgeSmall` or `edgeBig`
(the edge class from its parent occurred in an earlier block; the parent class has no middle
occurrence, resp. has one), or `skip` (old, through an unseen edge class, or an old root). For a
pattern with repeated edge classes, skips at non-roots are middle occurrences, and outside the
roots, the middle occurrences, their children and the `edgeBig` steps, every letter is forced by
the letter of the parent. So, for active degrees `≤ Δ`, the letters of such a pattern are
determined by `(4Δ+1)·midCount + rootCount` entries.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GeometricWord
open OriginalEstimatesProof

/-- The step type of an occurrence. -/
inductive Letter
  | new
  | edgeSmall
  | edgeBig
  | skip
  deriving DecidableEq

instance : Fintype Letter :=
  ⟨{.new, .edgeSmall, .edgeBig, .skip}, by intro x; cases x <;> simp⟩

theorem card_letter : Fintype.card Letter = 4 := rfl

/-- A letter other than `new` and `skip` is an edge step. -/
theorem Letter.eq_edgeSmall_or_eq_edgeBig {l : Letter} (hn : l ≠ .new) (hs : l ≠ .skip) :
    l = .edgeSmall ∨ l = .edgeBig := by
  cases l <;> simp_all

variable {k : ℕ} {τ : Fin k → BipartiteShape}

/-- `x` has an earlier occurrence of its class. -/
def Old (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i)) (x : Occ τ) : Prop :=
  ∃ y, Before T y x ∧ Same p y x

/-- The edge class from the parent of `x` to `x` occurs in an earlier block. -/
def EdgeSeen (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i)) (x : Occ τ) : Prop :=
  ∃ j : Fin k, j < x.1 ∧ ∃ a b : (τ j).Vertex, (τ j).Adjacent a b ∧
    Same p ⟨j, a⟩ (parentOcc T x) ∧ Same p ⟨j, b⟩ x

/-- The class of `x` has a middle occurrence. -/
def Big (p : TraceOverlapPattern τ) (x : Occ τ) : Prop := ∃ y, Same p y x ∧ IsMiddle p y

/-- The letter of an occurrence `x`: `new` if its class has no earlier occurrence; for an old `x`,
`skip` at a root or when the edge class from the parent did not occur in an earlier block, and
otherwise `edgeBig` or `edgeSmall` as the class of the parent has a middle occurrence or not. -/
noncomputable def letter (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i))
    (x : Occ τ) : Letter :=
  if ¬Old p T x then .new
  else if ¬NonRoot T x then .skip
  else if EdgeSeen p T x then (if Big p (parentOcc T x) then .edgeBig else .edgeSmall)
  else .skip

theorem letter_eq_new_iff (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i))
    {x : Occ τ} : letter p T x = .new ↔ ¬Old p T x := by
  unfold letter
  split_ifs <;> simp_all

/-- The skips are the old roots and the old occurrences through an edge class not seen earlier. -/
private theorem letter_eq_skip_iff (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i))
    {x : Occ τ} : letter p T x = .skip ↔ Old p T x ∧ (NonRoot T x → ¬EdgeSeen p T x) := by
  unfold letter
  split_ifs <;> simp_all

theorem edgeSeen_of_letter (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i))
    {x : Occ τ} (h : letter p T x = .edgeSmall ∨ letter p T x = .edgeBig) :
    NonRoot T x ∧ Old p T x ∧ EdgeSeen p T x := by
  unfold letter at h
  split_ifs at h <;> simp_all

/-- At an edge step, the letter is `edgeBig` exactly when the class of the parent has a middle
occurrence. -/
theorem letter_eq_edgeBig_iff {p : TraceOverlapPattern τ} {T : ∀ i, Traversal (τ i)}
    {x : Occ τ} (h : letter p T x = .edgeSmall ∨ letter p T x = .edgeBig) :
    letter p T x = .edgeBig ↔ Big p (parentOcc T x) := by
  obtain ⟨h1, h2, h3⟩ := edgeSeen_of_letter p T h
  rw [letter, ite_eq_right (not_not.mpr h2), ite_eq_right (not_not.mpr h1), ite_eq_left h3]
  by_cases hb : Big p (parentOcc T x) <;> simp [hb]

/-- An edge class seen earlier forces an old parent. -/
theorem old_parent_of_edgeSeen (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i))
    {x : Occ τ} (h : EdgeSeen p T x) : Old p T (parentOcc T x) := by
  obtain ⟨j, hj, a, b, -, ha, -⟩ := h
  exact ⟨⟨j, a⟩, before_of_fst_lt T hj, ha⟩

/-- An old occurrence has an occurrence of its class in an earlier block. -/
private theorem exists_same_fst_lt_of_old (p : TraceOverlapPattern τ)
    (T : ∀ i, Traversal (τ i)) {x : Occ τ} (h : Old p T x) : ∃ y, Same p y x ∧ y.1 < x.1 := by
  obtain ⟨y, hb, hs⟩ := h
  refine ⟨y, hs, lt_of_le_of_ne (fst_le_of_before T hb) ?_⟩
  intro heq
  have hyx : y = x := eq_of_same_of_fst_eq p hs heq
  subst hyx
  exact before_irrefl T _ hb

/-- In a pattern with repeated edge classes, skips at non-roots are middle occurrences. -/
theorem isMiddle_of_skip {p : TraceOverlapPattern τ} (hp : EdgeRepeats p)
    (T : ∀ i, Traversal (τ i)) {x : Occ τ} (hx : NonRoot T x) (h : letter p T x = .skip) :
    IsMiddle p x := by
  obtain ⟨ho, he⟩ := (letter_eq_skip_iff p T).mp h
  refine ⟨exists_same_fst_lt_of_old p T ho, ?_⟩
  obtain ⟨j, hj, a', b', hab, ha, hb⟩ := hp x.1 _ _ ((T x.1).parent_adj x.2 hx)
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact (he hx ⟨j, hlt, a', b', hab, ha, hb⟩).elim
  · exact ⟨⟨j, b'⟩, hb, hgt⟩

/-- In a pattern with repeated edge classes, a new occurrence below an old parent makes the parent
a middle occurrence. -/
theorem isMiddle_parent_of_new {p : TraceOverlapPattern τ} (hp : EdgeRepeats p)
    (T : ∀ i, Traversal (τ i)) {x : Occ τ} (hx : NonRoot T x) (hnew : ¬Old p T x)
    (hu : Old p T (parentOcc T x)) : IsMiddle p (parentOcc T x) := by
  refine ⟨exists_same_fst_lt_of_old p T hu, ?_⟩
  obtain ⟨j, hj, a', b', -, ha, hb⟩ := hp x.1 _ _ ((T x.1).parent_adj x.2 hx)
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact (hnew ⟨⟨j, b'⟩, before_of_fst_lt T hlt, hb⟩).elim
  · exact ⟨⟨j, a'⟩, ha, hgt⟩

/-- The occurrences whose letters must be recorded: roots, middle occurrences, their children
and the `edgeBig` steps. -/
noncomputable def typeSet (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i)) :
    Finset (Occ τ) :=
  Finset.univ.filter (fun x => ¬NonRoot T x ∨
    (IsMiddle p x ∨ IsMiddle p (parentOcc T x) ∨ letter p T x = .edgeBig))

/-- The recorded letters. -/
noncomputable def letterType (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i)) :
    Occ τ → Option Letter :=
  fun x => if x ∈ typeSet p T then some (letter p T x) else none

/-- In a pattern with repeated edge classes, outside the recorded set the letter is forced by the
parent: `edgeSmall` below an old parent and `new` otherwise. -/
theorem letter_of_not_mem_typeSet {p : TraceOverlapPattern τ} (hp : EdgeRepeats p)
    (T : ∀ i, Traversal (τ i)) {x : Occ τ} (hx : NonRoot T x) (hZ : x ∉ typeSet p T) :
    letter p T x = if Old p T (parentOcc T x) then .edgeSmall else .new := by
  have hm : ¬IsMiddle p x := fun h =>
    hZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl h)⟩)
  have hmp : ¬IsMiddle p (parentOcc T x) := fun h =>
    hZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl h))⟩)
  have hbig : letter p T x ≠ .edgeBig := fun h =>
    hZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr h))⟩)
  have hs : letter p T x ≠ .skip := fun h => hm (isMiddle_of_skip hp T hx h)
  by_cases hu : Old p T (parentOcc T x)
  · rw [ite_eq_left hu]
    have ho : Old p T x := by
      by_contra hn
      exact hmp (isMiddle_parent_of_new hp T hx hn hu)
    exact (Letter.eq_edgeSmall_or_eq_edgeBig (fun h => (letter_eq_new_iff p T).mp h ho)
      hs).resolve_right hbig
  · rw [ite_eq_right hu]
    by_cases ho : Old p T x
    · have he : ¬EdgeSeen p T x := fun h => hu (old_parent_of_edgeSeen p T h)
      exact absurd ((letter_eq_skip_iff p T).mpr ⟨ho, fun _ => he⟩) hs
    · exact (letter_eq_new_iff p T).mpr ho

/-- For patterns with repeated edge classes, the recorded letters determine all letters. -/
theorem letter_eq_of_letterType_eq {p p' : TraceOverlapPattern τ} (hp : EdgeRepeats p)
    (hp' : EdgeRepeats p') (T : ∀ i, Traversal (τ i))
    (h : letterType p T = letterType p' T) : letter p T = letter p' T := by
  funext x
  refine (before_wf T).induction (C := fun x => letter p T x = letter p' T x) x ?_
  intro x ih
  show letter p T x = letter p' T x
  have hx' := congrFun h x
  by_cases hZ : x ∈ typeSet p T
  · have h1 : letterType p T x = some (letter p T x) := by
      simp [letterType, hZ]
    by_cases hZ' : x ∈ typeSet p' T
    · have h2 : letterType p' T x = some (letter p' T x) := by
        simp [letterType, hZ']
      rw [h1, h2] at hx'
      exact Option.some.inj hx'
    · have h2 : letterType p' T x = none := by
        simp [letterType, hZ']
      rw [h1, h2] at hx'
      exact absurd hx' (Option.some_ne_none _)
  · have h1 : letterType p T x = none := by
      simp [letterType, hZ]
    have hZ' : x ∉ typeSet p' T := by
      intro hZ'
      have h2 : letterType p' T x = some (letter p' T x) := by
        simp [letterType, hZ']
      rw [h1, h2] at hx'
      exact absurd hx'.symm (Option.some_ne_none _)
    have hx : NonRoot T x := by
      by_contra hr
      exact hZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hr⟩)
    have hOld : Old p T (parentOcc T x) ↔ Old p' T (parentOcc T x) := by
      have e : letter p T (parentOcc T x) = letter p' T (parentOcc T x) :=
        ih (parentOcc T x) (before_parentOcc T hx)
      have e1 := letter_eq_new_iff p T (x := parentOcc T x)
      have e2 := letter_eq_new_iff p' T (x := parentOcc T x)
      rw [e] at e1
      exact not_iff_not.mp (e1.symm.trans e2)
    rw [letter_of_not_mem_typeSet hp T hx hZ, letter_of_not_mem_typeSet hp' T hx hZ']
    by_cases hO : Old p T (parentOcc T x)
    · rw [ite_eq_left hO, ite_eq_left (hOld.mp hO)]
    · rw [ite_eq_right hO, ite_eq_right (fun h' => hO (hOld.mpr h'))]

/-- Occurrences whose parents lie in `U` number at most `Δ·#U`. -/
theorem card_le_mul_card_of_parentOcc_mem (T : ∀ i, Traversal (τ i)) {Δ : ℕ}
    (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) (U V : Finset (Occ τ))
    (hV : ∀ x ∈ V, NonRoot T x ∧ parentOcc T x ∈ U) : V.card ≤ Δ * U.card := by
  refine Finset.card_le_mul_card_image_of_maps_to (f := parentOcc T)
    (fun x hx => (hV x hx).2) Δ ?_
  rintro ⟨i, v⟩ -
  refine le_trans (Finset.card_le_card (t := (Finset.univ.filter
    (fun w => w ∉ (T i).roots ∧ (T i).parent w = v)).map (Function.Embedding.sigmaMk i)) ?_) ?_
  · rintro ⟨j, w⟩ hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxV, hpar⟩ := hx
    have hw : w ∉ (T j).roots := (hV _ hxV).1
    simp only [parentOcc, Sigma.mk.injEq] at hpar
    obtain ⟨rfl, hpar⟩ := hpar
    rw [Finset.mem_map]
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, eq_of_heq hpar⟩, rfl⟩
  · rw [Finset.card_map]
    calc (Finset.univ.filter (fun w => w ∉ (T i).roots ∧ (T i).parent w = v)).card
        = (T i).childCount v := rfl
      _ ≤ (T i).laterDegree v := (T i).childCount_le_laterDegree v
      _ ≤ activeDegree (τ i) v := (T i).laterDegree_le_activeDegree v
      _ ≤ Δ := hdeg i v

/-- At most `(4Δ+1)·midCount + rootCount` letters are recorded. -/
theorem card_typeSet_le (p : TraceOverlapPattern τ)
    (T : ∀ i, Traversal (τ i)) {Δ : ℕ} (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) :
    (typeSet p T).card ≤ (4 * Δ + 1) * midCount p + rootCount T := by
  have hbig : ∀ x, letter p T x = .edgeBig → Big p (parentOcc T x) := fun x hx =>
    (letter_eq_edgeBig_iff (Or.inr hx)).mp hx
  obtain ⟨A, hAdef, hA⟩ : ∃ A : Finset (Occ τ), (∀ x, x ∈ A ↔ IsMiddle p x) ∧
      A.card = midCount p := ⟨Finset.univ.filter (IsMiddle p), fun x => by simp, rfl⟩
  obtain ⟨D, hDdef, hD⟩ : ∃ D : Finset (Occ τ), (∀ x, x ∈ D ↔ Big p x) ∧
      D.card ≤ 3 * midCount p := ⟨_, fun x => by simp [Big], card_big_occurrences_le p⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Finset (Occ τ), ∀ x, x ∈ B ↔ NonRoot T x ∧ parentOcc T x ∈ A :=
    ⟨Finset.univ.filter (fun x => NonRoot T x ∧ parentOcc T x ∈ A), fun x => by simp⟩
  obtain ⟨C, hCdef⟩ : ∃ C : Finset (Occ τ), ∀ x, x ∈ C ↔ NonRoot T x ∧ parentOcc T x ∈ D :=
    ⟨Finset.univ.filter (fun x => NonRoot T x ∧ parentOcc T x ∈ D), fun x => by simp⟩
  obtain ⟨R, hRdef⟩ : ∃ R : Finset (Occ τ), ∀ x, x ∈ R ↔ ¬NonRoot T x :=
    ⟨Finset.univ.filter (fun x => ¬NonRoot T x), fun x => by simp⟩
  have hR : R.card ≤ rootCount T := card_le_rootCount T R (fun x hx => (hRdef x).mp hx)
  have hB : B.card ≤ Δ * A.card :=
    card_le_mul_card_of_parentOcc_mem T hdeg A B (fun x hx => (hBdef x).mp hx)
  have hC : C.card ≤ Δ * D.card :=
    card_le_mul_card_of_parentOcc_mem T hdeg D C (fun x hx => (hCdef x).mp hx)
  have hsub : typeSet p T ⊆ A ∪ B ∪ C ∪ R := by
    intro x hx
    rw [typeSet, Finset.mem_filter] at hx
    obtain ⟨-, hx⟩ := hx
    by_cases hnr : NonRoot T x
    · rcases hx with hx | hx | hx | hx
      · exact absurd hnr hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ ((hAdef x).mpr hx)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          ((hBdef x).mpr ⟨hnr, (hAdef _).mpr hx⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((hCdef x).mpr ⟨hnr, (hDdef _).mpr (hbig x hx)⟩))
    · exact Finset.mem_union_right _ ((hRdef x).mpr hnr)
  have h1 : (typeSet p T).card ≤ A.card + B.card + C.card + R.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have h2 : Δ * D.card ≤ Δ * (3 * midCount p) := Nat.mul_le_mul_left Δ hD
  rw [hA] at h1 hB
  calc (typeSet p T).card ≤ midCount p + Δ * midCount p + Δ * (3 * midCount p) + rootCount T := by
        omega
    _ = (4 * Δ + 1) * midCount p + rootCount T := by ring

/-- Functions with supports of size at most `z` number at most `(#α·#β + 1)^z`. -/
private theorem card_le_pow_of_card_support_le {α β : Type*} [Fintype α] [Fintype β] (z : ℕ)
    (W : Finset (α → Option β))
    (hW : ∀ t ∈ W, ∃ s : Finset α, s.card ≤ z ∧ ∀ x, t x ≠ none → x ∈ s) :
    W.card ≤ (Fintype.card α * Fintype.card β + 1) ^ z := by
  classical
  choose! s hs hts using hW
  obtain ⟨f, hf⟩ : ∃ f : (α → Option β) → Fin z → Option (α × β), ∀ t j,
      f t j = ((s t).toList[j.val]?).bind (fun x => (t x).map (fun l => (x, l))) :=
    ⟨fun t j => ((s t).toList[j.val]?).bind (fun x => (t x).map (fun l => (x, l))),
      fun _ _ => rfl⟩
  have key : ∀ t ∈ W, ∀ x l, t x = some l → ∃ j, f t j = some (x, l) := by
    intro t ht x l hxl
    have hmem : x ∈ (s t).toList :=
      Finset.mem_toList.mpr (hts t ht x (by rw [hxl]; exact Option.some_ne_none l))
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hmem
    have hjz : j < z := by
      have h1 := hs t ht
      rw [← Finset.length_toList] at h1
      omega
    refine ⟨⟨j, hjz⟩, ?_⟩
    rw [hf]
    simp [List.getElem?_eq_getElem hj, hjx, hxl]
  have dec : ∀ t j x l, f t j = some (x, l) → t x = some l := by
    intro t j x l h
    rw [hf] at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨y, -, l', hl', rfl, rfl⟩ := h
    exact hl'
  have hinj : Set.InjOn f (W : Set (α → Option β)) := by
    intro t ht t' ht' he
    have ht1 : t ∈ W := Finset.mem_coe.mp ht
    have ht1' : t' ∈ W := Finset.mem_coe.mp ht'
    funext x
    have h1 : ∀ l, t x = some l → t' x = some l := by
      intro l hl
      obtain ⟨j, hj⟩ := key t ht1 x l hl
      rw [he] at hj
      exact dec t' j x l hj
    have h2 : ∀ l, t' x = some l → t x = some l := by
      intro l hl
      obtain ⟨j, hj⟩ := key t' ht1' x l hl
      rw [← he] at hj
      exact dec t j x l hj
    cases hx : t x with
    | none =>
      cases hx' : t' x with
      | none => rfl
      | some l =>
        rw [h2 l hx'] at hx
        exact absurd hx (Option.some_ne_none l)
    | some l => exact (h1 l hx).symm
  calc W.card ≤ (Finset.univ : Finset (Fin z → Option (α × β))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = (Fintype.card α * Fintype.card β + 1) ^ z := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
          Fintype.card_fin]

/-- The patterns with repeated edge classes and `M` middle occurrences have at most
`(4 #Occ + 1)^((4Δ+1) M + rootCount)` letter functions. -/
theorem card_letter_image_le (T : ∀ i, Traversal (τ i)) {Δ : ℕ}
    (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) (M : ℕ) :
    ((Finset.univ.filter (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ midCount p = M)).image
      (fun p => letter p T)).card ≤
      (4 * Fintype.card (Occ τ) + 1) ^ ((4 * Δ + 1) * M + rootCount T) := by
  set S := Finset.univ.filter (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ midCount p = M)
    with hS
  have hSmem : ∀ q ∈ S, EdgeRepeats q ∧ midCount q = M := by
    intro q hq
    rw [hS] at hq
    exact (Finset.mem_filter.mp hq).2
  have h1 : (S.image (fun p => letter p T)).card ≤ (S.image (fun p => letterType p T)).card := by
    refine Finset.card_le_card_of_surjOn
      (fun t => if h : ∃ q ∈ S, letterType q T = t then letter (Classical.choose h) T
        else fun _ => Letter.new) ?_
    intro l hl
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hl)
    have hex : ∃ q ∈ S, letterType q T = letterType p T := ⟨p, hpS, rfl⟩
    refine ⟨letterType p T, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hpS), ?_⟩
    obtain ⟨hqS, hq⟩ := Classical.choose_spec hex
    simp only [dite_eq_left hex]
    exact letter_eq_of_letterType_eq (hSmem _ hqS).1 (hSmem p hpS).1 T hq
  have h2 : (S.image (fun p => letterType p T)).card ≤
      (Fintype.card (Occ τ) * Fintype.card Letter + 1) ^ ((4 * Δ + 1) * M + rootCount T) := by
    apply card_le_pow_of_card_support_le
    intro t ht
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨-, hM⟩ := hSmem p hpS
    refine ⟨typeSet p T, ?_, fun x hx => ?_⟩
    · rw [← hM]
      exact card_typeSet_le _ T hdeg
    · by_contra hZ
      exact hx (by simp [letterType, hZ])
  calc (S.image (fun p => letter p T)).card ≤ (S.image (fun p => letterType p T)).card := h1
    _ ≤ (Fintype.card (Occ τ) * Fintype.card Letter + 1) ^ ((4 * Δ + 1) * M + rootCount T) := h2
    _ = (4 * Fintype.card (Occ τ) + 1) ^ ((4 * Δ + 1) * M + rootCount T) := by
        rw [card_letter, Nat.mul_comm (Fintype.card (Occ τ)) 4]

end EllipsoidFitting.Graph.GeometricWord

end
