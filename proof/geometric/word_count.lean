import proof.geometric.word_code

/-!
# Generic geometric word bound: the weighted pattern count

For a word with active degrees `≤ Δ` and `1/4 ≤ γ ≤ 1`, the patterns with repeated edge classes
and `M` middle occurrences, weighted by `(γ/2)` per square class, sum to at most
`countLoss^M · γ^(Σ squares / 2) · (Δ!)^(exceptional vertices) · ((4N+1)N)^(roots)`, with `N` the
number of occurrences. The `edgeSmall` choices below the second occurrence of a class without middle
occurrences multiply to at most the branching factor of that occurrence, which is at most two for
an ordinary square; the factor two pairs with the `γ/2` of the square class. All other choices are
charged to middle occurrences and roots, and all square classes with three or more occurrences to
middle occurrences.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GeometricWord
open OriginalEstimatesProof

variable {k : ℕ} {τ : Fin k → BipartiteShape}

/-- The polynomial loss per middle occurrence in the pattern count. -/
noncomputable def countLoss (k n Δ : ℕ) : ℝ :=
  (4 * n + 1 : ℝ) ^ (4 * Δ + 1) * 8 * ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) * n

/-- Square classes are counted by their first occurrences. -/
theorem card_square_classes_eq (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i)) :
    Nat.card (Quotient p.square) =
      (Finset.univ.filter (fun x : Occ τ => x.2.isLeft ∧ letter p T x = .new)).card := by
  have hmem : ∀ x : Occ τ,
      x ∈ Finset.univ.filter (fun x : Occ τ => x.2.isLeft ∧ letter p T x = .new) ↔
        x.2.isLeft ∧ ¬Old p T x := by
    intro x
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, (letter_eq_new_iff p T).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Finset.mem_univ _, h1,
        (letter_eq_new_iff p T).mpr h2⟩
  rw [← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_eq_of_bijective
    (fun u => Quotient.mk p.square ⟨u.1.1, u.1.2.getLeft ((hmem u.1).mp u.2).1⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨i, a | c⟩, hu⟩ ⟨⟨j, b | d⟩, hv⟩ h
    · have h' := Quotient.exact h
      have hsame : Same p ⟨i, .inl a⟩ ⟨j, .inl b⟩ := h'
      have e1 := eq_first_of_not_old p T hsame ((hmem _).mp hu).2
      have e2 := eq_first_of_not_old p T (same_refl p ⟨j, .inl b⟩) ((hmem _).mp hv).2
      exact Subtype.ext (e1.trans e2.symm)
    · have := ((hmem _).mp hv).1
      simp at this
    · have := ((hmem _).mp hu).1
      simp at this
    · have := ((hmem _).mp hu).1
      simp at this
  · intro C
    obtain ⟨⟨i, a⟩, rfl⟩ := Quotient.exists_rep C
    have hf := first_same p T ⟨i, .inl a⟩
    have hno := first_not_old p T ⟨i, .inl a⟩
    generalize first p T ⟨i, .inl a⟩ = y at hf hno
    obtain ⟨j, b | c⟩ := y
    · exact ⟨⟨⟨j, .inl b⟩, (hmem _).mpr ⟨rfl, hno⟩⟩, Quotient.sound hf⟩
    · exact False.elim hf

/-- Two old occurrences of one class without middle occurrences coincide. -/
private theorem eq_of_same_of_old_of_not_big {p : TraceOverlapPattern τ} (T : ∀ i, Traversal (τ i))
    {u u' : Occ τ} (h : Same p u u') (hu : Old p T u) (hu' : Old p T u') (hb : ¬Big p u) :
    u = u' := by
  by_contra hne
  have hfu : first p T u ≠ u := fun e => first_not_old p T u (by rw [e]; exact hu)
  have hfu' : first p T u ≠ u' := fun e => first_not_old p T u (by rw [e]; exact hu')
  have hcard := card_class_le_two_of_not_middle p u (fun y hy hm => hb ⟨y, hy, hm⟩)
  have hsub : ({first p T u, u, u'} : Finset (Occ τ)) ⊆
      Finset.univ.filter (fun y => Same p y u) := by
    intro y hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact first_same p T u
    · exact same_refl p _
    · exact same_symm p h
  have h3 : ({first p T u, u, u'} : Finset (Occ τ)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, hfu, hfu', hne, rfl⟩
  have := Finset.card_le_card hsub
  omega

/-- Old square occurrences of classes without middle occurrences are at most the square
classes. -/
theorem card_le_nat_card_quotient_square {p : TraceOverlapPattern τ}
    (T : ∀ i, Traversal (τ i)) (G : Finset (Occ τ))
    (hG : ∀ u ∈ G, u.2.isLeft ∧ Old p T u ∧ ¬Big p u) :
    G.card ≤ Nat.card (Quotient p.square) := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective
    (fun u : G => Quotient.mk p.square ⟨u.1.1, u.1.2.getLeft (hG u.1 u.2).1⟩) ?_
  rintro ⟨⟨i, a | c⟩, hu⟩ ⟨⟨j, b | d⟩, hv⟩ h
  · have h' := Quotient.exact h
    have hsame : Same p ⟨i, .inl a⟩ ⟨j, .inl b⟩ := h'
    exact Subtype.ext
      (eq_of_same_of_old_of_not_big T hsame (hG _ hu).2.1 (hG _ hv).2.1 (hG _ hu).2.2)
  · have := (hG _ hv).1
    simp at this
  · have := (hG _ hu).1
    simp at this
  · have := (hG _ hu).1
    simp at this

/-- The branching factor is at most two at an ordinary square, one at an ordinary circle, `Δ!` at
an exceptional circle and `2·Δ!` at an exceptional square. -/
private theorem branching_le_ite_mul_ite {σ : BipartiteShape} (T : Traversal σ) {Δ : ℕ}
    (hdeg : ∀ x, activeDegree σ x ≤ Δ) (w : σ.Vertex) :
    T.branching w ≤
      (if T.IsExceptional w then Δ.factorial else 1) * (if w.isLeft then 2 else 1) := by
  by_cases hw : T.IsExceptional w
  · rw [ite_eq_left hw]
    have h1 := T.branching_le_factorial hdeg w
    have h2 : 1 ≤ (if w.isLeft then 2 else 1) := by split_ifs <;> norm_num
    calc T.branching w ≤ Δ.factorial := h1
      _ = Δ.factorial * 1 := (mul_one _).symm
      _ ≤ Δ.factorial * (if w.isLeft then 2 else 1) := Nat.mul_le_mul_left _ h2
  · rw [ite_eq_right hw, one_mul]
    split_ifs with hl
    · cases w with
      | inl a =>
        have : ¬2 < T.branching (.inl a) := hw
        omega
      | inr c => simp at hl
    · cases w with
      | inl a => simp at hl
      | inr c =>
        have : ¬1 < T.branching (.inr c) := hw
        omega

/-- Inside one block, the `laterFrom` factors of non-root vertices multiply to at most `Δ!` per
exceptional parent and `2` per square parent. -/
private theorem prod_laterFrom_le_factorial_pow_mul_two_pow {σ : BipartiteShape}
    (T : Traversal σ) {Δ : ℕ} (hdeg : ∀ x, activeDegree σ x ≤ Δ) (E : Finset σ.Vertex)
    (hE : ∀ v ∈ E, v ∉ T.roots) :
    ∏ v ∈ E, T.laterFrom v ≤
      Δ.factorial ^ ((E.image T.parent).filter T.IsExceptional).card *
        2 ^ ((E.image T.parent).filter (fun w => w.isLeft)).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := E) (t := E.image T.parent) (g := T.parent)
    (fun v hv => Finset.mem_image_of_mem T.parent hv) T.laterFrom]
  calc ∏ w ∈ E.image T.parent, ∏ v ∈ E with T.parent v = w, T.laterFrom v
      ≤ ∏ w ∈ E.image T.parent, T.branching w := by
        refine Finset.prod_le_prod (fun w _ => ?_)
        refine T.prod_laterFrom_children_le w _ (fun v hv => ?_)
        rw [Finset.mem_filter] at hv
        exact ⟨hE v hv.1, hv.2⟩
    _ ≤ ∏ w ∈ E.image T.parent, ((if T.IsExceptional w then Δ.factorial else 1) *
          (if w.isLeft then 2 else 1)) :=
        Finset.prod_le_prod (fun w _ => branching_le_ite_mul_ite T hdeg w)
    _ = _ := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter,
          Finset.prod_const, Finset.prod_const]

/-- The `edgeSmall` choices multiply to at most `2^(square classes)·(Δ!)^(exceptional)`. -/
theorem prod_laterFrom_edgeSmall_le (p : TraceOverlapPattern τ)
    (T : ∀ i, Traversal (τ i)) {Δ : ℕ} (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) :
    ∏ x ∈ Finset.univ.filter (fun x : Occ τ => letter p T x = .edgeSmall),
        (T x.1).laterFrom x.2 ≤
      2 ^ Nat.card (Quotient p.square) * Δ.factorial ^ (∑ i, (T i).exceptionalCount) := by
  -- the `edgeSmall` occurrences, block by block
  let E : ∀ i, Finset (τ i).Vertex := fun i =>
    Finset.univ.filter (fun v : (τ i).Vertex => letter p T ⟨i, v⟩ = .edgeSmall)
  have hE : ∀ i, ∀ v ∈ E i, letter p T ⟨i, v⟩ = .edgeSmall := fun i v hv =>
    (Finset.mem_filter.mp hv).2
  have h1 : ∏ x ∈ Finset.univ.filter (fun x : Occ τ => letter p T x = .edgeSmall),
      (T x.1).laterFrom x.2 = ∏ i, ∏ v ∈ E i, (T i).laterFrom v := by
    rw [Finset.prod_filter, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun i _ => (Finset.prod_filter _ _).symm
  rw [h1]
  have hsq : ∑ i, (((E i).image (T i).parent).filter (fun w => w.isLeft)).card ≤
      Nat.card (Quotient p.square) := by
    rw [← Finset.card_sigma]
    apply card_le_nat_card_quotient_square T
    rintro ⟨i, w⟩ hu
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_image] at hu
    obtain ⟨⟨v, hv, hpv⟩, hleft⟩ := hu
    subst hpv
    have hx := hE i v hv
    exact ⟨hleft, old_parent_of_edgeSeen p T (edgeSeen_of_letter p T (Or.inl hx)).2.2,
      fun hb => by simpa [hx] using (letter_eq_edgeBig_iff (Or.inl hx)).mpr hb⟩
  have hexc : ∑ i, (((E i).image (T i).parent).filter (T i).IsExceptional).card ≤
      ∑ i, (T i).exceptionalCount :=
    Finset.sum_le_sum (fun i _ =>
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
  calc ∏ i, ∏ v ∈ E i, (T i).laterFrom v
      ≤ ∏ i, (Δ.factorial ^ (((E i).image (T i).parent).filter (T i).IsExceptional).card *
          2 ^ (((E i).image (T i).parent).filter (fun w => w.isLeft)).card) := by
        refine Finset.prod_le_prod (fun i _ => ?_)
        exact prod_laterFrom_le_factorial_pow_mul_two_pow (T i) (hdeg i) (E i)
          (fun v hv => (edgeSeen_of_letter p T (Or.inl (hE i v hv))).1)
    _ = Δ.factorial ^ (∑ i, (((E i).image (T i).parent).filter (T i).IsExceptional).card) *
          2 ^ (∑ i, (((E i).image (T i).parent).filter (fun w => w.isLeft)).card) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    _ ≤ Δ.factorial ^ (∑ i, (T i).exceptionalCount) * 2 ^ Nat.card (Quotient p.square) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.factorial_pos Δ) hexc)
          (Nat.pow_le_pow_right (by norm_num) hsq)
    _ = 2 ^ Nat.card (Quotient p.square) * Δ.factorial ^ (∑ i, (T i).exceptionalCount) :=
        mul_comm _ _

/-- `edgeBig` steps number at most `3Δ·midCount`: they sit below occurrences of classes with a
middle occurrence. -/
theorem card_edgeBig_le {p : TraceOverlapPattern τ} (T : ∀ i, Traversal (τ i)) {Δ : ℕ}
    (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) :
    (Finset.univ.filter (fun x : Occ τ => letter p T x = .edgeBig)).card ≤
      3 * Δ * midCount p := by
  -- an `edgeBig` occurrence is a non-root occurrence below a class with a middle occurrence
  calc (Finset.univ.filter (fun x : Occ τ => letter p T x = .edgeBig)).card
      ≤ Δ * (Finset.univ.filter (fun u : Occ τ => ∃ y, Same p y u ∧ IsMiddle p y)).card :=
        card_le_mul_card_of_parentOcc_mem T hdeg _ _ fun x hx => by
          have hx' := (Finset.mem_filter.mp hx).2
          exact ⟨(edgeSeen_of_letter p T (Or.inr hx')).1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (letter_eq_edgeBig_iff (Or.inr hx')).mp hx'⟩⟩
    _ ≤ Δ * (3 * midCount p) := Nat.mul_le_mul_left _ (card_big_occurrences_le p)
    _ = 3 * Δ * midCount p := by ring

/-- In a pattern with repeated edge classes, skips number at most `midCount + rootCount`: each is a
middle occurrence or a root. -/
theorem card_skip_le {p : TraceOverlapPattern τ} (hp : EdgeRepeats p)
    (T : ∀ i, Traversal (τ i)) :
    (Finset.univ.filter (fun x : Occ τ => letter p T x = .skip)).card ≤
      midCount p + rootCount T := by
  classical
  have hsub : Finset.univ.filter (fun x : Occ τ => letter p T x = .skip) ⊆
      Finset.univ.filter (IsMiddle p) ∪ Finset.univ.filter (fun x => ¬NonRoot T x) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    by_cases hnr : NonRoot T x
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isMiddle_of_skip hp T hnr hx.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnr⟩)
  calc (Finset.univ.filter (fun x : Occ τ => letter p T x = .skip)).card
      ≤ (Finset.univ.filter (IsMiddle p) ∪ Finset.univ.filter (fun x => ¬NonRoot T x)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (IsMiddle p)).card +
          (Finset.univ.filter (fun x => ¬NonRoot T x)).card := Finset.card_union_le _ _
    _ ≤ midCount p + rootCount T :=
        Nat.add_le_add le_rfl (card_le_rootCount T _ (fun x hx => (Finset.mem_filter.mp hx).2))

/-- Square occurrences number at most twice the square classes plus three times the
middle occurrences. -/
theorem sum_squares_le (p : TraceOverlapPattern τ) :
    ∑ i, (τ i).squares ≤ 2 * Nat.card (Quotient p.square) + 3 * midCount p := by
  classical
  -- square occurrences as vertex occurrences
  let g : SquareOccurrence τ → Occ τ := fun a => ⟨a.1, .inl a.2⟩
  have hg : Function.Injective g := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [g, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    rw [heq_eq_eq, Sum.inl.injEq] at h
    rw [h]
  have hsame : ∀ a b : SquareOccurrence τ, p.square.r a b → Same p (g a) (g b) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    exact h
  have hsum : ∑ i, (τ i).squares = (Finset.univ : Finset (SquareOccurrence τ)).card := by
    rw [Finset.card_univ, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  rw [hsum, ← Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun a : SquareOccurrence τ => Big p (g a))]
  -- occurrences of classes with a middle occurrence
  have hbig : (Finset.univ.filter (fun a : SquareOccurrence τ => Big p (g a))).card ≤
      3 * midCount p := by
    refine le_trans ?_ (card_big_occurrences_le p)
    refine Finset.card_le_card_of_injOn g ?_ hg.injOn
    intro a ha
    rw [Finset.coe_filter] at ha
    rw [Finset.coe_filter]
    exact ⟨Finset.mem_univ _, ha.2⟩
  -- classes without middle occurrences have at most two occurrences
  have hsmall : (Finset.univ.filter (fun a : SquareOccurrence τ => ¬Big p (g a))).card ≤
      2 * Nat.card (Quotient p.square) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_le_mul_card_image_of_maps_to (f := Quotient.mk p.square)
      (fun a _ => Finset.mem_univ _) 2 ?_
    intro C _
    by_cases hne : ((Finset.univ.filter (fun a : SquareOccurrence τ => ¬Big p (g a))).filter
        (fun a => Quotient.mk p.square a = C)).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      rw [Finset.mem_filter, Finset.mem_filter] at ha₀
      obtain ⟨⟨_, ha₀big⟩, ha₀C⟩ := ha₀
      have hnm : ∀ y, Same p y (g a₀) → ¬IsMiddle p y := by
        intro y hy hmid
        exact ha₀big ⟨y, hy, hmid⟩
      refine le_trans ?_ (card_class_le_two_of_not_middle p (g a₀) hnm)
      refine Finset.card_le_card_of_injOn g ?_ hg.injOn
      intro a ha
      rw [Finset.coe_filter] at ha
      rw [Finset.coe_filter]
      obtain ⟨_, haC⟩ := ha
      refine ⟨Finset.mem_univ _, hsame a a₀ ?_⟩
      exact Quotient.exact (haC.trans ha₀C.symm)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  omega

/-- For a word with active degrees `≤ Δ`, `1/4 ≤ γ ≤ 1` and a pattern with repeated edge classes and
`M` middle occurrences, `(γ/2)^S ∏ₓ choiceBound x ≤ (8 (Δk)^(3Δ) N)^M γ^(Σ squares / 2) (Δ!)^E N^R`,
with `S` the number of square classes, `N` the number of occurrences, `E` the number of exceptional
vertices and `R` the number of roots. -/
theorem weighted_choiceBound_le {p : TraceOverlapPattern τ} (hp : EdgeRepeats p)
    (T : ∀ i, Traversal (τ i)) {Δ : ℕ} (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ)
    {γ : ℝ} (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 1) :
    (γ / 2) ^ Nat.card (Quotient p.square) * (∏ x, (choiceBound T Δ (letter p T) x : ℝ)) ≤
      (8 * ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) * Fintype.card (Occ τ)) ^ midCount p *
        γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
        (Δ.factorial : ℝ) ^ (∑ i, (T i).exceptionalCount) *
        (Fintype.card (Occ τ) : ℝ) ^ rootCount T := by
  classical
  -- the product of the choice bounds, letter by letter
  have hfac : ∀ x, choiceBound T Δ (letter p T) x =
      (if letter p T x = .edgeSmall then (T x.1).laterFrom x.2 else 1) *
        (if letter p T x = .edgeBig then Δ * k else 1) *
        (if letter p T x = .skip then Fintype.card (Occ τ) else 1) := by
    intro x
    unfold choiceBound
    cases letter p T x <;> simp
  have hprod : ∏ x, choiceBound T Δ (letter p T) x =
      (∏ x ∈ Finset.univ.filter (fun x : Occ τ => letter p T x = .edgeSmall),
          (T x.1).laterFrom x.2) *
        (Δ * k) ^ (Finset.univ.filter (fun x : Occ τ => letter p T x = .edgeBig)).card *
        Fintype.card (Occ τ) ^
          (Finset.univ.filter (fun x : Occ τ => letter p T x = .skip)).card := by
    rw [Finset.prod_congr rfl (fun x _ => hfac x), Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter, ← Finset.prod_filter,
      Finset.prod_const, Finset.prod_const]
  -- the exponents of the `edgeBig` and `skip` factors
  have hM_le : midCount p ≤ Fintype.card (Occ τ) := Finset.card_le_univ _
  have hD : (Δ * k) ^ (Finset.univ.filter (fun x : Occ τ => letter p T x = .edgeBig)).card ≤
      (Δ * k) ^ (3 * Δ * midCount p) := by
    have heB := card_edgeBig_le (p := p) T hdeg
    rcases Nat.eq_zero_or_pos (Δ * k) with hD0 | hD0
    · have h0 : 3 * Δ * midCount p = 0 := by
        rcases Nat.mul_eq_zero.mp hD0 with hΔ | hk
        · rw [hΔ, Nat.mul_zero, Nat.zero_mul]
        · have hM0 : midCount p = 0 := by
            unfold midCount
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _
            exact absurd x.1.isLt (by omega)
          rw [hM0, Nat.mul_zero]
      rw [h0] at heB ⊢
      rw [Nat.le_zero.mp heB]
    · exact Nat.pow_le_pow_right hD0 heB
  have hn : Fintype.card (Occ τ) ^
        (Finset.univ.filter (fun x : Occ τ => letter p T x = .skip)).card ≤
      Fintype.card (Occ τ) ^ (midCount p + rootCount T) := by
    have hsk := card_skip_le hp T
    rcases Nat.eq_zero_or_pos (Fintype.card (Occ τ)) with hn0 | hn0
    · have hM0 : midCount p + rootCount T = 0 := by
        have := rootCount_le_card T
        omega
      rw [hM0] at hsk ⊢
      rw [Nat.le_zero.mp hsk]
    · exact Nat.pow_le_pow_right hn0 hsk
  have hnat : ∏ x, choiceBound T Δ (letter p T) x ≤
      2 ^ Nat.card (Quotient p.square) * Δ.factorial ^ (∑ i, (T i).exceptionalCount) *
        (Δ * k) ^ (3 * Δ * midCount p) * Fintype.card (Occ τ) ^ (midCount p + rootCount T) := by
    rw [hprod]
    exact Nat.mul_le_mul (Nat.mul_le_mul (prod_laterFrom_edgeSmall_le _ T hdeg) hD) hn
  have hreal : (∏ x, (choiceBound T Δ (letter p T) x : ℝ)) ≤
      (2 : ℝ) ^ Nat.card (Quotient p.square) *
        (Δ.factorial : ℝ) ^ (∑ i, (T i).exceptionalCount) *
        ((Δ * k : ℕ) : ℝ) ^ (3 * Δ * midCount p) *
        (Fintype.card (Occ τ) : ℝ) ^ (midCount p + rootCount T) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hnat
  -- the square weights: `γ^S ≤ 8^M γ^(Σ squares / 2)`
  have hγ0 : 0 < γ := by linarith
  have hkey : γ ^ Nat.card (Quotient p.square) ≤
      8 ^ midCount p * γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) := by
    have hsq := sum_squares_le p
    have hs0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
    have hs2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0.le
    have hs1 : Real.sqrt γ ≤ 1 := by nlinarith
    have hshalf : 1 / 2 ≤ Real.sqrt γ := by nlinarith
    have hrpow : γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) =
        Real.sqrt γ ^ (∑ i, (τ i).squares) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hγ0.le]
      congr 1
      ring
    have h3 : (1 / 8 : ℝ) ≤ Real.sqrt γ ^ 3 := by
      calc (1 / 8 : ℝ) = (1 / 2) ^ 3 := by norm_num
        _ ≤ Real.sqrt γ ^ 3 := pow_le_pow_left₀ (by norm_num) hshalf 3
    have h4 : (1 / 8 : ℝ) ^ midCount p ≤ (Real.sqrt γ ^ 3) ^ midCount p :=
      pow_le_pow_left₀ (by norm_num) h3 _
    have h5 : Real.sqrt γ ^ (2 * Nat.card (Quotient p.square) + 3 * midCount p) ≤
        Real.sqrt γ ^ (∑ i, (τ i).squares) := pow_le_pow_of_le_one hs0 hs1 hsq
    have h6 : Real.sqrt γ ^ (2 * Nat.card (Quotient p.square) + 3 * midCount p) =
        γ ^ Nat.card (Quotient p.square) * (Real.sqrt γ ^ 3) ^ midCount p := by
      rw [pow_add, pow_mul, pow_mul, hs2]
    have h8 : (8 : ℝ) ^ midCount p * (1 / 8) ^ midCount p = 1 := by
      rw [← mul_pow]; norm_num
    rw [hrpow]
    calc γ ^ Nat.card (Quotient p.square)
        = 8 ^ midCount p * (γ ^ Nat.card (Quotient p.square) * (1 / 8 : ℝ) ^ midCount p) := by
          rw [mul_left_comm, h8, mul_one]
      _ ≤ 8 ^ midCount p *
            (γ ^ Nat.card (Quotient p.square) * (Real.sqrt γ ^ 3) ^ midCount p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity))
            (by positivity)
      _ = 8 ^ midCount p *
            Real.sqrt γ ^ (2 * Nat.card (Quotient p.square) + 3 * midCount p) := by
          rw [h6]
      _ ≤ 8 ^ midCount p * Real.sqrt γ ^ (∑ i, (τ i).squares) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
  have hS2 : (γ / 2) ^ Nat.card (Quotient p.square) * (2 : ℝ) ^ Nat.card (Quotient p.square) =
      γ ^ Nat.card (Quotient p.square) := by
    rw [← mul_pow, div_mul_cancel₀ γ two_ne_zero]
  calc (γ / 2) ^ Nat.card (Quotient p.square) * (∏ x, (choiceBound T Δ (letter p T) x : ℝ))
      ≤ (γ / 2) ^ Nat.card (Quotient p.square) *
          ((2 : ℝ) ^ Nat.card (Quotient p.square) *
            (Δ.factorial : ℝ) ^ (∑ i, (T i).exceptionalCount) *
            ((Δ * k : ℕ) : ℝ) ^ (3 * Δ * midCount p) *
            (Fintype.card (Occ τ) : ℝ) ^ (midCount p + rootCount T)) :=
        mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = γ ^ Nat.card (Quotient p.square) *
          ((Δ.factorial : ℝ) ^ (∑ i, (T i).exceptionalCount) *
            ((Δ * k : ℕ) : ℝ) ^ (3 * Δ * midCount p) *
            (Fintype.card (Occ τ) : ℝ) ^ (midCount p + rootCount T)) := by
        rw [← hS2]; ring
    _ ≤ (8 ^ midCount p * γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2)) *
          ((Δ.factorial : ℝ) ^ (∑ i, (T i).exceptionalCount) *
            ((Δ * k : ℕ) : ℝ) ^ (3 * Δ * midCount p) *
            (Fintype.card (Occ τ) : ℝ) ^ (midCount p + rootCount T)) :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = (8 * ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) * Fintype.card (Occ τ)) ^ midCount p *
          γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
          (Δ.factorial : ℝ) ^ (∑ i, (T i).exceptionalCount) *
          (Fintype.card (Occ τ) : ℝ) ^ rootCount T := by
        rw [pow_add, mul_pow, mul_pow, ← pow_mul]; ring

/-- **The weighted pattern count.** For a word with active degrees `≤ Δ` and `1/4 ≤ γ ≤ 1`, the
patterns with repeated edge classes and `M` middle occurrences, weighted by `γ/2` per square class,
sum to at most `countLoss^M γ^(Σ squares / 2) (Δ!)^E ((4N+1)N)^R`, with `N` the number of
occurrences, `E` the number of exceptional vertices and `R` the number of roots. -/
theorem sum_edgeRepeats_midCount_le (T : ∀ i, Traversal (τ i)) {Δ : ℕ}
    (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) {γ : ℝ} (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 1)
    (M : ℕ) :
    ∑ p ∈ Finset.univ.filter (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ midCount p = M),
        (γ / 2) ^ Nat.card (Quotient p.square) ≤
      countLoss k (Fintype.card (Occ τ)) Δ ^ M *
        γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
        (Δ.factorial : ℝ) ^ (∑ i, (T i).exceptionalCount) *
        ((4 * (Fintype.card (Occ τ) : ℝ) + 1) * Fintype.card (Occ τ)) ^ rootCount T := by
  classical
  set F := Finset.univ.filter
    (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ midCount p = M)
  set B : ℝ := (8 * ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) * Fintype.card (Occ τ)) ^ M *
      γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
      (Δ.factorial : ℝ) ^ (∑ i, (T i).exceptionalCount) *
      (Fintype.card (Occ τ) : ℝ) ^ rootCount T with hB
  have hB0 : 0 ≤ B := by positivity
  -- each letter fiber contributes at most `B`
  have hfib : ∀ ℓ ∈ F.image (fun p => letter p T),
      ∑ p ∈ F.filter (fun p => letter p T = ℓ), (γ / 2) ^ Nat.card (Quotient p.square) ≤ B := by
    intro ℓ hℓ
    obtain ⟨p₀, hp₀F, hp₀ℓ⟩ := Finset.mem_image.mp hℓ
    have hp₀ : EdgeRepeats p₀ ∧ midCount p₀ = M := (Finset.mem_filter.mp hp₀F).2
    have hS : ∀ p ∈ F.filter (fun p => letter p T = ℓ),
        (γ / 2) ^ Nat.card (Quotient p.square) = (γ / 2) ^ Nat.card (Quotient p₀.square) := by
      intro p hp
      have hpℓ : letter p T = ℓ := (Finset.mem_filter.mp hp).2
      rw [card_square_classes_eq p T, card_square_classes_eq p₀ T, hpℓ, hp₀ℓ]
    rw [Finset.sum_congr rfl hS, Finset.sum_const, nsmul_eq_mul]
    have hcard : (F.filter (fun p => letter p T = ℓ)).card ≤ ∏ x, choiceBound T Δ ℓ x := by
      refine le_trans (Finset.card_le_card ?_) (card_letter_fiber_le T hdeg ℓ)
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpF : EdgeRepeats p ∧ midCount p = M := (Finset.mem_filter.mp hp.1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpF.1, hp.2⟩
    have hw := weighted_choiceBound_le hp₀.1 T hdeg hγ hγ1
    rw [hp₀.2, hp₀ℓ] at hw
    calc ((F.filter (fun p => letter p T = ℓ)).card : ℝ) *
          (γ / 2) ^ Nat.card (Quotient p₀.square)
        ≤ (∏ x, (choiceBound T Δ ℓ x : ℝ)) * (γ / 2) ^ Nat.card (Quotient p₀.square) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← Nat.cast_prod]
          exact_mod_cast hcard
      _ = (γ / 2) ^ Nat.card (Quotient p₀.square) * (∏ x, (choiceBound T Δ ℓ x : ℝ)) :=
          mul_comm _ _
      _ ≤ B := hw
  calc ∑ p ∈ F, (γ / 2) ^ Nat.card (Quotient p.square)
      = ∑ ℓ ∈ F.image (fun p => letter p T),
          ∑ p ∈ F.filter (fun p => letter p T = ℓ), (γ / 2) ^ Nat.card (Quotient p.square) :=
        (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
    _ ≤ ∑ _ℓ ∈ F.image (fun p => letter p T), B := Finset.sum_le_sum hfib
    _ = ((F.image (fun p => letter p T)).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((4 * Fintype.card (Occ τ) + 1) ^ ((4 * Δ + 1) * M + rootCount T) : ℕ) : ℝ) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB0
        exact_mod_cast card_letter_image_le T hdeg M
    _ = countLoss k (Fintype.card (Occ τ)) Δ ^ M *
          γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
          (Δ.factorial : ℝ) ^ (∑ i, (T i).exceptionalCount) *
          ((4 * (Fintype.card (Occ τ) : ℝ) + 1) * Fintype.card (Occ τ)) ^ rootCount T := by
        have hX : (((4 * Fintype.card (Occ τ) + 1) ^ ((4 * Δ + 1) * M + rootCount T) : ℕ) : ℝ) =
            ((4 * (Fintype.card (Occ τ) : ℝ) + 1) ^ (4 * Δ + 1)) ^ M *
              (4 * (Fintype.card (Occ τ) : ℝ) + 1) ^ rootCount T := by
          rw [pow_add, pow_mul]; norm_cast
        have alg : ∀ X Z Y N G Fc : ℝ,
            X ^ M * Z ^ rootCount T * ((8 * Y * N) ^ M * G * Fc * N ^ rootCount T) =
              (X * 8 * Y * N) ^ M * G * Fc * (Z * N) ^ rootCount T := by
          intro X Z Y N G Fc; ring
        rw [hB, hX]
        unfold countLoss
        exact alg _ _ _ _ _ _

end EllipsoidFitting.Graph.GeometricWord
