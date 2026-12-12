import Mathlib

/-!
# Noncrossing perfect pairings are counted by the Catalan numbers

A pairing of an interval `Ico l r` of naturals is a finite set of arcs `(i, j)`, `i < j`, such that
every point of the interval lies on exactly one arc and no two arcs cross.  We prove that the
number of such pairings of `Ico a (a + n)` is `catalan (n / 2)` for even `n` and `0` for odd `n`.
-/

open Finset

namespace EllipsoidFitting.Roadmap.NoncrossingPairing

/-- `A` is a noncrossing perfect pairing of the point set `I`. -/
def IsNCP (I : Finset ℕ) (A : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ A, e.1 < e.2 ∧ e.1 ∈ I ∧ e.2 ∈ I) ∧
  (∀ x ∈ I, ∃! e, e ∈ A ∧ (x = e.1 ∨ x = e.2)) ∧
  (∀ e ∈ A, ∀ e' ∈ A, ¬ (e.1 < e'.1 ∧ e'.1 < e.2 ∧ e.2 < e'.2))

open scoped Classical in
/-- All noncrossing perfect pairings of `Ico l r`. -/
noncomputable def ncpSetI (l r : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ((Finset.Ico l r ×ˢ Finset.Ico l r).powerset).filter (IsNCP (Finset.Ico l r))

/-- All noncrossing perfect pairings of the `n` points `a, ..., a + n - 1`. -/
noncomputable def ncpSet (a n : ℕ) : Finset (Finset (ℕ × ℕ)) := ncpSetI a (a + n)

/-- The number of noncrossing perfect pairings of `n` consecutive points starting at `a`. -/
noncomputable def ncpCount (a n : ℕ) : ℕ := (ncpSet a n).card

lemma mem_ncpSetI {l r : ℕ} {A : Finset (ℕ × ℕ)} :
    A ∈ ncpSetI l r ↔ IsNCP (Finset.Ico l r) A := by
  classical
  unfold ncpSetI
  rw [mem_filter, mem_powerset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun e he => ?_, h⟩
    obtain ⟨_, h1, h2⟩ := h.1 e he
    exact mem_product.2 ⟨h1, h2⟩

lemma bounds {a b : ℕ} {A : Finset (ℕ × ℕ)} (h : IsNCP (Finset.Ico a b) A) :
    ∀ e ∈ A, a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < b := by
  intro e he
  obtain ⟨h1, h2, h3⟩ := h.1 e he
  rw [mem_Ico] at h2 h3
  exact ⟨h2.1, h1, h3.2⟩

lemma touch_eq {l r : ℕ} {A : Finset (ℕ × ℕ)} (hA : IsNCP (Finset.Ico l r) A) {x : ℕ}
    (hx : x ∈ Finset.Ico l r) {e e' : ℕ × ℕ} (he : e ∈ A) (he' : e' ∈ A)
    (h : x = e.1 ∨ x = e.2) (h' : x = e'.1 ∨ x = e'.2) : e = e' := by
  obtain ⟨u, _, hu⟩ := hA.2.1 x hx
  rw [hu e ⟨he, h⟩, hu e' ⟨he', h'⟩]

lemma exists_arc {l r : ℕ} {A : Finset (ℕ × ℕ)} (hA : IsNCP (Finset.Ico l r) A) (hlr : l < r) :
    ∃ p, l < p ∧ p < r ∧ (l, p) ∈ A := by
  obtain ⟨e, ⟨heA, hx⟩, _⟩ := hA.2.1 l (mem_Ico.2 ⟨le_refl _, hlr⟩)
  obtain ⟨b1, b2, b3⟩ := bounds hA e heA
  rcases hx with hx | hx
  · refine ⟨e.2, by omega, b3, ?_⟩
    have : e = (l, e.2) := Prod.ext hx.symm rfl
    rwa [← this]
  · omega

lemma split {l r p : ℕ} {A : Finset (ℕ × ℕ)} (hA : IsNCP (Finset.Ico l r) A) (hp : (l, p) ∈ A) :
    ∀ e ∈ A, e = (l, p) ∨ (l < e.1 ∧ e.2 < p) ∨ p < e.1 := by
  intro e he
  by_cases hne : e = (l, p)
  · exact Or.inl hne
  right
  obtain ⟨b1, b2, b3⟩ := bounds hA e he
  have c : l < p ∧ p < r := by
    have := bounds hA _ hp
    exact ⟨this.2.1, this.2.2⟩
  have h1 : e.1 ≠ l := fun h => hne (touch_eq hA (x := l) (mem_Ico.2 ⟨le_refl _, by omega⟩)
    he hp (Or.inl h.symm) (Or.inl rfl))
  have h2 : e.1 ≠ p := fun h => hne (touch_eq hA (x := p) (mem_Ico.2 ⟨by omega, c.2⟩)
    he hp (Or.inl h.symm) (Or.inr rfl))
  have h3 : e.2 ≠ p := fun h => hne (touch_eq hA (x := p) (mem_Ico.2 ⟨by omega, c.2⟩)
    he hp (Or.inr h.symm) (Or.inr rfl))
  have h4 := hA.2.2 (l, p) hp e he
  have h4' : ¬ (l < e.1 ∧ e.1 < p ∧ p < e.2) := h4
  omega

lemma restrict_left {l r p : ℕ} {A : Finset (ℕ × ℕ)} (hA : IsNCP (Finset.Ico l r) A)
    (hp : (l, p) ∈ A) : IsNCP (Finset.Ico (l + 1) p) (A.filter (fun e => e.2 < p)) := by
  have c : l < p ∧ p < r := by
    have := bounds hA _ hp
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [mem_filter] at he
    obtain ⟨he, hlt⟩ := he
    obtain ⟨b1, b2, b3⟩ := bounds hA e he
    have h1 : e.1 ≠ l := fun h => by
      have := touch_eq hA (x := l) (mem_Ico.2 ⟨le_refl _, by omega⟩)
        he hp (Or.inl h.symm) (Or.inl rfl)
      rw [this] at hlt
      exact lt_irrefl _ hlt
    refine ⟨b2, ?_, ?_⟩ <;> rw [mem_Ico] <;> omega
  · intro x hx
    rw [mem_Ico] at hx
    obtain ⟨u, ⟨hu, hux⟩, huniq⟩ := hA.2.1 x (mem_Ico.2 ⟨by omega, by omega⟩)
    have hu2 : u.2 < p := by
      have bu := bounds hA u hu
      rcases split hA hp u hu with h | h | h
      · subst h; simp only at hux; omega
      · exact h.2
      · omega
    refine ⟨u, ⟨mem_filter.2 ⟨hu, hu2⟩, hux⟩, ?_⟩
    rintro y ⟨hy, hyx⟩
    exact huniq y ⟨(mem_filter.1 hy).1, hyx⟩
  · intro e he e' he'
    exact hA.2.2 e (mem_filter.1 he).1 e' (mem_filter.1 he').1

lemma restrict_right {l r p : ℕ} {A : Finset (ℕ × ℕ)} (hA : IsNCP (Finset.Ico l r) A)
    (hp : (l, p) ∈ A) : IsNCP (Finset.Ico (p + 1) r) (A.filter (fun e => p < e.1)) := by
  have c : l < p ∧ p < r := by
    have := bounds hA _ hp
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [mem_filter] at he
    obtain ⟨he, hlt⟩ := he
    obtain ⟨b1, b2, b3⟩ := bounds hA e he
    refine ⟨b2, ?_, ?_⟩ <;> rw [mem_Ico] <;> omega
  · intro x hx
    rw [mem_Ico] at hx
    obtain ⟨u, ⟨hu, hux⟩, huniq⟩ := hA.2.1 x (mem_Ico.2 ⟨by omega, by omega⟩)
    have hu2 : p < u.1 := by
      have bu := bounds hA u hu
      rcases split hA hp u hu with h | h | h
      · subst h; simp only at hux; omega
      · omega
      · exact h
    refine ⟨u, ⟨mem_filter.2 ⟨hu, hu2⟩, hux⟩, ?_⟩
    rintro y ⟨hy, hyx⟩
    exact huniq y ⟨(mem_filter.1 hy).1, hyx⟩
  · intro e he e' he'
    exact hA.2.2 e (mem_filter.1 he).1 e' (mem_filter.1 he').1

lemma glue {l r p : ℕ} {A1 A2 : Finset (ℕ × ℕ)} (hlp : l < p) (hpr : p < r)
    (h1 : IsNCP (Finset.Ico (l + 1) p) A1) (h2 : IsNCP (Finset.Ico (p + 1) r) A2) :
    IsNCP (Finset.Ico l r) (insert (l, p) (A1 ∪ A2)) := by
  have b1 := bounds h1
  have b2 := bounds h2
  have cls : ∀ y ∈ insert (l, p) (A1 ∪ A2), y = (l, p) ∨ y ∈ A1 ∨ y ∈ A2 := by
    intro y hy
    rcases mem_insert.1 hy with h | h
    · exact Or.inl h
    · rcases mem_union.1 h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases cls e he with rfl | he | he
    · simp only [mem_Ico]; omega
    · have := b1 e he; simp only [mem_Ico]; omega
    · have := b2 e he; simp only [mem_Ico]; omega
  · intro x hx
    rw [mem_Ico] at hx
    rcases lt_trichotomy x p with hxp | hxp | hxp
    · by_cases hxl : x = l
      · refine ⟨(l, p), ⟨mem_insert_self _ _, Or.inl hxl⟩, ?_⟩
        rintro y ⟨hy, hyx⟩
        rcases cls y hy with rfl | hy1 | hy2
        · rfl
        · have := b1 y hy1; exfalso; omega
        · have := b2 y hy2; exfalso; omega
      · obtain ⟨u, ⟨hu, hux⟩, huniq⟩ := h1.2.1 x (mem_Ico.2 ⟨by omega, hxp⟩)
        refine ⟨u, ⟨mem_insert_of_mem (mem_union_left _ hu), hux⟩, ?_⟩
        rintro y ⟨hy, hyx⟩
        rcases cls y hy with rfl | hy1 | hy2
        · exfalso; simp only at hyx; omega
        · exact huniq y ⟨hy1, hyx⟩
        · have := b2 y hy2; exfalso; omega
    · refine ⟨(l, p), ⟨mem_insert_self _ _, Or.inr hxp⟩, ?_⟩
      rintro y ⟨hy, hyx⟩
      rcases cls y hy with rfl | hy1 | hy2
      · rfl
      · have := b1 y hy1; exfalso; omega
      · have := b2 y hy2; exfalso; omega
    · obtain ⟨u, ⟨hu, hux⟩, huniq⟩ := h2.2.1 x (mem_Ico.2 ⟨by omega, hx.2⟩)
      refine ⟨u, ⟨mem_insert_of_mem (mem_union_right _ hu), hux⟩, ?_⟩
      rintro y ⟨hy, hyx⟩
      rcases cls y hy with rfl | hy1 | hy2
      · exfalso; simp only at hyx; omega
      · have := b1 y hy1; exfalso; omega
      · exact huniq y ⟨hy2, hyx⟩
  · intro e he e' he'
    rcases cls e he with rfl | he1 | he2 <;> rcases cls e' he' with rfl | he1' | he2'
    · intro h; simp only at h; omega
    · have := b1 e' he1'; intro h; simp only at h; omega
    · have := b2 e' he2'; intro h; simp only at h; omega
    · have := b1 e he1; intro h; simp only at h; omega
    · exact h1.2.2 e he1 e' he1'
    · have := b1 e he1; have := b2 e' he2'; intro h; omega
    · have := b2 e he2; intro h; simp only at h; omega
    · have := b1 e' he1'; have := b2 e he2; intro h; omega
    · exact h2.2.2 e he2 e' he2'

/-- The glueing map. -/
def Fp (l p : ℕ) (P : Finset (ℕ × ℕ) × Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  insert (l, p) (P.1 ∪ P.2)

lemma fp_injOn {l r p : ℕ} (hlp : l < p) :
    Set.InjOn (Fp l p) ↑(ncpSetI (l + 1) p ×ˢ ncpSetI (p + 1) r) := by
  have recL : ∀ P ∈ ncpSetI (l + 1) p ×ˢ ncpSetI (p + 1) r,
      (Fp l p P).filter (fun e => e.2 < p) = P.1 := by
    intro P hP
    obtain ⟨hP1, hP2⟩ := mem_product.1 hP
    have b1 := bounds (mem_ncpSetI.1 hP1)
    have b2 := bounds (mem_ncpSetI.1 hP2)
    ext e
    simp only [Fp, mem_filter, mem_insert, mem_union]
    constructor
    · rintro ⟨rfl | h | h, h'⟩
      · exfalso; simp only at h'; omega
      · exact h
      · have := b2 e h; omega
    · intro h
      have := b1 e h
      exact ⟨Or.inr (Or.inl h), by omega⟩
  have recR : ∀ P ∈ ncpSetI (l + 1) p ×ˢ ncpSetI (p + 1) r,
      (Fp l p P).filter (fun e => p < e.1) = P.2 := by
    intro P hP
    obtain ⟨hP1, hP2⟩ := mem_product.1 hP
    have b1 := bounds (mem_ncpSetI.1 hP1)
    have b2 := bounds (mem_ncpSetI.1 hP2)
    ext e
    simp only [Fp, mem_filter, mem_insert, mem_union]
    constructor
    · rintro ⟨rfl | h | h, h'⟩
      · exfalso; simp only at h'; omega
      · have := b1 e h; omega
      · exact h
    · intro h
      have := b2 e h
      exact ⟨Or.inr (Or.inr h), by omega⟩
  intro P hP Q hQ hPQ
  have hP' : P ∈ ncpSetI (l + 1) p ×ˢ ncpSetI (p + 1) r := hP
  have hQ' : Q ∈ ncpSetI (l + 1) p ×ˢ ncpSetI (p + 1) r := hQ
  refine Prod.ext ?_ ?_
  · rw [← recL P hP', ← recL Q hQ', hPQ]
  · rw [← recR P hP', ← recR Q hQ', hPQ]

lemma card_ncpSetI_succ {l r : ℕ} (hlr : l < r) :
    (ncpSetI l r).card =
      ∑ p ∈ Finset.Ico (l + 1) r, (ncpSetI (l + 1) p).card * (ncpSetI (p + 1) r).card := by
  classical
  have heq : ncpSetI l r = (Finset.Ico (l + 1) r).biUnion
      (fun p => (ncpSetI (l + 1) p ×ˢ ncpSetI (p + 1) r).image (Fp l p)) := by
    ext A
    rw [mem_biUnion]
    constructor
    · intro hA
      rw [mem_ncpSetI] at hA
      obtain ⟨p, hlp, hpr, hp⟩ := exists_arc hA hlr
      refine ⟨p, mem_Ico.2 ⟨hlp, hpr⟩, mem_image.2 ⟨(A.filter (fun e => e.2 < p),
        A.filter (fun e => p < e.1)), mem_product.2 ⟨mem_ncpSetI.2 (restrict_left hA hp),
        mem_ncpSetI.2 (restrict_right hA hp)⟩, ?_⟩⟩
      show insert (l, p) (A.filter (fun e => e.2 < p) ∪ A.filter (fun e => p < e.1)) = A
      ext e
      simp only [mem_insert, mem_union, mem_filter]
      constructor
      · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩)
        · exact hp
        · exact h
        · exact h
      · intro he
        rcases split hA hp e he with h | ⟨h1, h2⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨he, h2⟩)
        · exact Or.inr (Or.inr ⟨he, h⟩)
    · rintro ⟨p, hp, hA⟩
      rw [mem_Ico] at hp
      obtain ⟨⟨A1, A2⟩, hP, rfl⟩ := mem_image.1 hA
      obtain ⟨hP1, hP2⟩ := mem_product.1 hP
      exact mem_ncpSetI.2 (glue (by omega) hp.2 (mem_ncpSetI.1 hP1) (mem_ncpSetI.1 hP2))
  rw [heq, card_biUnion]
  · refine sum_congr rfl fun p hp => ?_
    rw [card_image_of_injOn (fp_injOn (by rw [mem_Ico] at hp; omega)), card_product]
  · intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro A hAp hAq
    -- the unique arc starting at `l` determines `p`
    have key : ∀ p' ∈ Finset.Ico (l + 1) r, ∀ q',
        A ∈ (ncpSetI (l + 1) p' ×ˢ ncpSetI (p' + 1) r).image (Fp l p') → (l, q') ∈ A → q' = p' := by
      intro p' hp' q' hA hq'
      rw [mem_Ico] at hp'
      obtain ⟨⟨A1, A2⟩, hP, rfl⟩ := mem_image.1 hA
      obtain ⟨hP1, hP2⟩ := mem_product.1 hP
      have b1 := bounds (mem_ncpSetI.1 hP1)
      have b2 := bounds (mem_ncpSetI.1 hP2)
      rcases mem_insert.1 hq' with h | h
      · exact (Prod.mk.inj h).2
      · rcases mem_union.1 h with h | h
        · have := b1 _ h; simp only at this; omega
        · have := b2 _ h; simp only at this; omega
    have hpA : (l, p) ∈ A := by
      obtain ⟨⟨A1, A2⟩, hP, rfl⟩ := mem_image.1 hAp
      exact mem_insert_self _ _
    exact hpq (key q hq p hAq hpA)

/-- The empty interval has exactly the empty pairing. -/
lemma ncpSetI_self (l : ℕ) : ncpSetI l l = {∅} := by
  ext A
  rw [mem_ncpSetI, mem_singleton]
  constructor
  · intro h
    by_contra hne
    obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 hne
    have := bounds h e he
    omega
  · rintro rfl
    refine ⟨by simp, fun x hx => ?_, by simp⟩
    simp at hx

lemma sum_even_aux (g : ℕ → ℕ) (hg : ∀ k, k % 2 = 1 → g k = 0) :
    ∀ q, ∑ k ∈ range (2 * q + 1), g k = ∑ i ∈ range (q + 1), g (2 * i) := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ _ (q + 1), hg (2 * q + 1) (by omega)]
    have : 2 * q + 1 + 1 = 2 * (q + 1) := by ring
    rw [this]
    simp

/-- Auxiliary Catalan-type function. -/
def cf (n : ℕ) : ℕ := if n % 2 = 0 then catalan (n / 2) else 0

lemma cf_succ (m : ℕ) : cf (m + 1) = ∑ k ∈ range m, cf k * cf (m - 1 - k) := by
  rcases Nat.even_or_odd' m with ⟨q, hq | hq⟩
  · -- m = 2q : both sides zero
    subst hq
    have : cf (2 * q + 1) = 0 := by simp [cf]
    rw [this]
    symm
    refine sum_eq_zero fun k hk => ?_
    rw [mem_range] at hk
    by_cases hk2 : k % 2 = 0
    · have : cf (2 * q - 1 - k) = 0 := by simp only [cf]; rw [if_neg (by omega)]
      rw [this, mul_zero]
    · have : cf k = 0 := by simp only [cf]; rw [if_neg hk2]
      rw [this, zero_mul]
  · subst hq
    have h1 : cf (2 * q + 1 + 1) = catalan (q + 1) := by
      simp only [cf]
      rw [if_pos (by omega), show (2 * q + 1 + 1) / 2 = q + 1 by omega]
    rw [h1, catalan_succ' q, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => catalan x * catalan y) q]
    have := sum_even_aux (fun k => cf k * cf (2 * q - k)) (fun k hk => by
      simp only [cf]; rw [if_neg (by omega), zero_mul]) q
    have e1 : ∑ k ∈ range (2 * q + 1), cf k * cf (2 * q + 1 - 1 - k)
        = ∑ k ∈ range (2 * q + 1), cf k * cf (2 * q - k) := by
      refine sum_congr rfl fun k _ => ?_
      rw [show 2 * q + 1 - 1 - k = 2 * q - k by omega]
    rw [e1, this]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simp only [cf]
    rw [if_pos (by omega), if_pos (by omega), show 2 * i / 2 = i by omega,
      show (2 * q - 2 * i) / 2 = q - i by omega]

/-- Core count for intervals. -/
lemma card_ncpSetI_add (n : ℕ) : ∀ l, (ncpSetI l (l + n)).card = cf n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l
    rcases n with _ | m
    · simp [ncpSetI_self, cf]
    · rw [card_ncpSetI_succ (by omega), sum_Ico_eq_sum_range,
        show l + (m + 1) - (l + 1) = m by omega, cf_succ]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      have e1 := ih k (by omega) (l + 1)
      have e2 := ih (m - 1 - k) (by omega) (l + 1 + k + 1)
      rw [show l + 1 + k + 1 + (m - 1 - k) = l + (m + 1) by omega] at e2
      rw [e1, e2]

/-- The number of noncrossing perfect pairings of `n` consecutive points is the Catalan number
`catalan (n / 2)` when `n` is even and `0` when `n` is odd. -/
theorem ncpCount_eq (a n : ℕ) :
    ncpCount a n = if Even n then catalan (n / 2) else 0 := by
  have := card_ncpSetI_add n a
  unfold ncpCount ncpSet
  rw [this]
  simp only [cf, Nat.even_iff]

/-- The number of noncrossing perfect pairings of `2q` points is `catalan q`. -/
theorem ncpCount_two_mul (q : ℕ) : ncpCount 0 (2 * q) = catalan q := by
  rw [ncpCount_eq, if_pos (even_two_mul q)]
  congr 1
  omega

end EllipsoidFitting.Roadmap.NoncrossingPairing
