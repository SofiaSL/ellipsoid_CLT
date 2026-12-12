import proof.geometric.word

/-!
# Generic geometric word bound: the decoding code of a pattern

Visiting occurrences in order, the class of a non-new occurrence is chosen in a candidate list
computed from the classes already visited: for an edge step, the classes adjacent to the parent
class in earlier blocks and not yet used in the current block; for a skip, all earlier classes.
The code of a pattern records the position of each class in its list. Letters and code determine
the pattern, and if its edge classes repeat, each position has at most `choiceBound` values; for
an `edgeSmall` step this is the number of neighbors of the parent not visited before it.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GeometricWord
open OriginalEstimatesProof

variable {k : ℕ} {τ : Fin k → BipartiteShape}

theorem exists_first (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i)) (x : Occ τ) :
    ∃ y, Same p y x ∧ ¬Old p T y := by
  obtain ⟨y, hy, hmin⟩ := (before_wf T).has_min {y | Same p y x} ⟨x, same_refl p x⟩
  have hy' : Same p y x := hy
  refine ⟨y, hy', ?_⟩
  rintro ⟨z, hzy, hzy'⟩
  exact hmin z (show z ∈ {y | Same p y x} from same_trans p hzy' hy') hzy

/-- The first occurrence of the class of `x`. -/
noncomputable def first (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i)) (x : Occ τ) :
    Occ τ :=
  Classical.choose (exists_first p T x)

theorem first_same (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i)) (x : Occ τ) :
    Same p (first p T x) x :=
  (Classical.choose_spec (exists_first p T x)).1

theorem first_not_old (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i)) (x : Occ τ) :
    ¬Old p T (first p T x) :=
  (Classical.choose_spec (exists_first p T x)).2

theorem eq_first_of_not_old (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i))
    {x y : Occ τ} (hy : Same p y x) (hny : ¬Old p T y) : y = first p T x := by
  have h1 := first_same p T x
  have h2 := first_not_old p T x
  rcases before_trichotomy T y (first p T x) with h | h | h
  · exact absurd ⟨y, h, same_trans p hy (same_symm p h1)⟩ h2
  · exact h
  · exact absurd ⟨first p T x, h, same_trans p h1 (same_symm p hy)⟩ hny

theorem before_first_of_old (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i))
    {x : Occ τ} (hx : Old p T x) : Before T (first p T x) x := by
  rcases before_trichotomy T (first p T x) x with h | h | h
  · exact h
  · exfalso
    apply first_not_old p T x
    rw [h]
    exact hx
  · exact absurd ⟨x, h, same_symm p (first_same p T x)⟩ (first_not_old p T x)

/-- The candidate classes (as first occurrences) for the class of `x`. -/
noncomputable def candidates (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i))
    (x : Occ τ) : Finset (Occ τ) :=
  if letter p T x = .skip then
    Finset.univ.filter (fun y => Before T y x ∧ ¬Old p T y)
  else
    Finset.univ.filter (fun y => Before T y x ∧ ¬Old p T y ∧
      (∃ j : Fin k, j < x.1 ∧ ∃ a b : (τ j).Vertex, (τ j).Adjacent a b ∧
        Same p ⟨j, a⟩ (parentOcc T x) ∧ Same p ⟨j, b⟩ y) ∧
      ¬∃ w : Occ τ, w.1 = x.1 ∧ Before T w x ∧ Same p w y)

/-- The position of the class of `x` in its candidate list (zero for new occurrences). -/
noncomputable def code (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i)) (x : Occ τ) : ℕ :=
  if letter p T x = .new then 0
  else ((candidates p T x).filter (fun y => Before T y (first p T x))).card

/-- The number of admissible values of the code at `x`, given the letters. -/
noncomputable def choiceBound (T : ∀ i, Traversal (τ i)) (Δ : ℕ) (ℓ : Occ τ → Letter)
    (x : Occ τ) : ℕ :=
  match ℓ x with
  | .new => 1
  | .edgeSmall => (T x.1).laterFrom x.2
  | .edgeBig => Δ * k
  | .skip => Fintype.card (Occ τ)

theorem first_mem_candidates {p : TraceOverlapPattern τ} (T : ∀ i, Traversal (τ i))
    {x : Occ τ} (hx : letter p T x ≠ .new) : first p T x ∈ candidates p T x := by
  have hold : Old p T x := by
    by_contra h
    exact hx ((letter_eq_new_iff p T).mpr h)
  have hfb := before_first_of_old p T hold
  have hfn := first_not_old p T x
  unfold candidates
  split_ifs with hskip
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfb, hfn⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfb, hfn, ?_, ?_⟩
    · obtain ⟨-, -, j, hj, a, b, hab, ha, hb⟩ :=
        edgeSeen_of_letter p T (Letter.eq_edgeSmall_or_eq_edgeBig hx hskip)
      exact ⟨j, hj, a, b, hab, ha, same_trans p hb (same_symm p (first_same p T x))⟩
    · rintro ⟨w, hw1, hw2, hw3⟩
      have hwx : w = x := eq_of_same_of_fst_eq p (same_trans p hw3 (first_same p T x)) hw1
      rw [hwx] at hw2
      exact before_irrefl T x hw2

/-- In a pattern with repeated edge classes, at an `edgeSmall` step `x`, below the second
occurrence of a class without middle occurrences, there are at most as many candidates as
neighbors of the parent not visited before `x`. -/
theorem card_candidates_edgeSmall_le {p : TraceOverlapPattern τ} (hp : EdgeRepeats p)
    (T : ∀ i, Traversal (τ i)) {x : Occ τ} (hx : letter p T x = .edgeSmall) :
    (candidates p T x).card ≤ (T x.1).laterFrom x.2 := by
  obtain ⟨i, v⟩ := x
  show (candidates p T ⟨i, v⟩).card ≤ (T i).laterFrom v
  have hns : letter p T ⟨i, v⟩ ≠ .skip := by
    rw [hx]
    intro h
    cases h
  -- the class of the parent has no middle occurrence, hence at most two occurrences
  have hnB : ¬Big p (parentOcc T ⟨i, v⟩) := fun hB => by
    simpa [hx] using (letter_eq_edgeBig_iff (Or.inl hx)).mpr hB
  have hcls := card_class_le_two_of_not_middle p (parentOcc T ⟨i, v⟩)
    (fun y hy hm => hnB ⟨y, hy, hm⟩)
  have hmem : ∀ y ∈ candidates p T ⟨i, v⟩, Before T y ⟨i, v⟩ ∧ ¬Old p T y ∧
      (∃ j : Fin k, j < i ∧ ∃ a b : (τ j).Vertex, (τ j).Adjacent a b ∧
        Same p ⟨j, a⟩ (parentOcc T ⟨i, v⟩) ∧ Same p ⟨j, b⟩ y) ∧
      ¬∃ w : Occ τ, w.1 = i ∧ Before T w ⟨i, v⟩ ∧ Same p w y := by
    intro y hy
    rw [candidates, ite_eq_right hns, Finset.mem_filter] at hy
    exact hy.2
  -- each candidate is the class of a neighbor of the parent not visited before `x`
  have key : ∀ y ∈ candidates p T ⟨i, v⟩, ∃ b' : (τ i).Vertex,
      ((τ i).Adjacent ((T i).parent v) b' ∧ (T i).rank v ≤ (T i).rank b') ∧
        Same p ⟨i, b'⟩ y := by
    intro y hy
    obtain ⟨-, -, ⟨j, hj, a, b, hadj, ha, hb⟩, hnw⟩ := hmem y hy
    obtain ⟨j'', hj'', a'', b'', hadj'', ha'', hb''⟩ := hp j a b hadj
    -- the repeated copy of the edge starts at the parent itself
    have hu : (⟨j'', a''⟩ : Occ τ) = ⟨i, (T i).parent v⟩ := by
      by_contra hne
      have hja : (⟨j, a⟩ : Occ τ) ≠ ⟨i, (T i).parent v⟩ := fun h =>
        (ne_of_lt hj) (congrArg Sigma.fst h)
      have hjj : (⟨j'', a''⟩ : Occ τ) ≠ ⟨j, a⟩ := fun h => hj'' (congrArg Sigma.fst h)
      exact absurd hcls (not_le.mpr (Finset.two_lt_card_iff.mpr
        ⟨⟨j'', a''⟩, ⟨j, a⟩, ⟨i, (T i).parent v⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, same_trans p ha'' ha⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, same_refl p _⟩, hjj, hne, hja⟩))
    obtain ⟨b', hadj', hbb'⟩ : ∃ b' : (τ i).Vertex,
        (τ i).Adjacent ((T i).parent v) b' ∧ (⟨j'', b''⟩ : Occ τ) = ⟨i, b'⟩ := by
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp hu
      obtain rfl := eq_of_heq h2
      exact ⟨b'', hadj'', rfl⟩
    rw [hbb'] at hb''
    have hby : Same p ⟨i, b'⟩ y := same_trans p hb'' hb
    refine ⟨b', ⟨hadj', ?_⟩, hby⟩
    by_contra hlt
    exact hnw ⟨⟨i, b'⟩, rfl, (before_iff_rank_lt T i b' v).mpr (not_le.mp hlt), hby⟩
  -- distinct candidates are first occurrences of distinct classes
  have : Nonempty (τ i).Vertex := ⟨v⟩
  choose! f hfS hfy using key
  unfold Traversal.laterFrom
  refine Finset.card_le_card_of_injOn f (fun y hy => Finset.mem_coe.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfS y (Finset.mem_coe.mp hy)⟩)) ?_
  intro y₁ hy₁ y₂ hy₂ hf
  have h1 := hfy y₁ (Finset.mem_coe.mp hy₁)
  have h2 := hfy y₂ (Finset.mem_coe.mp hy₂)
  rw [hf] at h1
  have h12 : Same p y₁ y₂ := same_trans p (same_symm p h1) h2
  exact (eq_first_of_not_old p T h12 (hmem y₁ (Finset.mem_coe.mp hy₁)).2.1).trans
    (eq_first_of_not_old p T (same_refl p y₂) (hmem y₂ (Finset.mem_coe.mp hy₂)).2.1).symm

/-- In a fixed block, the occurrences adjacent to an occurrence of a given class number at most
`Δ`: the class has at most one occurrence in the block. -/
private theorem card_filter_exists_adjacent_same_le (p : TraceOverlapPattern τ) {Δ : ℕ}
    (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) (j : Fin k) (u : Occ τ) :
    (Finset.univ.filter (fun b : (τ j).Vertex =>
      ∃ a : (τ j).Vertex, (τ j).Adjacent a b ∧ Same p ⟨j, a⟩ u)).card ≤ Δ := by
  rcases (Finset.univ.filter (fun b : (τ j).Vertex =>
      ∃ a : (τ j).Vertex, (τ j).Adjacent a b ∧ Same p ⟨j, a⟩ u)).eq_empty_or_nonempty with
    h | ⟨b₀, hb₀⟩
  · rw [h, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨a₀, -, ha₀⟩ := (Finset.mem_filter.mp hb₀).2
    calc _ ≤ activeDegree (τ j) a₀ := by
          unfold activeDegree
          apply Finset.card_le_card
          intro b hb
          obtain ⟨a, hab, ha⟩ := (Finset.mem_filter.mp hb).2
          have hsig : (⟨j, a⟩ : Occ τ) = ⟨j, a₀⟩ :=
            eq_of_same_of_fst_eq p (same_trans p ha (same_symm p ha₀)) rfl
          have haa : a = a₀ := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
          rw [haa] at hab
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      _ ≤ Δ := hdeg j a₀

/-- At an `edgeBig` step, below a class with a middle occurrence, there are at most `Δ·k`
candidates. -/
theorem card_candidates_edgeBig_le (p : TraceOverlapPattern τ) (T : ∀ i, Traversal (τ i))
    {Δ : ℕ} (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) {x : Occ τ}
    (hx : letter p T x = .edgeBig) : (candidates p T x).card ≤ Δ * k := by
  have hskip : letter p T x ≠ .skip := by
    rw [hx]
    exact fun h => Letter.noConfusion h
  let t : ∀ j : Fin k, Finset (τ j).Vertex := fun j =>
    Finset.univ.filter (fun b : (τ j).Vertex =>
      ∃ a : (τ j).Vertex, (τ j).Adjacent a b ∧ Same p ⟨j, a⟩ (parentOcc T x))
  have hsub : candidates p T x ⊆ (Finset.univ.sigma t).image (first p T) := by
    intro y hy
    unfold candidates at hy
    rw [ite_eq_right hskip] at hy
    obtain ⟨-, -, hny, ⟨j, -, a, b, hab, ha, hb⟩, -⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_image.mpr ⟨⟨j, b⟩, ?_, ?_⟩
    · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ b, a, hab, ha⟩⟩
    · exact (eq_first_of_not_old p T (same_symm p hb) hny).symm
  have hN : (Finset.univ.sigma t).card ≤ Δ * k := by
    rw [Finset.card_sigma]
    calc ∑ j, (t j).card ≤ ∑ _j : Fin k, Δ :=
          Finset.sum_le_sum fun j _ => card_filter_exists_adjacent_same_le p hdeg j (parentOcc T x)
      _ = Δ * k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  calc (candidates p T x).card ≤ ((Finset.univ.sigma t).image (first p T)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.sigma t).card := Finset.card_image_le
    _ ≤ Δ * k := hN

theorem code_lt_choiceBound {p : TraceOverlapPattern τ} (hp : EdgeRepeats p)
    (T : ∀ i, Traversal (τ i)) {Δ : ℕ} (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ)
    (x : Occ τ) : code p T x < choiceBound T Δ (letter p T) x := by
  by_cases hnew : letter p T x = .new
  · have h1 : code p T x = 0 := by
      unfold code
      rw [ite_eq_left hnew]
    have h2 : choiceBound T Δ (letter p T) x = 1 := by
      unfold choiceBound
      rw [hnew]
    rw [h1, h2]
    exact Nat.zero_lt_one
  · have hlt : code p T x < (candidates p T x).card := by
      unfold code
      rw [ite_eq_right hnew]
      apply Finset.card_lt_card
      exact Finset.filter_ssubset.mpr
        ⟨first p T x, first_mem_candidates T hnew, before_irrefl T (first p T x)⟩
    have hle : (candidates p T x).card ≤ choiceBound T Δ (letter p T) x := by
      unfold choiceBound
      split
      · next h => exact absurd h hnew
      · next h => exact card_candidates_edgeSmall_le hp T h
      · next h => exact card_candidates_edgeBig_le p T hdeg h
      · exact Finset.card_le_univ _
    exact lt_of_lt_of_le hlt hle

/-- The candidate list of an old occurrence only depends on the classes before it. -/
private theorem candidates_eq_of_same_iff_before {p p' : TraceOverlapPattern τ}
    (T : ∀ i, Traversal (τ i)) (hℓ : letter p T = letter p' T) {z : Occ τ}
    (hnew : letter p T z ≠ .new)
    (hpre : ∀ x y, Before T x z → Before T y z → (Same p x y ↔ Same p' x y)) :
    candidates p T z = candidates p' T z := by
  have hold : ∀ y, Before T y z → (Old p T y ↔ Old p' T y) := by
    intro y hy
    constructor
    · rintro ⟨w, hw, hs⟩
      exact ⟨w, hw, (hpre w y (before_trans T hw hy) hy).1 hs⟩
    · rintro ⟨w, hw, hs⟩
      exact ⟨w, hw, (hpre w y (before_trans T hw hy) hy).2 hs⟩
  have hjb : ∀ (j : Fin k) (a : (τ j).Vertex), j < z.1 → Before T ⟨j, a⟩ z :=
    fun j a hj => before_of_fst_lt T (x := ⟨j, a⟩) (y := z) hj
  unfold candidates
  rw [← hℓ]
  split_ifs with hs
  · apply Finset.filter_congr
    intro y _
    exact and_congr_right fun hy => not_congr (hold y hy)
  · have hnr : NonRoot T z :=
      (edgeSeen_of_letter p T (Letter.eq_edgeSmall_or_eq_edgeBig hnew hs)).1
    have hpar : Before T (parentOcc T z) z := before_parentOcc T hnr
    apply Finset.filter_congr
    intro y _
    refine and_congr_right fun hy => and_congr (not_congr (hold y hy)) (and_congr ?_ ?_)
    · exact exists_congr fun j => and_congr_right fun hj => exists_congr fun a =>
        exists_congr fun b => and_congr_right fun _ =>
          and_congr (hpre _ _ (hjb j a hj) hpar) (hpre _ _ (hjb j b hj) hy)
    · exact not_congr (exists_congr fun w => and_congr_right fun _ =>
        and_congr_right fun hw => hpre w y hw hy)

/-- In a finite set, an element is determined by the number of elements visited before it. -/
private theorem eq_of_card_filter_before_eq (T : ∀ i, Traversal (τ i)) {s : Finset (Occ τ)}
    {a b : Occ τ} (ha : a ∈ s) (hb : b ∈ s)
    (h : (s.filter (fun y => Before T y a)).card = (s.filter (fun y => Before T y b)).card) :
    a = b := by
  have key : ∀ u v : Occ τ, u ∈ s → Before T u v →
      (s.filter (fun y => Before T y u)).card < (s.filter (fun y => Before T y v)).card := by
    intro u v hu huv
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, Finset.mem_filter.2 ⟨hu, huv⟩,
        fun h' => before_irrefl T u (Finset.mem_filter.1 h').2⟩
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, before_trans T hy.2 huv⟩
  rcases before_trichotomy T a b with hab | hab | hba
  · have := key a b ha hab
    omega
  · exact hab
  · have := key b a hb hba
    omega

/-- Given agreement of the two patterns before `z`, letters and code determine which earlier
occurrences carry the class of `z`. -/
private theorem same_iff_of_same_iff_before {p p' : TraceOverlapPattern τ}
    (T : ∀ i, Traversal (τ i)) (hℓ : letter p T = letter p' T)
    (hc : ∀ x, code p T x = code p' T x) {z : Occ τ}
    (hpre : ∀ x y, Before T x z → Before T y z → (Same p x y ↔ Same p' x y))
    {y : Occ τ} (hy : Before T y z) : Same p z y ↔ Same p' z y := by
  have hlz : letter p T z = letter p' T z := congrFun hℓ z
  by_cases hnew : letter p T z = .new
  · -- `z` is new in both patterns
    have hn := (letter_eq_new_iff p T).1 hnew
    have hn' := (letter_eq_new_iff p' T).1 (hlz.symm.trans hnew)
    exact ⟨fun h => (hn ⟨y, hy, same_symm p h⟩).elim,
      fun h => (hn' ⟨y, hy, same_symm p' h⟩).elim⟩
  · -- the first occurrence of the class of `z` is the same in both patterns
    have hnew' : letter p' T z ≠ .new := fun h => hnew (hlz.trans h)
    have hold : Old p T z := by
      by_contra h
      exact hnew ((letter_eq_new_iff p T).2 h)
    have hcand := candidates_eq_of_same_iff_before T hℓ hnew hpre
    have hcode := hc z
    unfold code at hcode
    rw [ite_eq_right hnew, ite_eq_right hnew', ← hcand] at hcode
    have hmem' : first p' T z ∈ candidates p T z := by
      rw [hcand]
      exact first_mem_candidates T hnew'
    have hfirst : first p T z = first p' T z :=
      eq_of_card_filter_before_eq T (first_mem_candidates T hnew) hmem' hcode
    have hr := before_first_of_old p T hold
    have hpr := first_same p T z
    have hp'r : Same p' (first p T z) z := hfirst ▸ first_same p' T z
    exact ⟨fun h => same_trans p' (same_symm p' hp'r) ((hpre _ y hr hy).1 (same_trans p hpr h)),
      fun h => same_trans p (same_symm p hpr) ((hpre _ y hr hy).2 (same_trans p' hp'r h))⟩

/-- Letters and code determine the pattern. -/
theorem eq_of_letter_eq_of_code_eq {p p' : TraceOverlapPattern τ}
    (T : ∀ i, Traversal (τ i)) (hℓ : letter p T = letter p' T)
    (hc : ∀ x, code p T x = code p' T x) : p = p' := by
  have main : ∀ z : Occ τ, ∀ x y : Occ τ, (x = z ∨ Before T x z) → (y = z ∨ Before T y z) →
      (Same p x y ↔ Same p' x y) := by
    intro z
    refine (before_wf T).induction (C := fun z => ∀ x y : Occ τ, (x = z ∨ Before T x z) →
      (y = z ∨ Before T y z) → (Same p x y ↔ Same p' x y)) z ?_
    intro z ih
    have hpre : ∀ x y, Before T x z → Before T y z → (Same p x y ↔ Same p' x y) := by
      intro x y hx hy
      rcases before_trichotomy T x y with hxy | hxy | hyx
      · exact ih y hy x y (Or.inr hxy) (Or.inl rfl)
      · subst hxy
        exact ih x hx x x (Or.inl rfl) (Or.inl rfl)
      · exact ih x hx x y (Or.inl rfl) (Or.inr hyx)
    have key : ∀ y, Before T y z → (Same p z y ↔ Same p' z y) := fun y hy =>
      same_iff_of_same_iff_before T hℓ hc hpre hy
    intro x y hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · subst hx
      subst hy
      exact iff_of_true (same_refl p _) (same_refl p' _)
    · subst hx
      exact key y hy
    · subst hy
      exact ⟨fun h => same_symm p' ((key x hx).1 (same_symm p h)),
        fun h => same_symm p ((key x hx).2 (same_symm p' h))⟩
    · exact hpre x y hx hy
  apply pattern_eq_of_same_iff
  intro x y
  rcases before_trichotomy T x y with hxy | hxy | hyx
  · exact main y x y (Or.inr hxy) (Or.inl rfl)
  · subst hxy
    exact main x x x (Or.inl rfl) (Or.inl rfl)
  · exact main x x y (Or.inl rfl) (Or.inr hyx)

/-- The patterns with repeated edge classes and given letters number at most the product of the
choice bounds. -/
theorem card_letter_fiber_le (T : ∀ i, Traversal (τ i)) {Δ : ℕ}
    (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) (ℓ : Occ τ → Letter) :
    (Finset.univ.filter (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ letter p T = ℓ)).card ≤
      ∏ x, choiceBound T Δ ℓ x := by
  calc (Finset.univ.filter (fun p : TraceOverlapPattern τ =>
          EdgeRepeats p ∧ letter p T = ℓ)).card
      ≤ (Fintype.piFinset (fun x : Occ τ => Finset.range (choiceBound T Δ ℓ x))).card := by
        apply Finset.card_le_card_of_injOn (fun p x => code p T x)
        · intro p hp
          obtain ⟨hrep, hlet⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
          refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun x => Finset.mem_range.2 ?_)
          have h := code_lt_choiceBound hrep T hdeg x
          rw [hlet] at h
          exact h
        · intro p hp p' hp' hpp'
          obtain ⟨_, hlet⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
          obtain ⟨_, hlet'⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hp')).2
          exact eq_of_letter_eq_of_code_eq T (hlet.trans hlet'.symm) (fun x => congrFun hpp' x)
    _ = ∏ x, choiceBound T Δ ℓ x := by
        rw [Fintype.card_piFinset]
        simp only [Finset.card_range]

end EllipsoidFitting.Graph.GeometricWord
