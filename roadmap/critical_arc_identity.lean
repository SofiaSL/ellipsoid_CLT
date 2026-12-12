import roadmap.critical_copy_rotation

/-!
# The arc identity for minimum-deficit survivors

In a saturated encoded overlap, count over a prefix of `m` blocks the square classes and the
circle classes whose first appearance lies in the prefix, and those whose last appearance
does. With `R` the total cost of the prefix and `M` its number of middle steps,

`2·#first squares + 2·#last squares + #first circles + #last circles + M = 4·R + 1`

(`saturated_prefix_identity`). Every occurrence is exactly one of a first appearance, a last
appearance, or a middle appearance of its class; first and last appearances are in bijection
with classes; and saturation fixes the middle weight of every block.

The file has these parts:

- `Counting`: the occurrence trichotomy and the class bijections, for any block-injective
  relation on block-indexed occurrences;
- `Prefix`: the prefix identity;
- `Arcs`: through rotation, the same identity for every arc of whole copies of a
  minimum-deficit survivor, with first and last appearance replaced by the label-free counts of
  classes meeting the arc and classes contained in it (`minimum_arc_identity`).
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof

/-! ## Counting -/

section Counting
variable {k : ℕ} {n : Fin k → ℕ} (r : Setoid (Σ i, Fin (n i)))

/-- Each occurrence is a first, a last, or a middle appearance of its class, exactly one. -/
theorem block_occurrence_split
    (hrep : ∀ a : Σ i, Fin (n i), ∃ b, b.1 ≠ a.1 ∧ r.r a b) (i : Fin k) :
    n i = (Finset.univ.filter fun b : Fin (n i) =>
        firstAppearance r Sigma.fst (Quotient.mk r ⟨i, b⟩) = i).card +
      (Finset.univ.filter fun b : Fin (n i) =>
        lastAppearance r Sigma.fst (Quotient.mk r ⟨i, b⟩) = i).card +
      (Finset.univ.filter fun b : Fin (n i) =>
        firstAppearance r Sigma.fst (Quotient.mk r ⟨i, b⟩) < i ∧
          i < lastAppearance r Sigma.fst (Quotient.mk r ⟨i, b⟩)).card := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hone : ∀ b : Fin (n i),
      ((if firstAppearance r Sigma.fst (Quotient.mk r ⟨i, b⟩) = i then 1 else 0) +
        (if lastAppearance r Sigma.fst (Quotient.mk r ⟨i, b⟩) = i then 1 else 0) +
        (if firstAppearance r Sigma.fst (Quotient.mk r ⟨i, b⟩) < i ∧
          i < lastAppearance r Sigma.fst (Quotient.mk r ⟨i, b⟩) then 1 else 0) : ℕ) = 1 := by
    intro b
    have hf : firstAppearance r Sigma.fst (Quotient.mk r ⟨i, b⟩) ≤ i :=
      firstAppearance_le r Sigma.fst (⟨i, b⟩ : Σ i, Fin (n i))
    have hl : i ≤ lastAppearance r Sigma.fst (Quotient.mk r ⟨i, b⟩) :=
      le_lastAppearance r Sigma.fst (⟨i, b⟩ : Σ i, Fin (n i))
    have hlt := firstAppearance_lt_lastAppearance r Sigma.fst hrep (Quotient.mk r ⟨i, b⟩)
    rw [Fin.le_iff_val_le_val] at hf hl
    rw [Fin.lt_def] at hlt
    simp only [Fin.ext_iff, Fin.lt_def]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun b _ => hone b)]
  simp

/-- Occurrences at the first appearance of their class are in bijection with the classes
first appearing in that block. -/
theorem first_occurrences_card (hinj : ∀ i (b c : Fin (n i)), r.r ⟨i, b⟩ ⟨i, c⟩ → b = c)
    (i : Fin k) :
    (Finset.univ.filter fun b : Fin (n i) =>
        firstAppearance r Sigma.fst (Quotient.mk r ⟨i, b⟩) = i).card =
      (Finset.univ.filter fun x : Quotient r => firstAppearance r Sigma.fst x = i).card := by
  apply Finset.card_bij (fun b _ => Quotient.mk r ⟨i, b⟩)
  · intro b hb
    simpa using hb
  · intro b _ c _ h
    exact hinj i b c (Quotient.exact h)
  · intro x hx
    have hx' : firstAppearance r Sigma.fst x = i := by simpa using hx
    have hmem := Finset.min'_mem (appearanceBlocks r Sigma.fst x)
      (appearanceBlocks_nonempty r Sigma.fst x)
    obtain ⟨a, ha, hax⟩ := (Finset.mem_filter.mp hmem).2
    change a.1 = firstAppearance r Sigma.fst x at ha
    rcases a with ⟨j, b⟩
    change j = _ at ha
    rw [hx'] at ha
    subst ha
    exact ⟨b, by simp [hax, hx'], hax⟩

theorem last_occurrences_card (hinj : ∀ i (b c : Fin (n i)), r.r ⟨i, b⟩ ⟨i, c⟩ → b = c)
    (i : Fin k) :
    (Finset.univ.filter fun b : Fin (n i) =>
        lastAppearance r Sigma.fst (Quotient.mk r ⟨i, b⟩) = i).card =
      (Finset.univ.filter fun x : Quotient r => lastAppearance r Sigma.fst x = i).card := by
  apply Finset.card_bij (fun b _ => Quotient.mk r ⟨i, b⟩)
  · intro b hb
    simpa using hb
  · intro b _ c _ h
    exact hinj i b c (Quotient.exact h)
  · intro x hx
    have hx' : lastAppearance r Sigma.fst x = i := by simpa using hx
    have hmem := Finset.max'_mem (appearanceBlocks r Sigma.fst x)
      (appearanceBlocks_nonempty r Sigma.fst x)
    obtain ⟨a, ha, hax⟩ := (Finset.mem_filter.mp hmem).2
    change a.1 = lastAppearance r Sigma.fst x at ha
    rcases a with ⟨j, b⟩
    change j = _ at ha
    rw [hx'] at ha
    subst ha
    exact ⟨b, by simp [hax, hx'], hax⟩

/-- Summing the first-appearance counts over a set of blocks counts the classes first
appearing there. -/
theorem sum_first_classes (S : Finset (Fin k)) :
    (∑ i ∈ S, (Finset.univ.filter fun x : Quotient r => firstAppearance r Sigma.fst x = i).card) =
      (Finset.univ.filter fun x : Quotient r => firstAppearance r Sigma.fst x ∈ S).card := by
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => firstAppearance r Sigma.fst x)
    (s := Finset.univ.filter fun x : Quotient r => firstAppearance r Sigma.fst x ∈ S)
    (t := S) (fun x hx => (Finset.mem_filter.mp hx).2)]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨h ▸ hi, h⟩

theorem sum_last_classes (S : Finset (Fin k)) :
    (∑ i ∈ S, (Finset.univ.filter fun x : Quotient r => lastAppearance r Sigma.fst x = i).card) =
      (Finset.univ.filter fun x : Quotient r => lastAppearance r Sigma.fst x ∈ S).card := by
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => lastAppearance r Sigma.fst x)
    (s := Finset.univ.filter fun x : Quotient r => lastAppearance r Sigma.fst x ∈ S)
    (t := S) (fun x hx => (Finset.mem_filter.mp hx).2)]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨h ▸ hi, h⟩

theorem firstAppearance_lt_iff (x : Quotient r) (m : ℕ) :
    (firstAppearance r Sigma.fst x).val < m ↔ ∃ a, Quotient.mk r a = x ∧ a.1.val < m := by
  constructor
  · intro h
    have hmem := Finset.min'_mem (appearanceBlocks r Sigma.fst x)
      (appearanceBlocks_nonempty r Sigma.fst x)
    obtain ⟨a, ha, hax⟩ := (Finset.mem_filter.mp hmem).2
    refine ⟨a, hax, ?_⟩
    change a.1 = firstAppearance r Sigma.fst x at ha
    rw [ha]; exact h
  · rintro ⟨a, rfl, ha⟩
    exact lt_of_le_of_lt (firstAppearance_le r Sigma.fst a) ha

theorem lastAppearance_lt_iff (x : Quotient r) (m : ℕ) :
    (lastAppearance r Sigma.fst x).val < m ↔ ∀ a, Quotient.mk r a = x → a.1.val < m := by
  constructor
  · rintro h a rfl
    exact lt_of_le_of_lt (le_lastAppearance r Sigma.fst a) h
  · intro h
    have hmem := Finset.max'_mem (appearanceBlocks r Sigma.fst x)
      (appearanceBlocks_nonempty r Sigma.fst x)
    obtain ⟨a, ha, hax⟩ := (Finset.mem_filter.mp hmem).2
    change a.1 = lastAppearance r Sigma.fst x at ha
    rw [← ha]; exact h a hax

end Counting

/-! ## Prefix -/

section Prefix
variable {k d : ℕ} (ts : Fin k → DerivationTree)
  (p : TraceOverlapPattern (fun j => (Cactus.encode (ts j)).toShape)) (h : overlapMoment d p ≠ 0)
  (hk : 0 < k) (hsat : k + middleStepCount p = weightedMiddleTotal p + 2)
include h hk hsat

/-- The prefix identity of a saturated encoded overlap.
Paper: arc identity for minimum-deficit survivors, prefix form. -/
theorem saturated_prefix_identity (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m < k) :
    2 * (Finset.univ.filter fun x : Quotient p.square =>
        (firstAppearance p.square Sigma.fst x).val < m).card +
      2 * (Finset.univ.filter fun x : Quotient p.square =>
        (lastAppearance p.square Sigma.fst x).val < m).card +
      (Finset.univ.filter fun y : Quotient p.circle =>
        (firstAppearance p.circle Sigma.fst y).val < m).card +
      (Finset.univ.filter fun y : Quotient p.circle =>
        (lastAppearance p.circle Sigma.fst y).val < m).card +
      (Finset.univ.filter fun i : Fin k => i.val < m ∧ MiddleBlockStep p i).card =
    4 * (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m), (ts i).cost) + 1 := by
  set S := Finset.univ.filter (fun i : Fin k => i.val < m) with hS
  obtain ⟨hrs, hrc⟩ := encoded_occurrences_repeat ts d p h
  have hrepS : ∀ a : SquareOccurrence (fun j => (Cactus.encode (ts j)).toShape),
      ∃ b, b.1 ≠ a.1 ∧ p.square.r a b := by
    rintro ⟨i, b⟩
    obtain ⟨j, hj, b', hb⟩ := hrs i b
    exact ⟨⟨j, b'⟩, hj, hb⟩
  have hrepC : ∀ a : CircleOccurrence (fun j => (Cactus.encode (ts j)).toShape),
      ∃ b, b.1 ≠ a.1 ∧ p.circle.r a b := by
    rintro ⟨i, e⟩
    obtain ⟨j, hj, e', he⟩ := hrc i e
    exact ⟨⟨j, e'⟩, hj, he⟩
  -- squares
  have hsq : (∑ i ∈ S, (ts i).cost) =
      (Finset.univ.filter fun x : Quotient p.square =>
        firstAppearance p.square Sigma.fst x ∈ S).card +
      (Finset.univ.filter fun x : Quotient p.square =>
        lastAppearance p.square Sigma.fst x ∈ S).card +
      ∑ i ∈ S, (middleSquares p i).card := by
    rw [← sum_first_classes, ← sum_last_classes, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← first_occurrences_card p.square p.square_injective,
      ← last_occurrences_card p.square p.square_injective]
    have := block_occurrence_split p.square hrepS i
    rw [show (ts i).cost = (Cactus.encode (ts i)).toShape.squares from
      (Cactus.encode_squares (ts i)).symm]
    convert this using 2
    apply congrArg Finset.card
    ext b
    simp only [middleSquares, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  -- circles
  have hci : (∑ i ∈ S, (2 * (ts i).cost + 1)) =
      (Finset.univ.filter fun y : Quotient p.circle =>
        firstAppearance p.circle Sigma.fst y ∈ S).card +
      (Finset.univ.filter fun y : Quotient p.circle =>
        lastAppearance p.circle Sigma.fst y ∈ S).card +
      ∑ i ∈ S, (middleCircles p i).card := by
    rw [← sum_first_classes, ← sum_last_classes, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← first_occurrences_card p.circle p.circle_injective,
      ← last_occurrences_card p.circle p.circle_injective]
    have := block_occurrence_split p.circle hrepC i
    rw [show 2 * (ts i).cost + 1 = (Cactus.encode (ts i)).toShape.circles from
      (Cactus.encode_circles (ts i)).symm]
    convert this using 2
    apply congrArg Finset.card
    ext b
    simp only [middleCircles, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  have hcardS : S.card = m := by
    rw [hS, Fin.card_filter_val_lt]; omega
  -- saturated weights
  have hw : (∑ i ∈ S, (2 * (middleSquares p i).card + (middleCircles p i).card)) + 1 =
      m + (Finset.univ.filter fun i : Fin k => i.val < m ∧ MiddleBlockStep p i).card := by
    have hpt : ∀ i ∈ S, 2 * (middleSquares p i).card + (middleCircles p i).card +
        (if i.val = 0 then 1 else 0) = 1 + (if MiddleBlockStep p i then 1 else 0) := by
      intro i hi
      have hi' : i.val < m := (Finset.mem_filter.mp hi).2
      have hw := saturated_block_weight ts p h hk hsat i
      simp only [show i.val + 1 ≠ k by omega, ite_false, add_zero] at hw
      exact hw
    have hsum : (∑ i ∈ S, (2 * (middleSquares p i).card + (middleCircles p i).card)) +
        (∑ i ∈ S, (if i.val = 0 then 1 else 0 : ℕ)) =
        (∑ i ∈ S, (1 : ℕ)) + ∑ i ∈ S, (if MiddleBlockStep p i then 1 else 0 : ℕ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hpt
    have h0 : (∑ i ∈ S, (if i.val = 0 then 1 else 0 : ℕ)) = 1 := by
      rw [Finset.sum_boole]
      have : S.filter (fun i : Fin k => i.val = 0) = {⟨0, hk⟩} := by
        ext i
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [this]; simp
    have hM : (∑ i ∈ S, (if MiddleBlockStep p i then 1 else 0 : ℕ)) =
        (Finset.univ.filter fun i : Fin k => i.val < m ∧ MiddleBlockStep p i).card := by
      rw [Finset.sum_boole, Nat.cast_id]
      apply congrArg Finset.card
      ext i
      simp [hS]
    have h1 : (∑ i ∈ S, (1 : ℕ)) = m := by
      rw [Finset.sum_const, hcardS, smul_eq_mul, mul_one]
    rw [h0, h1, hM] at hsum
    omega
  have hcirc : (∑ i ∈ S, (2 * (ts i).cost + 1)) = 2 * (∑ i ∈ S, (ts i).cost) + m := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcardS, smul_eq_mul, mul_one]
  have hmem : ∀ i : Fin k, i ∈ S ↔ i.val < m := by
    intro i; simp [hS]
  simp only [hmem] at hsq hci
  have hdist : (∑ i ∈ S, (2 * (middleSquares p i).card + (middleCircles p i).card)) =
      2 * (∑ i ∈ S, (middleSquares p i).card) + ∑ i ∈ S, (middleCircles p i).card := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  omega

end Prefix

/-! ## Arcs -/

section Arcs
open CorePhysical ActualMixedCollision

/-- The copy containing a trace block. -/
def copyOf {q : ℕ} (j : Fin (2*q*(0+2))) : Fin (2*q) := (finProdFinEquiv.symm j).1

/-- The arc of `c` consecutive copies starting at copy `s`. -/
def arcCopies {q : ℕ} (s : Fin (2*q)) (c : ℕ) : Finset (Fin (2*q)) :=
  (Finset.univ.filter fun i : Fin (2*q) => i.val < c).image (· + s)

variable {q : ℕ} {τ : Fin (2*q*(0+2)) → BipartiteShape}

/-- Square classes meeting a set of copies. -/
noncomputable def meetSquares (p : TraceOverlapPattern τ) (K : Finset (Fin (2*q))) : ℕ :=
  (Finset.univ.filter fun x : Quotient p.square =>
    ∃ a : SquareOccurrence τ, Quotient.mk p.square a = x ∧ copyOf a.1 ∈ K).card

/-- Square classes contained in a set of copies. -/
noncomputable def insideSquares (p : TraceOverlapPattern τ) (K : Finset (Fin (2*q))) : ℕ :=
  (Finset.univ.filter fun x : Quotient p.square =>
    ∀ a : SquareOccurrence τ, Quotient.mk p.square a = x → copyOf a.1 ∈ K).card

noncomputable def meetCircles (p : TraceOverlapPattern τ) (K : Finset (Fin (2*q))) : ℕ :=
  (Finset.univ.filter fun x : Quotient p.circle =>
    ∃ a : CircleOccurrence τ, Quotient.mk p.circle a = x ∧ copyOf a.1 ∈ K).card

noncomputable def insideCircles (p : TraceOverlapPattern τ) (K : Finset (Fin (2*q))) : ℕ :=
  (Finset.univ.filter fun x : Quotient p.circle =>
    ∀ a : CircleOccurrence τ, Quotient.mk p.circle a = x → copyOf a.1 ∈ K).card

/-- Translation of the trace by `s` whole copies. -/
abbrev shiftPerm (s : Fin (2*q)) : Equiv.Perm (Fin (2*q*(0+2))) :=
  finCycle (finProdFinEquiv (s, (0 : Fin (0+2))))

theorem rotated_block_mem_arc (s : Fin (2*q)) (c : ℕ) (j : Fin (2*q*(0+2))) :
    j.val < 2 * c ↔
      copyOf (shiftPerm s j) ∈ arcCopies s c := by
  obtain ⟨⟨i, u⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [copy_shift]
  simp only [copyOf, Equiv.symm_apply_apply, arcCopies, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hu := u.isLt
  change u.val + (0+2) * i.val < 2 * c ↔ _
  constructor
  · intro h; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i0, hi0, he⟩
    have := add_right_cancel he
    subst this
    omega

private theorem reindexSq_fst {k : ℕ} {σ : Fin k → BipartiteShape} (e : Fin k ≃ Fin k)
    (z : SquareOccurrence (fun i => σ (e i))) : (reindexSquareOccurrence σ e z).1 = e z.1 := by
  rcases z with ⟨i, b⟩; rfl

private theorem reindexCi_fst {k : ℕ} {σ : Fin k → BipartiteShape} (e : Fin k ≃ Fin k)
    (z : CircleOccurrence (fun i => σ (e i))) : (reindexCircleOccurrence σ e z).1 = e z.1 := by
  rcases z with ⟨i, b⟩; rfl

/-- Meeting the rotated prefix of `2c` blocks is meeting the arc of `c` copies. -/
theorem rotated_meet_squares (p : TraceOverlapPattern τ) (s : Fin (2*q)) (c : ℕ) :
    (Finset.univ.filter fun x : Quotient (p.reindex (shiftPerm s) (finCycle_nextIndex _)).square =>
        (firstAppearance _ Sigma.fst x).val < 2 * c).card =
      meetSquares p (arcCopies s c) := by
  apply Finset.card_equiv (p.reindexSquareClassEquiv (shiftPerm s) (finCycle_nextIndex _))
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [firstAppearance_lt_iff]
  constructor
  · rintro ⟨a, rfl, ha⟩
    refine ⟨reindexSquareOccurrence _ (shiftPerm s) a, rfl, ?_⟩
    rw [reindexSq_fst]
    exact (rotated_block_mem_arc s c a.1).mp ha
  · rintro ⟨a, ha, hK⟩
    refine ⟨(reindexSquareOccurrence _ (shiftPerm s)).symm a, ?_, ?_⟩
    · apply (p.reindexSquareClassEquiv (shiftPerm s) (finCycle_nextIndex _)).injective
      rw [← ha]
      change Quotient.mk p.square (reindexSquareOccurrence _ (shiftPerm s)
        ((reindexSquareOccurrence _ (shiftPerm s)).symm a)) = _
      rw [Equiv.apply_symm_apply]
    · rw [rotated_block_mem_arc s c, ← reindexSq_fst, Equiv.apply_symm_apply]
      exact hK

theorem rotated_inside_squares (p : TraceOverlapPattern τ) (s : Fin (2*q)) (c : ℕ) :
    (Finset.univ.filter fun x : Quotient (p.reindex (shiftPerm s) (finCycle_nextIndex _)).square =>
        (lastAppearance _ Sigma.fst x).val < 2 * c).card =
      insideSquares p (arcCopies s c) := by
  apply Finset.card_equiv (p.reindexSquareClassEquiv (shiftPerm s) (finCycle_nextIndex _))
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [lastAppearance_lt_iff]
  constructor
  · intro h a ha
    have h' := h ((reindexSquareOccurrence _ (shiftPerm s)).symm a) (by
      apply (p.reindexSquareClassEquiv (shiftPerm s) (finCycle_nextIndex _)).injective
      rw [← ha]
      change Quotient.mk p.square (reindexSquareOccurrence _ (shiftPerm s)
        ((reindexSquareOccurrence _ (shiftPerm s)).symm a)) = _
      rw [Equiv.apply_symm_apply])
    rw [rotated_block_mem_arc s c, ← reindexSq_fst, Equiv.apply_symm_apply] at h'
    exact h'
  · intro h a ha
    rw [rotated_block_mem_arc s c, ← reindexSq_fst]
    exact h _ (by rw [← ha]; rfl)

theorem rotated_meet_circles (p : TraceOverlapPattern τ) (s : Fin (2*q)) (c : ℕ) :
    (Finset.univ.filter fun x : Quotient (p.reindex (shiftPerm s) (finCycle_nextIndex _)).circle =>
        (firstAppearance _ Sigma.fst x).val < 2 * c).card =
      meetCircles p (arcCopies s c) := by
  apply Finset.card_equiv (p.reindexCircleClassEquiv (shiftPerm s) (finCycle_nextIndex _))
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [firstAppearance_lt_iff]
  constructor
  · rintro ⟨a, rfl, ha⟩
    refine ⟨reindexCircleOccurrence _ (shiftPerm s) a, rfl, ?_⟩
    rw [reindexCi_fst]
    exact (rotated_block_mem_arc s c a.1).mp ha
  · rintro ⟨a, ha, hK⟩
    refine ⟨(reindexCircleOccurrence _ (shiftPerm s)).symm a, ?_, ?_⟩
    · apply (p.reindexCircleClassEquiv (shiftPerm s) (finCycle_nextIndex _)).injective
      rw [← ha]
      change Quotient.mk p.circle (reindexCircleOccurrence _ (shiftPerm s)
        ((reindexCircleOccurrence _ (shiftPerm s)).symm a)) = _
      rw [Equiv.apply_symm_apply]
    · rw [rotated_block_mem_arc s c, ← reindexCi_fst, Equiv.apply_symm_apply]
      exact hK

theorem rotated_inside_circles (p : TraceOverlapPattern τ) (s : Fin (2*q)) (c : ℕ) :
    (Finset.univ.filter fun x : Quotient (p.reindex (shiftPerm s) (finCycle_nextIndex _)).circle =>
        (lastAppearance _ Sigma.fst x).val < 2 * c).card =
      insideCircles p (arcCopies s c) := by
  apply Finset.card_equiv (p.reindexCircleClassEquiv (shiftPerm s) (finCycle_nextIndex _))
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [lastAppearance_lt_iff]
  constructor
  · intro h a ha
    have h' := h ((reindexCircleOccurrence _ (shiftPerm s)).symm a) (by
      apply (p.reindexCircleClassEquiv (shiftPerm s) (finCycle_nextIndex _)).injective
      rw [← ha]
      change Quotient.mk p.circle (reindexCircleOccurrence _ (shiftPerm s)
        ((reindexCircleOccurrence _ (shiftPerm s)).symm a)) = _
      rw [Equiv.apply_symm_apply])
    rw [rotated_block_mem_arc s c, ← reindexCi_fst, Equiv.apply_symm_apply] at h'
    exact h'
  · intro h a ha
    rw [rotated_block_mem_arc s c, ← reindexCi_fst]
    exact h _ (by rw [← ha]; rfl)

theorem block_lt_iff_copy_lt (j : Fin (2*q*(0+2))) (c : ℕ) :
    j.val < 2 * c ↔ (copyOf j).val < c := by
  obtain ⟨⟨i, u⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [copyOf, Equiv.symm_apply_apply]
  have hu := u.isLt
  change u.val + (0+2) * i.val < 2 * c ↔ _
  omega

/-- With exactly one middle step per copy, a prefix of `c` whole copies has `c` of them. -/
theorem prefix_middle_count (p : TraceOverlapPattern τ)
    (huniq : ∀ c0 : Fin (2*q), ∃! i, copyOf i = c0 ∧ MiddleBlockStep p i) (c : ℕ)
    (hc : c ≤ 2*q) :
    (Finset.univ.filter fun i : Fin (2*q*(0+2)) => i.val < 2 * c ∧ MiddleBlockStep p i).card =
      c := by
  have hcard : (Finset.univ.filter fun c0 : Fin (2*q) => c0.val < c).card = c := by
    rw [Fin.card_filter_val_lt]; omega
  refine Eq.trans ?_ hcard
  apply Finset.card_bij (fun i _ => copyOf i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (block_lt_iff_copy_lt i c).mp hi.1
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    obtain ⟨w, _, hw⟩ := huniq (copyOf i)
    exact (hw i ⟨rfl, hi.2⟩).trans (hw j ⟨hij.symm, hj.2⟩).symm
  · intro c0 hc0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc0
    obtain ⟨i, ⟨hi, hM⟩, _⟩ := huniq c0
    refine ⟨i, ?_, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(block_lt_iff_copy_lt i c).mpr (hi ▸ hc0), hM⟩

/-- The arc identity: for every arc of `c` whole copies of a minimum-deficit survivor,
`2·#squares meeting + 2·#squares inside + #circles meeting + #circles inside + c = 4·cost + 1`.
Paper: arc identity for minimum-deficit survivors. -/
theorem minimum_arc_identity {d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(0+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = (q : ℤ))
    (s : Fin (2*q)) (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c < 2*q) :
    2 * meetSquares X.pattern (arcCopies s c) + 2 * insideSquares X.pattern (arcCopies s c) +
      meetCircles X.pattern (arcCopies s c) + insideCircles X.pattern (arcCopies s c) + c =
    4 * (∑ i ∈ Finset.univ.filter (fun i => copyOf i ∈ arcCopies s c), (X.trees i).cost) + 1 := by
  obtain ⟨W0, h1, h2⟩ := exists_rotatedInput hd C X hterm hz s
  have hsat' := first_minimum_saturated hd _ (rotatedInput X s W0) h1 h2
  have hp' := overlapMoment_ne_zero_of_witness (rotatedInput X s W0).trees hd
    (rotatedInput X s W0).pattern (rotatedInput X s W0).witness
  have hk : 0 < 2*q*(0+2) := by omega
  have hpre := saturated_prefix_identity (rotatedInput X s W0).trees (rotatedInput X s W0).pattern
    hp' hk hsat' (2*c) (by omega) (by omega)
  have hgeo := (minimum_survivor_geometry hd _ (rotatedInput X s W0) h1 h2).2.2.1
  have hM := prefix_middle_count (rotatedInput X s W0).pattern hgeo c (by omega)
  have e1 : (Finset.univ.filter fun x : Quotient (rotatedInput X s W0).pattern.square =>
      (firstAppearance (rotatedInput X s W0).pattern.square Sigma.fst x).val < 2 * c).card =
      meetSquares X.pattern (arcCopies s c) := rotated_meet_squares X.pattern s c
  have e2 : (Finset.univ.filter fun x : Quotient (rotatedInput X s W0).pattern.square =>
      (lastAppearance (rotatedInput X s W0).pattern.square Sigma.fst x).val < 2 * c).card =
      insideSquares X.pattern (arcCopies s c) := rotated_inside_squares X.pattern s c
  have e3 : (Finset.univ.filter fun x : Quotient (rotatedInput X s W0).pattern.circle =>
      (firstAppearance (rotatedInput X s W0).pattern.circle Sigma.fst x).val < 2 * c).card =
      meetCircles X.pattern (arcCopies s c) := rotated_meet_circles X.pattern s c
  have e4 : (Finset.univ.filter fun x : Quotient (rotatedInput X s W0).pattern.circle =>
      (lastAppearance (rotatedInput X s W0).pattern.circle Sigma.fst x).val < 2 * c).card =
      insideCircles X.pattern (arcCopies s c) := rotated_inside_circles X.pattern s c
  have hcost : (∑ i ∈ Finset.univ.filter (fun i : Fin (2*q*(0+2)) => i.val < 2 * c),
      ((rotatedInput X s W0).trees i).cost) =
      ∑ i ∈ Finset.univ.filter (fun i => copyOf i ∈ arcCopies s c), (X.trees i).cost := by
    apply Finset.sum_equiv (shiftPerm s)
    · intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact rotated_block_mem_arc s c i
    · intro i _; rfl
  omega

end Arcs

end EllipsoidFitting.Roadmap.ShortCollision
