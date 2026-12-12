import graph.exceptional.zero
import graph.partial_matching_contraction

/-!
# Aspect damping

This module collects the following parts, each in its own section:

- `first_count`: One earlier occurrence per actual regular vertex class
- `aspect_damping`: Aspect damping pays for all regular star choices
-/

/-! ## `first_count` -/

section

/-!
# One earlier occurrence per actual regular vertex class

A class present in exactly two blocks has two actual occurrences, by
within-block injectivity, and exactly one occurrence in its first block.
Consequently each actual regular square class contributes one earlier row and
two total rows. This is the exponent accounting for local star-map choices;
no independent Wick multiplicity is multiplied into this count.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance regularFirstCountQuotientFintype
    {ι : Type*} [Finite ι] (r : Setoid ι) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def twiceAppearingClasses {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) : Finset (Quotient r) :=
  Finset.univ.filter (fun C => (appearanceBlocks r block C).card = 2)

noncomputable def twiceAppearingOccurrences {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) : Finset ι :=
  Finset.univ.filter (fun a => (appearanceBlocks r block (Quotient.mk r a)).card = 2)

noncomputable def firstTwiceAppearingOccurrences {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) : Finset ι :=
  Finset.univ.filter (fun a =>
    (appearanceBlocks r block (Quotient.mk r a)).card = 2 ∧
      firstAppearance r block (Quotient.mk r a) = block a)

/-- An occurrence is encoded by its actual quotient class and block. When a
class has two appearances, these are exactly its two actual occurrences. -/
noncomputable def twiceOccurrenceAppearanceEquiv
    {ι : Type*} [Fintype ι] {k : ℕ} (r : Setoid ι) (block : ι → Fin k)
    (hinj : ∀ a b, block a = block b → r.r a b → a = b) :
    twiceAppearingOccurrences r block ≃
      Σ C : twiceAppearingClasses r block, appearanceBlocks r block (C : Quotient r) := by
  let f : twiceAppearingOccurrences r block →
      Σ C : twiceAppearingClasses r block, appearanceBlocks r block (C : Quotient r) :=
    fun a => ⟨⟨Quotient.mk r (a : ι),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp a.property).2⟩⟩,
      ⟨block a, (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨a, rfl, rfl⟩⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    apply Subtype.ext
    apply hinj a b
    · exact congrArg (fun x => x.2.val) hab
    · exact Quotient.exact (congrArg (fun x => x.1.val) hab)
  · rintro ⟨C, i⟩
    obtain ⟨a, hai, haC⟩ := (mem_appearanceBlocks_iff _ _ _ _).mp i.property
    have ha : a ∈ twiceAppearingOccurrences r block := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [haC]
      exact (Finset.mem_filter.mp C.property).2
    refine ⟨⟨a, ha⟩, ?_⟩
    have hC : (⟨Quotient.mk r a, by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩⟩ :
          twiceAppearingClasses r block) = C := Subtype.ext haC
    apply Sigma.ext hC
    exact (Subtype.heq_iff_coe_eq (by
      intro j
      change j ∈ appearanceBlocks r block (Quotient.mk r a) ↔
        j ∈ appearanceBlocks r block C.val
      rw [haC])).mpr hai

/-- Each twice-appearing class has exactly one occurrence in its first block. -/
noncomputable def firstTwiceOccurrenceClassEquiv
    {ι : Type*} [Fintype ι] {k : ℕ} (r : Setoid ι) (block : ι → Fin k)
    (hinj : ∀ a b, block a = block b → r.r a b → a = b) :
    firstTwiceAppearingOccurrences r block ≃ twiceAppearingClasses r block := by
  let f : firstTwiceAppearingOccurrences r block → twiceAppearingClasses r block :=
    fun a => ⟨Quotient.mk r (a : ι), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp a.property).2.1⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    have hC := congrArg Subtype.val hab
    apply Subtype.ext
    apply hinj a b
    · have ha := (Finset.mem_filter.mp a.property).2.2
      have hb := (Finset.mem_filter.mp b.property).2.2
      exact ha.symm.trans ((congrArg (firstAppearance r block) hC).trans hb)
    · exact Quotient.exact hC
  · intro C
    have hfirst : firstAppearance r block (C : Quotient r) ∈
        appearanceBlocks r block (C : Quotient r) :=
      Finset.min'_mem _ (appearanceBlocks_nonempty r block _)
    obtain ⟨a, hafirst, haC⟩ := (mem_appearanceBlocks_iff _ _ _ _).mp hfirst
    have ha : a ∈ firstTwiceAppearingOccurrences r block := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [haC]
        exact (Finset.mem_filter.mp C.property).2
      · rw [haC]
        exact hafirst.symm
    exact ⟨⟨a, ha⟩, Subtype.ext haC⟩

theorem firstTwiceAppearingOccurrences_card
    {ι : Type*} [Fintype ι] {k : ℕ} (r : Setoid ι) (block : ι → Fin k)
    (hinj : ∀ a b, block a = block b → r.r a b → a = b) :
    (firstTwiceAppearingOccurrences r block).card = (twiceAppearingClasses r block).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (firstTwiceOccurrenceClassEquiv r block hinj)

theorem twiceAppearingOccurrences_card
    {ι : Type*} [Fintype ι] {k : ℕ} (r : Setoid ι) (block : ι → Fin k)
    (hinj : ∀ a b, block a = block b → r.r a b → a = b) :
    (twiceAppearingOccurrences r block).card = 2 * (twiceAppearingClasses r block).card := by
  have h := Fintype.card_congr (twiceOccurrenceAppearanceEquiv r block hinj)
  calc
    _ = ∑ C : twiceAppearingClasses r block,
        (appearanceBlocks r block (C : Quotient r)).card := by
      simpa only [Fintype.card_coe, Fintype.card_sigma] using h
    _ = ∑ _C : twiceAppearingClasses r block, 2 := by
      apply Finset.sum_congr rfl
      intro C _
      exact (Finset.mem_filter.mp C.property).2
    _ = _ := by simp [Nat.mul_comm]

/-- The earlier-occurrence count is exactly half of the total regular count. -/
theorem twiceAppearingOccurrences_card_eq_twice_first
    {ι : Type*} [Fintype ι] {k : ℕ} (r : Setoid ι) (block : ι → Fin k)
    (hinj : ∀ a b, block a = block b → r.r a b → a = b) :
    (twiceAppearingOccurrences r block).card =
      2 * (firstTwiceAppearingOccurrences r block).card := by
  rw [firstTwiceAppearingOccurrences_card r block hinj,
    twiceAppearingOccurrences_card r block hinj]

/-- Actual nonexceptional square occurrences, without a chosen orientation. -/
noncomputable def regularSquareOccurrences {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (SquareOccurrence τ) :=
  Finset.univ.filter (fun a => Quotient.mk p.square a ∉ exceptionalSquares p)

/-- The earlier row of each actual regular square class. -/
noncomputable def earlierRegularSquareOccurrences {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (SquareOccurrence τ) :=
  Finset.univ.filter (fun a => Quotient.mk p.square a ∉ exceptionalSquares p ∧
    squareFirst p a = a.1)

private theorem squareOccurrence_same_block_injective
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (a b : SquareOccurrence τ) (hab : a.1 = b.1) (hr : p.square.r a b) : a = b := by
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  change i = j at hab
  subst j
  have heq := p.square_injective i a b hr
  subst b
  rfl

private theorem square_nonexceptional_iff_twice
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (hrepeat : ∀ a : SquareOccurrence τ,
      ∃ b : SquareOccurrence τ, b.1 ≠ a.1 ∧ p.square.r a b)
    (a : SquareOccurrence τ) :
    Quotient.mk p.square a ∉ exceptionalSquares p ↔
      (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square a)).card = 2 := by
  obtain ⟨b, hba, hab⟩ := hrepeat a
  have ha : a.1 ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square a) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨a, rfl, rfl⟩
  have hb : b.1 ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square a) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨b, rfl, (Quotient.sound hab).symm⟩
  have hlo : 2 ≤ (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square a)).card := by
    have hh := Finset.one_lt_card.mpr ⟨a.1, ha, b.1, hb, hba.symm⟩
    omega
  simp only [exceptionalSquares, exceptionalClasses, Finset.mem_filter, Finset.mem_univ,
    true_and, not_le]
  omega

/-- Nonzero encoded support turns the nonexceptional predicate into exactly
 two appearances; hence each actual regular class is counted once here. -/
theorem earlierRegularSquareOccurrences_card
    {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (earlierRegularSquareOccurrences p).card =
      (twiceAppearingClasses p.square Sigma.fst).card := by
  have hrepeat : ∀ a : SquareOccurrence (fun i => (Cactus.encode (ts i)).toShape),
      ∃ b : SquareOccurrence (fun i => (Cactus.encode (ts i)).toShape),
        b.1 ≠ a.1 ∧ p.square.r a b := by
    intro a
    obtain ⟨j, hji, b, hab⟩ := (encoded_occurrences_repeat ts d p h).1 a.1 a.2
    exact ⟨⟨j, b⟩, hji, hab⟩
  have heq : earlierRegularSquareOccurrences p =
      firstTwiceAppearingOccurrences p.square Sigma.fst := by
    ext a
    simp only [earlierRegularSquareOccurrences, firstTwiceAppearingOccurrences,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr (square_nonexceptional_iff_twice p hrepeat a) Iff.rfl
  rw [heq]
  exact firstTwiceAppearingOccurrences_card p.square Sigma.fst
    (squareOccurrence_same_block_injective p)

/-- Actual regular-square occurrences are twice the earlier row choices, so
local orientation-and-Wick maps are charged once per square class. -/
theorem regularSquareOccurrences_card_eq_twice_earlier
    {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (regularSquareOccurrences p).card = 2 * (earlierRegularSquareOccurrences p).card := by
  have hrepeat : ∀ a : SquareOccurrence (fun i => (Cactus.encode (ts i)).toShape),
      ∃ b : SquareOccurrence (fun i => (Cactus.encode (ts i)).toShape),
        b.1 ≠ a.1 ∧ p.square.r a b := by
    intro a
    obtain ⟨j, hji, b, hab⟩ := (encoded_occurrences_repeat ts d p h).1 a.1 a.2
    exact ⟨⟨j, b⟩, hji, hab⟩
  have heq : regularSquareOccurrences p = twiceAppearingOccurrences p.square Sigma.fst := by
    ext a
    simp only [regularSquareOccurrences, twiceAppearingOccurrences,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact square_nonexceptional_iff_twice p hrepeat a
  rw [heq, earlierRegularSquareOccurrences_card ts d p h]
  exact twiceAppearingOccurrences_card p.square Sigma.fst
    (squareOccurrence_same_block_injective p)


/-- The regular and exceptional square occurrences partition all actual rows. -/
theorem regularSquareOccurrences_card_add_exceptional
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    (regularSquareOccurrences p).card + (exceptionalSquareOccurrences p).card =
      ∑ i, (τ i).squares := by
  have hreg (a : SquareOccurrence τ) : a ∈ regularSquareOccurrences p ↔
      Quotient.mk p.square a ∉ exceptionalSquares p := by
    simp only [regularSquareOccurrences, Finset.mem_filter, Finset.mem_univ, true_and]
  have hex (a : SquareOccurrence τ) : a ∈ exceptionalSquareOccurrences p ↔
      Quotient.mk p.square a ∈ exceptionalSquares p := by
    change a ∈ exceptionalOccurrences p.square Sigma.fst ↔
      Quotient.mk p.square a ∈ exceptionalClasses p.square Sigma.fst
    simp only [exceptionalOccurrences, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdisjoint : Disjoint (regularSquareOccurrences p) (exceptionalSquareOccurrences p) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (hreg a).mp ha ((hex a).mp hb)
  have hunion : regularSquareOccurrences p ∪ exceptionalSquareOccurrences p = Finset.univ := by
    ext a
    simp only [Finset.mem_union, hreg, hex, Finset.mem_univ]
    tauto
  calc
    _ = (regularSquareOccurrences p ∪ exceptionalSquareOccurrences p).card :=
      (Finset.card_union_of_disjoint hdisjoint).symm
    _ = Fintype.card (SquareOccurrence τ) := by
      rw [hunion]
      simp only [Finset.card_univ]
    _ = _ := by
      change Fintype.card (Σ i : Fin k, Fin (τ i).squares) = _
      simp only [Fintype.card_sigma, Fintype.card_fin]

/-- The square-occurrence budget splits into twice the earlier regular-row
count plus the actual exceptional occurrence budget. -/
theorem twice_earlierRegularSquareOccurrences_add_exceptional
    {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    2 * (earlierRegularSquareOccurrences p).card + (exceptionalSquareOccurrences p).card =
      ∑ i, ((Cactus.encode (ts i)).toShape).squares := by
  rw [← regularSquareOccurrences_card_eq_twice_earlier ts d p h]
  exact regularSquareOccurrences_card_add_exceptional p

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `aspect_damping` -/

section

/-!
# Aspect damping pays for all regular star choices

There is one earlier row per actual regular square class. The aspect weight
therefore absorbs its complete two-valued star-and-Wick code. No independent
Wick factor or sum over regular square counts is added.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

theorem earlierRegularSquareOccurrences_card_le_squareClasses
    {k : ℕ} (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (earlierRegularSquareOccurrences p).card ≤ Nat.card (Quotient p.square) := by
  rw [earlierRegularSquareOccurrences_card ts d p h]
  let : Fintype (Quotient p.square) := Fintype.ofFinite _
  exact (Finset.card_le_univ _).trans_eq (Nat.card_eq_fintype_card).symm

theorem regular_aspect_damping {z : ℝ} (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2)
    {R S : ℕ} (hRS : R ≤ S) : z ^ S * (2 : ℝ) ^ R ≤ 1 := by
  have hz1 : z ≤ 1 := by linarith
  calc
    _ ≤ z ^ R * (2 : ℝ) ^ R :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz hz1 hRS) (by positivity)
    _ = (2 * z) ^ R := by rw [mul_pow]; ring
    _ ≤ 1 := pow_le_one₀ (by positivity) (by linarith)

/-- The actual overlap's aspect weight pays for exactly its earlier regular
row codes, uniformly over all nonzero encoded patterns. -/
theorem overlap_regular_aspect_damping {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) {z : ℝ} (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2) :
    z ^ Nat.card (Quotient p.square) *
      (2 : ℝ) ^ (earlierRegularSquareOccurrences p).card ≤ 1 :=
  regular_aspect_damping hz hzhalf
    (earlierRegularSquareOccurrences_card_le_squareClasses ts d p h)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
