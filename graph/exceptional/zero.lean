import graph.dimension_deficit

/-!
# Zero

This module collects the following parts, each in its own section:

- `classes`: The global number of repeatedly occurring vertex classes
- `occurrences`: Actual occurrence capacity of exceptional vertex classes
- `ports`: Fourier-slot ports at actual exceptional vertex occurrences
- `zero`: Middle appearances require exceptional classes
-/

/-! ## `classes` -/

section

/-!
# The global number of repeatedly occurring vertex classes

A class present in at least three blocks has an occurrence strictly between
its first and last blocks. Distinct classes have distinct middle occurrences.
Consequently the weighted number of these classes is at most the actual
weighted middle capacity, hence at most `k - 2 + 2δ` for a nonzero encoded
overlap. Such classes may occur even in zero-deficit overlaps; the bound
retains the full trace-boundary baseline.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance exceptional_classesFintype0 {ι : Type*} [Finite ι] (r : Setoid ι) :
    Fintype (Quotient r) := Fintype.ofFinite _

/-- Vertex classes that appear in at least three distinct blocks. -/
noncomputable def exceptionalClasses {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) : Finset (Quotient r) :=
  Finset.univ.filter (fun C => 3 ≤ (appearanceBlocks r block C).card)

/-- Actual occurrences strictly between the endpoint blocks of their class. -/
noncomputable def middleOccurrences {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) : Finset ι :=
  Finset.univ.filter (fun a => MiddleAppearance r block (Quotient.mk r a) (block a))

/-- Three distinct block appearances supply a genuine middle occurrence,
without a nonzero-moment or within-block-injectivity assumption. -/
theorem exists_middleOccurrence_of_three_appearances
    {ι : Type*} [Fintype ι] {k : ℕ} (r : Setoid ι) (block : ι → Fin k)
    (C : Quotient r) (hC : 3 ≤ (appearanceBlocks r block C).card) :
    ∃ a ∈ middleOccurrences r block, Quotient.mk r a = C := by
  classical
  have hnot : ¬appearanceBlocks r block C ⊆
      {firstAppearance r block C, lastAppearance r block C} := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    have htwo : ({firstAppearance r block C, lastAppearance r block C} :
        Finset (Fin k)).card ≤ 2 := by
      exact (Finset.card_insert_le _ _).trans (by simp)
    omega
  obtain ⟨i, hi, hne⟩ := Finset.not_subset.mp hnot
  have hne' : i ≠ firstAppearance r block C ∧ i ≠ lastAppearance r block C := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hne
  obtain ⟨a, hblock, hclass⟩ := (Finset.mem_filter.mp hi).2
  refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hclass⟩
  change firstAppearance r block (Quotient.mk r a) < block a ∧
    block a < lastAppearance r block (Quotient.mk r a)
  rw [hclass, hblock]
  exact ⟨lt_of_le_of_ne (Finset.min'_le _ _ hi) hne'.1.symm,
    lt_of_le_of_ne (Finset.le_max' _ _ hi) hne'.2⟩

/-- The exceptional classes are images of actual middle occurrences. -/
theorem exceptionalClasses_subset_image_middleOccurrences
    {ι : Type*} [Fintype ι] {k : ℕ} (r : Setoid ι) (block : ι → Fin k) :
    exceptionalClasses r block ⊆ (middleOccurrences r block).image (Quotient.mk r) := by
  classical
  intro C hC
  obtain ⟨a, ha, hclass⟩ := exists_middleOccurrence_of_three_appearances r block C
    (Finset.mem_filter.mp hC).2
  exact Finset.mem_image.mpr ⟨a, ha, hclass⟩

/-- No vertex class can spend another class's selected middle occurrence. -/
theorem exceptionalClasses_card_le_middleOccurrences
    {ι : Type*} [Fintype ι] {k : ℕ} (r : Setoid ι) (block : ι → Fin k) :
    (exceptionalClasses r block).card ≤ (middleOccurrences r block).card := by
  classical
  exact (Finset.card_le_card (exceptionalClasses_subset_image_middleOccurrences r block)).trans
    Finset.card_image_le

theorem middleOccurrences_sigma_card {k : ℕ} {ν : Fin k → ℕ}
    (r : Setoid (Σ i, Fin (ν i))) :
    (middleOccurrences r Sigma.fst).card =
      ∑ i, (Finset.univ.filter (fun b : Fin (ν i) =>
        MiddleAppearance r Sigma.fst (Quotient.mk r ⟨i, b⟩) i)).card := by
  classical
  rw [show (middleOccurrences r Sigma.fst).card =
      ∑ a : Σ i, Fin (ν i),
        if MiddleAppearance r Sigma.fst (Quotient.mk r a) a.1 then 1 else 0 by
    simpa only [middleOccurrences, Nat.cast_id] using
      (Finset.sum_boole (R := ℕ)
        (fun a : Σ i, Fin (ν i) =>
          MiddleAppearance r Sigma.fst (Quotient.mk r a) a.1) Finset.univ).symm]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Nat.cast_id] using Finset.sum_boole (R := ℕ)
    (fun b : Fin (ν i) => MiddleAppearance r Sigma.fst (Quotient.mk r ⟨i, b⟩) i)
    Finset.univ

noncomputable def exceptionalSquares {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (Quotient p.square) :=
  exceptionalClasses p.square Sigma.fst

noncomputable def exceptionalCircles {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (Quotient p.circle) :=
  exceptionalClasses p.circle Sigma.fst

theorem exceptionalSquares_card_le_middle {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    (exceptionalSquares p).card ≤ ∑ i, (middleSquares p i).card := by
  have h := exceptionalClasses_card_le_middleOccurrences p.square Sigma.fst
  rw [middleOccurrences_sigma_card] at h
  refine h.trans ?_
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro b hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩

theorem exceptionalCircles_card_le_middle {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    (exceptionalCircles p).card ≤ ∑ i, (middleCircles p i).card := by
  have h := exceptionalClasses_card_le_middleOccurrences p.circle Sigma.fst
  rw [middleOccurrences_sigma_card] at h
  refine h.trans ?_
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro b hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩

/-- This bound applies to every overlap pattern. Squares spend weight two and
circles spend weight one in the actual middle capacity. -/
theorem exceptionalClasses_weighted_le {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    2 * (exceptionalSquares p).card + (exceptionalCircles p).card ≤
      weightedMiddleTotal p := by
  have hs := exceptionalSquares_card_le_middle p
  have hc := exceptionalCircles_card_le_middle p
  have ht : weightedMiddleTotal p = 2 * (∑ i, (middleSquares p i).card) +
      ∑ i, (middleCircles p i).card := by
    simp only [weightedMiddleTotal, Finset.sum_add_distrib, Finset.mul_sum]
  rw [ht]
  omega

/-- For nonzero encoded overlaps, all repeatedly occurring vertex classes
fit inside the exact trace-boundary-plus-deficit capacity. -/
theorem exceptionalClasses_weighted_le_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((2 * (exceptionalSquares p).card + (exceptionalCircles p).card : ℕ) : ℤ) ≤
      (k : ℤ) - 2 + 2 * dimensionDeficit ts p := by
  calc
    _ ≤ (weightedMiddleTotal p : ℤ) := by exact_mod_cast exceptionalClasses_weighted_le p
    _ = _ := weightedMiddleTotal_eq_deficit ts d p h

/-- The unweighted class count has the same safe upper bound. The `k` term
is retained even when the deficit is zero. -/
theorem exceptionalClasses_card_le_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (((exceptionalSquares p).card + (exceptionalCircles p).card : ℕ) : ℤ) ≤
      (k : ℤ) - 2 + 2 * dimensionDeficit ts p := by
  have hweighted := exceptionalClasses_weighted_le_deficit ts d p h
  have hs : (0 : ℤ) ≤ ((exceptionalSquares p).card : ℤ) := by positivity
  push_cast at hweighted ⊢
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `occurrences` -/

section

/-!
# Actual occurrence capacity of exceptional vertex classes

Within a block, the overlap partitions are injective on vertices. Hence an
actual exceptional vertex occurrence is determined by its block and quotient
class. This bounds vertex occurrences, without assuming a decoder or counting
separate incident-edge ports.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance exceptional_occurrencesFintype0 {ι : Type*} [Finite ι] (r : Setoid ι) :
    Fintype (Quotient r) := Fintype.ofFinite _

/-- Every occurrence whose class is present in at least three blocks. -/
noncomputable def exceptionalOccurrences {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) : Finset ι :=
  Finset.univ.filter (fun a => Quotient.mk r a ∈ exceptionalClasses r block)

/-- Within-block injectivity gives the concrete finite encoding
`occurrence ↦ (block, exceptional class)`. -/
theorem exceptionalOccurrences_card_le {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k)
    (hinj : ∀ a b, block a = block b → r.r a b → a = b) :
    (exceptionalOccurrences r block).card ≤ k * (exceptionalClasses r block).card := by
  classical
  let f : exceptionalOccurrences r block → Fin k × exceptionalClasses r block :=
    fun a => (block a, ⟨Quotient.mk r (a : ι), (Finset.mem_filter.mp a.property).2⟩)
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply hinj a b
    · exact congrArg Prod.fst hab
    · exact Quotient.exact (congrArg (fun x => x.2.val) hab)
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using hcard

noncomputable def exceptionalSquareOccurrences {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (SquareOccurrence τ) :=
  exceptionalOccurrences p.square Sigma.fst

noncomputable def exceptionalCircleOccurrences {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (CircleOccurrence τ) :=
  exceptionalOccurrences p.circle Sigma.fst

theorem exceptionalSquareOccurrences_card_le {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    (exceptionalSquareOccurrences p).card ≤ k * (exceptionalSquares p).card := by
  apply exceptionalOccurrences_card_le p.square Sigma.fst
  rintro ⟨i, a⟩ ⟨j, b⟩ hij hab
  change i = j at hij
  subst j
  have heq := p.square_injective i a b hab
  subst b
  rfl

theorem exceptionalCircleOccurrences_card_le {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    (exceptionalCircleOccurrences p).card ≤ k * (exceptionalCircles p).card := by
  apply exceptionalOccurrences_card_le p.circle Sigma.fst
  rintro ⟨i, a⟩ ⟨j, b⟩ hij hab
  change i = j at hij
  subst j
  have heq := p.circle_injective i a b hab
  subst b
  rfl

/-- The weighted number of actual exceptional vertex occurrences is at most
`k` times the weighted number of their classes. -/
theorem exceptionalOccurrences_weighted_le {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    2 * (exceptionalSquareOccurrences p).card + (exceptionalCircleOccurrences p).card ≤
      k * (2 * (exceptionalSquares p).card + (exceptionalCircles p).card) := by
  have hs := exceptionalSquareOccurrences_card_le p
  have hc := exceptionalCircleOccurrences_card_le p
  calc
    _ ≤ 2 * (k * (exceptionalSquares p).card) + k * (exceptionalCircles p).card :=
      Nat.add_le_add (Nat.mul_le_mul_left 2 hs) hc
    _ = _ := by ring

/-- The actual nonzero overlap deficit controls all exceptional vertex
occurrences, including the trace-boundary baseline. -/
theorem exceptionalOccurrences_weighted_le_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((2 * (exceptionalSquareOccurrences p).card +
      (exceptionalCircleOccurrences p).card : ℕ) : ℤ) ≤
      (k : ℤ) * ((k : ℤ) - 2 + 2 * dimensionDeficit ts p) := by
  calc
    _ ≤ (k : ℤ) * ((2 * (exceptionalSquares p).card +
        (exceptionalCircles p).card : ℕ) : ℤ) := by
      exact_mod_cast exceptionalOccurrences_weighted_le p
    _ ≤ _ := mul_le_mul_of_nonneg_left (exceptionalClasses_weighted_le_deficit ts d p h)
      (by exact_mod_cast Nat.zero_le k)

/-- The unweighted occurrence count is bounded by the same capacity. -/
theorem exceptionalOccurrences_card_le_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (((exceptionalSquareOccurrences p).card +
      (exceptionalCircleOccurrences p).card : ℕ) : ℤ) ≤
      (k : ℤ) * ((k : ℤ) - 2 + 2 * dimensionDeficit ts p) := by
  have hweighted := exceptionalOccurrences_weighted_le_deficit ts d p h
  have hs : (0 : ℤ) ≤ ((exceptionalSquareOccurrences p).card : ℤ) := by positivity
  push_cast at hweighted ⊢
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `ports` -/

section

/-!
# Fourier-slot ports at actual exceptional vertex occurrences

A square occurrence of an encoded cactus has four Fourier slots, and a circle
occurrence has at most two. Ports below remember their exceptional endpoint,
incident edge, and Fourier slot. If both endpoints are exceptional they are
counted separately, as two endpoint ports.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev ExceptionalSquarePort {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :=
  Σ a : exceptionalSquareOccurrences p,
    Σ c : Fin (τ a.val.1).circles, Fin ((τ a.val.1).index a.val.2 c)

abbrev ExceptionalCirclePort {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :=
  Σ a : exceptionalCircleOccurrences p,
    Σ b : Fin (τ a.val.1).squares, Fin ((τ a.val.1).index b a.val.2)

/-- The actual column multiplicity of an encoded circle is at most two. -/
theorem encoded_column_sum_le_two (t : Quantitative.DerivationTree)
    (c : Fin (Cactus.encode t).toShape.circles) :
    (∑ b : Fin (Cactus.encode t).toShape.squares,
      (Cactus.encode t).toShape.index b c) ≤ 2 := by
  have hc : c.val < (Cactus.encode t).interior + 2 := c.isLt
  have hcol := Cactus.encode_regularColumns t c.val
  calc
    _ = (Cactus.encode t).column c.val := by
      unfold FramedShape.column
      apply Finset.sum_congr rfl
      intro b _
      have hb : b.val < (Cactus.encode t).squares := b.isLt
      change (Cactus.encode t).edge b c = _
      simp only [FramedShape.value, hb, hc, and_self, ite_true]
    _ ≤ 2 := by rw [hcol]; split_ifs <;> omega

theorem exceptionalSquarePort_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    Nat.card (ExceptionalSquarePort p) = 4 * (exceptionalSquareOccurrences p).card := by
  classical
  calc
    _ = ∑ a : exceptionalSquareOccurrences p,
        ∑ c : Fin (Cactus.encode (ts a.val.1)).toShape.circles,
          (Cactus.encode (ts a.val.1)).toShape.index a.val.2 c := by
      simp only [ExceptionalSquarePort, Nat.card_eq_fintype_card,
        Fintype.card_sigma, Fintype.card_fin]
    _ = ∑ _a : exceptionalSquareOccurrences p, 4 := by
      apply Finset.sum_congr rfl
      intro a _
      exact Cactus.encode_row_sum (ts a.val.1) a.val.2
    _ = _ := by simp [Nat.mul_comm]

theorem exceptionalCirclePort_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    Nat.card (ExceptionalCirclePort p) ≤ 2 * (exceptionalCircleOccurrences p).card := by
  classical
  calc
    _ = ∑ a : exceptionalCircleOccurrences p,
        ∑ b : Fin (Cactus.encode (ts a.val.1)).toShape.squares,
          (Cactus.encode (ts a.val.1)).toShape.index b a.val.2 := by
      simp only [ExceptionalCirclePort, Nat.card_eq_fintype_card,
        Fintype.card_sigma, Fintype.card_fin]
    _ ≤ ∑ _a : exceptionalCircleOccurrences p, 2 := by
      apply Finset.sum_le_sum
      intro a _
      exact encoded_column_sum_le_two (ts a.val.1) a.val.2
    _ = _ := by simp [Nat.mul_comm]

/-- Actual Fourier-slot endpoint ports cost at most twice the weighted
exceptional occurrence capacity. -/
theorem exceptionalPort_card_le_occurrences {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    Nat.card (ExceptionalSquarePort p) + Nat.card (ExceptionalCirclePort p) ≤
      2 * (2 * (exceptionalSquareOccurrences p).card +
        (exceptionalCircleOccurrences p).card) := by
  have hs := exceptionalSquarePort_card ts p
  have hc := exceptionalCirclePort_card_le ts p
  rw [hs]
  nlinarith

/-- The number of actual endpoint ports is at most `2k` times the weighted
exceptional class count. -/
theorem exceptionalPort_card_le_classes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    Nat.card (ExceptionalSquarePort p) + Nat.card (ExceptionalCirclePort p) ≤
      2 * k * (2 * (exceptionalSquares p).card + (exceptionalCircles p).card) := by
  calc
    _ ≤ 2 * (2 * (exceptionalSquareOccurrences p).card +
        (exceptionalCircleOccurrences p).card) := exceptionalPort_card_le_occurrences ts p
    _ ≤ 2 * (k * (2 * (exceptionalSquares p).card + (exceptionalCircles p).card)) :=
      Nat.mul_le_mul_left 2 (exceptionalOccurrences_weighted_le p)
    _ = _ := by ring

/-- The actual nonzero overlap deficit bounds all these Fourier-slot ports. -/
theorem exceptionalPort_card_le_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((Nat.card (ExceptionalSquarePort p) + Nat.card (ExceptionalCirclePort p) : ℕ) : ℤ) ≤
      2 * (k : ℤ) * ((k : ℤ) - 2 + 2 * dimensionDeficit ts p) := by
  calc
    _ ≤ 2 * (k : ℤ) * ((2 * (exceptionalSquares p).card +
        (exceptionalCircles p).card : ℕ) : ℤ) := by
      exact_mod_cast exceptionalPort_card_le_classes ts p
    _ ≤ _ := mul_le_mul_of_nonneg_left (exceptionalClasses_weighted_le_deficit ts d p h)
      (by positivity)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `zero` -/

section

/-!
# Middle appearances require exceptional classes

Every actual middle occurrence belongs to a class present in at least three
blocks. Thus a pattern without exceptional classes has zero middle capacity;
a nonzero encoded overlap of this kind has at most two blocks.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance exceptional_zeroFintype0 {ι : Type*} [Finite ι] (r : Setoid ι) :
    Fintype (Quotient r) := Fintype.ofFinite _

/-- The first, middle, and last appearances are three distinct blocks. -/
theorem middleOccurrences_subset_exceptionalOccurrences
    {ι : Type*} [Fintype ι] {k : ℕ} (r : Setoid ι) (block : ι → Fin k) :
    middleOccurrences r block ⊆ exceptionalOccurrences r block := by
  classical
  intro a ha
  have hm := (Finset.mem_filter.mp ha).2
  change firstAppearance r block (Quotient.mk r a) < block a ∧
    block a < lastAppearance r block (Quotient.mk r a) at hm
  have hfirst : firstAppearance r block (Quotient.mk r a) ∈
      appearanceBlocks r block (Quotient.mk r a) := Finset.min'_mem _ _
  have hlast : lastAppearance r block (Quotient.mk r a) ∈
      appearanceBlocks r block (Quotient.mk r a) := Finset.max'_mem _ _
  have hself : block a ∈ appearanceBlocks r block (Quotient.mk r a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl, rfl⟩
  have hcard : 2 < (appearanceBlocks r block (Quotient.mk r a)).card :=
    Finset.two_lt_card.mpr ⟨_, hfirst, _, hself, _, hlast,
      ne_of_lt hm.1, ne_of_lt (hm.1.trans hm.2), ne_of_lt hm.2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩

theorem middleOccurrences_eq_empty_of_no_exceptional
    {ι : Type*} [Fintype ι] {k : ℕ} (r : Setoid ι) (block : ι → Fin k)
    (hzero : exceptionalClasses r block = ∅) : middleOccurrences r block = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hbad := (Finset.mem_filter.mp
    (middleOccurrences_subset_exceptionalOccurrences r block ha)).2
  rw [hzero] at hbad
  exact Finset.notMem_empty _ hbad

/-- This deterministic conclusion holds for every actual overlap pattern. -/
theorem weightedMiddleTotal_eq_zero_of_no_exceptional
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (hs : exceptionalSquares p = ∅) (hc : exceptionalCircles p = ∅) :
    weightedMiddleTotal p = 0 := by
  classical
  have hsq := middleOccurrences_eq_empty_of_no_exceptional p.square Sigma.fst hs
  have hci := middleOccurrences_eq_empty_of_no_exceptional p.circle Sigma.fst hc
  have hsm (i : Fin k) : middleSquares p i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    have hm : (⟨i, b⟩ : SquareOccurrence τ) ∈ middleOccurrences p.square Sigma.fst :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    rw [hsq] at hm
    exact Finset.notMem_empty _ hm
  have hcm (i : Fin k) : middleCircles p i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hm : (⟨i, e⟩ : CircleOccurrence τ) ∈ middleOccurrences p.circle Sigma.fst :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
    rw [hci] at hm
    exact Finset.notMem_empty _ hm
  simp [weightedMiddleTotal, hsm, hcm]

/-- Nonzero encoded overlaps without exceptional classes are only the
zero-, one-, or two-block cases. In particular no long zero-cut case is
silently assumed by the reconstruction count. -/
theorem arity_le_two_of_no_exceptional {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0)
    (hs : exceptionalSquares p = ∅) (hc : exceptionalCircles p = ∅) : k ≤ 2 := by
  have hbase := trace_boundary_middle_baseline ts d p h
  rw [weightedMiddleTotal_eq_zero_of_no_exceptional p hs hc] at hbase
  omega

theorem arity_le_two_of_exceptional_weight_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0)
    (hzero : 2 * (exceptionalSquares p).card + (exceptionalCircles p).card = 0) : k ≤ 2 := by
  have hs : (exceptionalSquares p).card = 0 := by omega
  have hc : (exceptionalCircles p).card = 0 := by omega
  exact arity_le_two_of_no_exceptional ts d p h (Finset.card_eq_zero.mp hs)
    (Finset.card_eq_zero.mp hc)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
