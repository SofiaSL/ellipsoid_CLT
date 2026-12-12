import graph.overlap.rough_count
import graph.defect_port_cut
import graph.cactus_separator
import graph.partial_matching_contraction

/-!
# Square excess

This module collects the following parts, each in its own section:

- `wick_degree`: Fourier degree at actual exceptional square classes
- `square_excess`: Appearance excess of actual exceptional square classes
-/

/-! ## `wick_degree` -/

section

/-!
# Fourier degree at actual exceptional square classes

Every coordinate contains at most two slots from each block. The complete
Fourier degree at exceptional square classes is four times their actual
occurrence count, hence at most twenty-four times the dimension deficit.
Circle classes are unrestricted throughout.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable local instance exceptionalWickDegreeSquareFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance exceptionalWickDegreeCircleFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

private theorem exceptionalWick_injective_fiber_sum_le {α β : Type*}
    [Fintype α] [DecidableEq β] (f : α → β) (hf : Function.Injective f) (w : α → ℕ)
    (B : ℕ) (hw : ∀ a, w a ≤ B) (b : β) :
    (∑ a : α, if f a = b then w a else 0) ≤ B := by
  classical
  by_cases h : ∃ a, f a = b
  · obtain ⟨a, ha⟩ := h
    calc
      _ = w a := by
        rw [Finset.sum_eq_single a]
        · simp only [ha, ite_true]
        · intro a' _ hne
          have hh : f a' ≠ b := by
            intro hh
            exact hne (hf (hh.trans ha.symm))
          simp only [hh, ite_false]
        · simp
      _ ≤ B := hw a
  · have hh : ∀ a, f a ≠ b := by simpa only [not_exists] using h
    simp only [hh, ite_false, Finset.sum_const_zero, Nat.zero_le]

/-- At most one incidence of a fixed block belongs to a fixed quotient
coordinate, by both within-block vertex injections. -/
theorem overlapCoordinateTotal_le_index_cap_mul_arity {k B : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (hindex : ∀ i b c, (τ i).index b c ≤ B) (q : OverlapCoordinate p) :
    overlapCoordinateTotal p q ≤ B * k := by
  classical
  have hinj (i : Fin k) : Function.Injective
      (fun a : Fin (τ i).squares × Fin (τ i).circles =>
        overlapCoordinateOf p ⟨i, a⟩) := by
    intro a b hab
    apply Prod.ext
    · exact p.square_injective i a.1 b.1
        (Quotient.exact (congrArg Prod.fst hab))
    · exact p.circle_injective i a.2 b.2
        (Quotient.exact (congrArg Prod.snd hab))
  calc
    _ = ∑ i : Fin k, ∑ a : Fin (τ i).squares × Fin (τ i).circles,
        if overlapCoordinateOf p ⟨i, a⟩ = q then (τ i).index a.1 a.2 else 0 := by
      simp only [overlapCoordinateTotal, overlapCoordinateDegree, Fintype.sum_sigma]
    _ ≤ ∑ _i : Fin k, B := by
      apply Finset.sum_le_sum
      intro i _
      exact exceptionalWick_injective_fiber_sum_le _ (hinj i)
        (fun a => (τ i).index a.1 a.2) B (fun a => hindex i a.1 a.2) q
    _ = B * k := by simp [Nat.mul_comm]

/-- Summing out the circle quotient leaves precisely the incidences of one
square class, including incidences with zero Fourier degree. -/
theorem sum_circle_overlapCoordinateTotal {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Quotient p.square) :
    (∑ C : Quotient p.circle, overlapCoordinateTotal p (s, C)) =
      ∑ a : OverlapIncidence τ,
        if Quotient.mk p.square ⟨a.1, a.2.1⟩ = s then
          (τ a.1).index a.2.1 a.2.2 else 0 := by
  classical
  unfold overlapCoordinateTotal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hs : Quotient.mk p.square ⟨a.1, a.2.1⟩ = s
  · simp [overlapCoordinateDegree, overlapCoordinateOf, Prod.mk.injEq, hs]
  · simp [overlapCoordinateDegree, overlapCoordinateOf, Prod.mk.injEq, hs]

/-- Total degree on an actual set of square classes counts exactly the row
degrees of their original occurrences. -/
theorem sum_overlapCoordinateTotal_square_set {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (S : Finset (Quotient p.square)) :
    (∑ s ∈ S, ∑ C : Quotient p.circle, overlapCoordinateTotal p (s, C)) =
      ∑ a : SquareOccurrence τ,
        if Quotient.mk p.square a ∈ S then
          ∑ c : Fin (τ a.1).circles, (τ a.1).index a.2 c else 0 := by
  classical
  calc
    _ = ∑ a : OverlapIncidence τ,
        if Quotient.mk p.square ⟨a.1, a.2.1⟩ ∈ S then
          (τ a.1).index a.2.1 a.2.2 else 0 := by
      simp_rw [sum_circle_overlapCoordinateTotal]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp only [Finset.sum_ite_eq]
    _ = _ := by
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : Quotient.mk p.square ⟨i, b⟩ ∈ S
      · simp only [hb, ite_true]
      · simp only [hb, ite_false, Finset.sum_const_zero]

/-- The exact exceptional-square slot count has no factor from the graph
budget or the trace-boundary circle baseline. -/
theorem exceptional_square_coordinate_degree_sum {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    (∑ s ∈ exceptionalSquares p,
      ∑ C : Quotient p.circle, overlapCoordinateTotal p (s, C)) =
        4 * (exceptionalSquareOccurrences p).card := by
  classical
  rw [sum_overlapCoordinateTotal_square_set]
  calc
    _ = ∑ a : SquareOccurrence (fun i => (Cactus.encode (ts i)).toShape),
        if Quotient.mk p.square a ∈ exceptionalSquares p then 4 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rcases a with ⟨i, b⟩
      have hrow : (∑ c : Fin (Cactus.encode (ts i)).toShape.circles,
          (Cactus.encode (ts i)).toShape.index b c) = 4 :=
        Cactus.encode_row_sum (ts i) b
      exact congrArg (fun n : ℕ =>
        if Quotient.mk p.square ⟨i, b⟩ ∈ exceptionalSquares p then n else 0) hrow
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, smul_eq_mul]
      change (exceptionalSquareOccurrences p).card * 4 = _
      exact Nat.mul_comm _ _

theorem exceptional_square_coordinate_degree_sum_le_deficit {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (∑ s ∈ exceptionalSquares p,
      ∑ C : Quotient p.circle, overlapCoordinateTotal p (s, C)) ≤
        24 * (dimensionDeficit ts p).toNat := by
  rw [exceptional_square_coordinate_degree_sum]
  have hh := exceptionalSquareOccurrences_card_le_six_deficit ts d p h
  have hnat : (exceptionalSquareOccurrences p).card ≤
      6 * (dimensionDeficit ts p).toNat := by
    omega
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `square_excess` -/

section

/-!
# Appearance excess of actual exceptional square classes

The first and last appearances of a class cost no middle occurrence. Every
remaining appearance supplies a different actual middle occurrence. This
gives a deficit budget for the sum of the class appearance counts minus two,
rather than only for the number of classes or all their occurrences.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable local instance exceptionalSquareExcessSquareFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance exceptionalSquareExcessCircleFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

noncomputable def squareClassOccurrenceSet {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Quotient p.square) : Finset (SquareOccurrence τ) :=
  Finset.univ.filter (fun a => Quotient.mk p.square a = s)

/-- A square class has exactly one actual occurrence in every appearance
block; this uses within-block injectivity, not Gaussian nonvanishing. -/
theorem squareClassOccurrenceSet_card {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Quotient p.square) :
    (squareClassOccurrenceSet p s).card =
      (appearanceBlocks p.square Sigma.fst s).card := by
  classical
  let f : squareClassOccurrenceSet p s → appearanceBlocks p.square Sigma.fst s :=
    fun a => ⟨a.val.1, (mem_appearanceBlocks_iff _ _ _ _).mpr
      ⟨a.val, rfl, (Finset.mem_filter.mp a.property).2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ hab
      have hij : i = j := congrArg Subtype.val hab
      subst j
      have hab' : a = b := p.square_injective i a b
        (Quotient.exact ((Finset.mem_filter.mp ha).2.trans
          (Finset.mem_filter.mp hb).2.symm))
      subst b
      rfl
    · intro i
      obtain ⟨a, hai, has⟩ := (mem_appearanceBlocks_iff _ _ _ _).mp i.property
      exact ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, has⟩⟩, Subtype.ext hai⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective f hf)

/-- The complete row degree of a quotient square depends only on its actual
appearance count, and not on circle identifications. -/
theorem squareClass_coordinate_degree_sum {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (s : Quotient p.square) :
    (∑ C : Quotient p.circle, overlapCoordinateTotal p (s, C)) =
      4 * (appearanceBlocks p.square Sigma.fst s).card := by
  classical
  have hh := sum_overlapCoordinateTotal_square_set p {s}
  simp only [Finset.sum_singleton, Finset.mem_singleton] at hh
  calc
    _ = ∑ a : SquareOccurrence (fun i => (Cactus.encode (ts i)).toShape),
        if Quotient.mk p.square a = s then
          ∑ c : Fin (Cactus.encode (ts a.1)).toShape.circles,
            (Cactus.encode (ts a.1)).toShape.index a.2 c else 0 := hh
    _ = ∑ a : SquareOccurrence (fun i => (Cactus.encode (ts i)).toShape),
        if Quotient.mk p.square a = s then 4 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rcases a with ⟨i, b⟩
      have hrow : (∑ c : Fin (Cactus.encode (ts i)).toShape.circles,
          (Cactus.encode (ts i)).toShape.index b c) = 4 :=
        Cactus.encode_row_sum (ts i) b
      exact congrArg (fun n : ℕ => if Quotient.mk p.square ⟨i, b⟩ = s then n else 0) hrow
    _ = 4 * (squareClassOccurrenceSet p s).card := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, smul_eq_mul]
      change (squareClassOccurrenceSet p s).card * 4 = _
      exact Nat.mul_comm _ _
    _ = _ := by rw [squareClassOccurrenceSet_card]

noncomputable def squareClassMiddleBlocks {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Quotient p.square) : Finset (Fin k) :=
  ((appearanceBlocks p.square Sigma.fst s).erase
    (firstAppearance p.square Sigma.fst s)).erase (lastAppearance p.square Sigma.fst s)

theorem squareClassMiddleBlocks_card {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Quotient p.square) (hs : s ∈ exceptionalSquares p) :
    (squareClassMiddleBlocks p s).card =
      (appearanceBlocks p.square Sigma.fst s).card - 2 := by
  classical
  have hthree : 3 ≤ (appearanceBlocks p.square Sigma.fst s).card :=
    (Finset.mem_filter.mp hs).2
  have hfirst : firstAppearance p.square Sigma.fst s ∈
      appearanceBlocks p.square Sigma.fst s := Finset.min'_mem _ _
  have hlast : lastAppearance p.square Sigma.fst s ∈
      appearanceBlocks p.square Sigma.fst s := Finset.max'_mem _ _
  have hlt : firstAppearance p.square Sigma.fst s <
      lastAppearance p.square Sigma.fst s := by
    simpa only [firstAppearance, lastAppearance] using
      (Finset.min'_lt_max'_of_card (s := appearanceBlocks p.square Sigma.fst s) (by omega))
  have hlast' : lastAppearance p.square Sigma.fst s ∈
      (appearanceBlocks p.square Sigma.fst s).erase
        (firstAppearance p.square Sigma.fst s) :=
    Finset.mem_erase.mpr ⟨ne_of_gt hlt, hlast⟩
  unfold squareClassMiddleBlocks
  rw [Finset.card_erase_of_mem hlast', Finset.card_erase_of_mem hfirst]
  omega

theorem squareClassMiddleBlocks_is_middle {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Quotient p.square) (i : Fin k)
    (hi : i ∈ squareClassMiddleBlocks p s) :
    MiddleAppearance p.square Sigma.fst s i := by
  have hl := (Finset.mem_erase.mp hi).1
  have hf := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  have hm := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
  exact ⟨lt_of_le_of_ne (Finset.min'_le _ _ hm) hf.symm,
    lt_of_le_of_ne (Finset.le_max' _ _ hm) hl⟩

/-- Each appearance after the first and before the last is represented by
a different actual middle square occurrence. There is no arity baseline. -/
theorem exceptional_square_appearance_excess_le_middle_occurrences {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    (∑ s ∈ exceptionalSquares p,
      ((appearanceBlocks p.square Sigma.fst s).card - 2)) ≤
        (middleOccurrences p.square Sigma.fst).card := by
  classical
  have hrep (s : exceptionalSquares p) (i : squareClassMiddleBlocks p s.val) :
      ∃ a : SquareOccurrence τ, a.1 = i.val ∧ Quotient.mk p.square a = s.val := by
    have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp i.property).2).2
    exact (mem_appearanceBlocks_iff _ _ _ _).mp hi
  let f : (Σ s : exceptionalSquares p, squareClassMiddleBlocks p s.val) →
      middleOccurrences p.square Sigma.fst := fun x =>
    ⟨(hrep x.1 x.2).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [(hrep x.1 x.2).choose_spec.1, (hrep x.1 x.2).choose_spec.2]
      exact squareClassMiddleBlocks_is_middle p x.1.val x.2.val x.2.property⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨s, i⟩ ⟨t, j⟩ hij
    have hocc : (hrep s i).choose = (hrep t j).choose := congrArg Subtype.val hij
    have hst : s = t := Subtype.ext
      ((hrep s i).choose_spec.2.symm.trans
        ((congrArg (Quotient.mk p.square) hocc).trans (hrep t j).choose_spec.2))
    subst t
    have hij' : i = j := Subtype.ext
      ((hrep s i).choose_spec.1.symm.trans
        ((congrArg Sigma.fst hocc).trans (hrep s j).choose_spec.1))
    subst j
    rfl
  have hcard : (∑ s : exceptionalSquares p, (squareClassMiddleBlocks p s.val).card) ≤
      (middleOccurrences p.square Sigma.fst).card := by
    simpa only [Fintype.card_sigma, Fintype.card_coe] using
      Fintype.card_le_of_injective f hf
  have heq : (∑ s : exceptionalSquares p,
      ((appearanceBlocks p.square Sigma.fst s.val).card - 2)) =
        ∑ s : exceptionalSquares p, (squareClassMiddleBlocks p s.val).card := by
    apply Finset.sum_congr rfl
    intro s _
    exact (squareClassMiddleBlocks_card p s.val s.property).symm
  rw [← heq] at hcard
  calc
    _ = ∑ s : exceptionalSquares p,
        ((appearanceBlocks p.square Sigma.fst s.val).card - 2) :=
      (Finset.sum_coe_sort (exceptionalSquares p)
        (fun s : Quotient p.square => (appearanceBlocks p.square Sigma.fst s).card - 2)).symm
    _ ≤ _ := hcard

theorem exceptionalExcess_middle_occurrence_card {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    (middleOccurrences p.square Sigma.fst).card = ∑ i, (middleSquares p i).card := by
  classical
  have hh := (Finset.sum_boole (R := ℕ)
    (fun a : SquareOccurrence τ =>
      MiddleAppearance p.square Sigma.fst (Quotient.mk p.square a) a.1)
    Finset.univ).symm
  change (middleOccurrences p.square Sigma.fst).card = _ at hh
  rw [hh, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have hfilter : Finset.univ.filter (fun b : Fin (τ i).squares =>
      MiddleAppearance p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) i) =
        middleSquares p i := by
    ext b
    constructor
    · intro hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    · intro hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
  simpa only [Nat.cast_id, hfilter] using Finset.sum_boole (R := ℕ)
    (fun b : Fin (τ i).squares =>
      MiddleAppearance p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) i) Finset.univ

theorem exceptional_square_appearance_excess_le_twice_deficit {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (∑ s ∈ exceptionalSquares p,
      ((appearanceBlocks p.square Sigma.fst s).card - 2)) ≤
        2 * (dimensionDeficit ts p).toNat := by
  have hx := exceptional_square_appearance_excess_le_middle_occurrences p
  rw [exceptionalExcess_middle_occurrence_card] at hx
  have hm := middleSquares_total_le_twice_deficit ts d p h
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
