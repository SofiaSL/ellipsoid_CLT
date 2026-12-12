import graph.exceptional.zero
import quantitative.graph_degree_growth
import graph.small_coefficient_word_budget
import graph.unrestricted_wick_pairing_count

/-!
# Count budget

This module collects the following parts, each in its own section:

- `bias_occurrences`: The linear exceptional-occurrence budget for scalar Wick reconstruction
- `coefficient_budget`: Coefficient budgets for scalar trace means
- `count_budget`: Uniform scalar counting budgets
-/

/-! ## `bias_occurrences` -/

section

/-! # The linear exceptional-occurrence budget for scalar Wick reconstruction

Each exceptional class has precisely one first and one last occurrence. Its
other occurrences already contribute to the exact dimensional deficit.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private theorem exceptional_endpoint_card_le {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k)
    (hinj : ∀ a b, block a = block b → r.r a b → a = b)
    (endpoint : Quotient r → Fin k) :
    ((exceptionalOccurrences r block).filter
      fun a => block a = endpoint (Quotient.mk r a)).card ≤ (exceptionalClasses r block).card := by
  classical
  let S := (exceptionalOccurrences r block).filter fun a => block a = endpoint (Quotient.mk r a)
  let F (a : S) : exceptionalClasses r block :=
    ⟨Quotient.mk r a.val, (Finset.mem_filter.mp (Finset.mem_filter.mp a.property).1).2⟩
  have hF : Function.Injective F := by
    intro a b hab
    have he : Quotient.mk r a.val = Quotient.mk r b.val := congrArg Subtype.val hab
    apply Subtype.ext
    exact hinj _ _ (((Finset.mem_filter.mp a.property).2.trans (congrArg endpoint he)).trans
      (Finset.mem_filter.mp b.property).2.symm) (Quotient.exact he)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

/-- The two endpoints of each exceptional class cost at most twice the middle
occurrence count, since each exceptional class contains a middle occurrence. -/
theorem exceptionalOccurrences_card_le_three_middle {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k)
    (hinj : ∀ a b, block a = block b → r.r a b → a = b) :
    (exceptionalOccurrences r block).card ≤ 3 * (middleOccurrences r block).card := by
  classical
  let E := exceptionalOccurrences r block
  let M := middleOccurrences r block
  let F := E.filter fun a => block a = firstAppearance r block (Quotient.mk r a)
  let L := E.filter fun a => block a = lastAppearance r block (Quotient.mk r a)
  have hs : E ⊆ M ∪ F ∪ L := by
    intro a ha
    simp only [Finset.mem_union]
    by_cases hfirst : block a = firstAppearance r block (Quotient.mk r a)
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨ha, hfirst⟩))
    by_cases hlast : block a = lastAppearance r block (Quotient.mk r a)
    · exact Or.inr (Finset.mem_filter.mpr ⟨ha, hlast⟩)
    exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_ne (firstAppearance_le r block a) (Ne.symm hfirst),
      lt_of_le_of_ne (le_lastAppearance r block a) hlast⟩))
  have h₁ := exceptional_endpoint_card_le r block hinj (firstAppearance r block)
  have h₂ := exceptional_endpoint_card_le r block hinj (lastAppearance r block)
  have h₃ := exceptionalClasses_card_le_middleOccurrences r block
  have hu := (Finset.card_le_card hs).trans (Finset.card_union_le (M ∪ F) L)
  have hmf := Finset.card_union_le M F
  change F.card ≤ _ at h₁
  change L.card ≤ _ at h₂
  change _ ≤ M.card at h₃
  change E.card ≤ 3 * M.card
  omega

/-- On a nonzero overlap the full weighted exceptional occurrence count is
linear in arity and deficit. -/
theorem exceptionalOccurrences_weighted_le_three_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((2 * (exceptionalSquareOccurrences p).card +
      (exceptionalCircleOccurrences p).card : ℕ) : ℤ) ≤
      3 * ((k : ℤ) - 2 + 2 * dimensionDeficit ts p) := by
  have hinj {ν : Fin k → ℕ} (r : Setoid (Σ i, Fin (ν i)))
      (hi : ∀ i, ∀ a b : Fin (ν i), r.r ⟨i,a⟩ ⟨i,b⟩ → a = b) :
      ∀ a b, Sigma.fst a = Sigma.fst b → r.r a b → a = b := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hij hab
    change i = j at hij
    subst j
    obtain rfl := hi i a b hab
    rfl
  have hs := exceptionalOccurrences_card_le_three_middle p.square Sigma.fst
    (hinj _ p.square_injective)
  have hc := exceptionalOccurrences_card_le_three_middle p.circle Sigma.fst
    (hinj _ p.circle_injective)
  have hmiddle {ν : Fin k → ℕ} (r : Setoid (Σ i, Fin (ν i))) :
      (middleOccurrences r Sigma.fst).card = ∑ i, (Finset.univ.filter
        (fun b : Fin (ν i) => MiddleAppearance r Sigma.fst (Quotient.mk r ⟨i,b⟩) i)).card := by
    classical
    rw [show (middleOccurrences r Sigma.fst).card =
      ∑ a : Σ i, Fin (ν i), if MiddleAppearance r Sigma.fst (Quotient.mk r a) a.1 then 1 else 0 by
      simpa only [middleOccurrences, Nat.cast_id] using
        (Finset.sum_boole (R := ℕ) (fun a : Σ i, Fin (ν i) =>
          MiddleAppearance r Sigma.fst (Quotient.mk r a) a.1) Finset.univ).symm]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Nat.cast_id] using Finset.sum_boole (R := ℕ)
      (fun b : Fin (ν i) => MiddleAppearance r Sigma.fst (Quotient.mk r ⟨i,b⟩) i) Finset.univ
  rw [hmiddle] at hs hc
  change (exceptionalSquareOccurrences p).card ≤ 3 * ∑ i, (middleSquares p i).card at hs
  change (exceptionalCircleOccurrences p).card ≤ 3 * ∑ i, (middleCircles p i).card at hc
  rw [← weightedMiddleTotal_eq_deficit ts d p h]
  have hw : weightedMiddleTotal p = 2 * (∑ i, (middleSquares p i).card) +
      ∑ i, (middleCircles p i).card := by
    simp only [weightedMiddleTotal, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hw]
  exact_mod_cast (show 2 * (exceptionalSquareOccurrences p).card + (exceptionalCircleOccurrences p).card ≤
    3 * (2 * (∑ i, (middleSquares p i).card) + ∑ i, (middleCircles p i).card) by omega)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `coefficient_budget` -/

section

/-!
# Coefficient budgets for scalar trace means

The scalar mean has a full inverse-dimension factor for a positive integer
loss of dimension. The intrinsic variance-normalized coefficient bound lets
us spend half of that factor on all word coefficients, uniformly over the
allowed semicircle arities. This is only coefficient bookkeeping; the actual
nonideal-overlap count must still be proved.
-/

open Filter Topology Asymptotics
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.NormalizedCoefficients

open Quantitative ProperRecursion NonnegativeMoments

end EllipsoidFitting.Graph.NormalizedCoefficients

end

/-! ## `count_budget` -/

section

/-!
# Uniform scalar counting budgets

A fixed power of the label pool, with a quadratic arity exponent, is smaller
than any fixed positive dimension power in the allowed scalar-arity window.
This is numerical bookkeeping only: the actual reconstruction count must be
proved separately.
-/

open Filter Topology Asymptotics
open scoped Classical

namespace EllipsoidFitting.Graph.NormalizedCoefficients

open Quantitative

end EllipsoidFitting.Graph.NormalizedCoefficients

end
