import graph.first.reuse
import graph.scalar.count_budget
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.exceptional.physical_budget
import graph.regular.aspect_damping

/-!
# Deficit exceptional tag

This module collects the following parts, each in its own section:

- `source_square_cost`: Disjoint actual square images pay contained source costs
- `deficit_exceptional_tag`: Actual bounded exceptional tags for a fixed deficit
-/

/-! ## `source_square_cost` -/

section

/-!
# Disjoint actual square images pay contained source costs

Different F source times cannot use the same quotient square class. If all
source rows occur in a common receiver, their disjoint actual label images
bound the SUM of source square counts by the receiver square count.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Every positive source coordinate is present in the specified receiver. -/
def SourceFullyReused {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) : Prop :=
  ∀ b c, 0 < (τ i).index b c → CoordinateReusedAt p i b c j

/-- A least later positive-coordinate reuse is unique. -/
theorem first_reuse_receiver_unique {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j j' : Fin k)
    (hij : i < j) (hij' : i < j')
    (hmin : NoIntermediateReuse p i j) (hmin' : NoIntermediateReuse p i j')
    (hshare : ∃ b c, 0 < (τ i).index b c ∧ CoordinateReusedAt p i b c j)
    (hshare' : ∃ b c, 0 < (τ i).index b c ∧ CoordinateReusedAt p i b c j') :
    j = j' := by
  apply le_antisymm
  · by_contra hn
    have hj'j : j' < j := lt_of_not_ge hn
    obtain ⟨b, c, hp, hre⟩ := hshare'
    exact hmin j' hij' hj'j b c hp hre
  · by_contra hn
    have hjj' : j < j' := lt_of_not_ge hn
    obtain ⟨b, c, hp, hre⟩ := hshare
    exact hmin' j hij hjj' b c hp hre

/-- The source-row injections are disjoint because quotient squares have
one first appearance. This counts all rows rather than one ticket per source. -/
theorem F_sources_square_sum_le_receiver {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (j : Fin k) (sources : Finset (Fin k))
    (hF : ∀ i ∈ sources, FirstBlockStep p i)
    (hsquare : ∀ i ∈ sources, ∀ b : Fin (τ i).squares,
      ∃ b' : Fin (τ j).squares,
        Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩) :
    (∑ i ∈ sources, (τ i).squares) ≤ (τ j).squares := by
  classical
  let f : (Σ i : sources, Fin (τ i.val).squares) → Fin (τ j).squares :=
    fun x => (hsquare x.1.val x.1.property x.2).choose
  have hf : Function.Injective f := by
    rintro ⟨⟨i, hi⟩, b⟩ ⟨⟨i', hi'⟩, b'⟩ hab
    have hclasses : Quotient.mk p.square ⟨i, b⟩ = Quotient.mk p.square ⟨i', b'⟩ :=
      (hsquare i hi b).choose_spec.symm.trans
        ((congrArg (fun a => Quotient.mk p.square ⟨j, a⟩) hab).trans
          (hsquare i' hi' b').choose_spec)
    have hfirst := congrArg (firstAppearance p.square Sigma.fst) hclasses
    change squareFirst p ⟨i, b⟩ = squareFirst p ⟨i', b'⟩ at hfirst
    rw [(hF i hi).1 b, (hF i' hi').1 b'] at hfirst
    subst i'
    have hb := p.square_injective i b b' (Quotient.exact hclasses)
    subst b'
    rfl
  have hcard : (∑ i : sources, (τ i.val).squares) ≤ (τ j).squares := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using
      Fintype.card_le_of_injective f hf
  rwa [Finset.sum_coe_sort sources (fun i => (τ i).squares)] at hcard

/-- Containment of positive coordinates includes every source square,
because encoded square vertices are never isolated. -/
theorem contained_F_source_cost_le_receiver {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (j : Fin k) (sources : Finset (Fin k))
    (hF : ∀ i ∈ sources, FirstBlockStep p i)
    (hcontain : ∀ i ∈ sources, SourceFullyReused p i j) :
    (∑ i ∈ sources, (ts i).cost) ≤ (ts j).cost := by
  have hc := F_sources_square_sum_le_receiver p j sources hF (by
    intro i hi b
    obtain ⟨c, hc⟩ := Cactus.encode_square_not_isolated (ts i) b
    obtain ⟨b', c', _, hs, _⟩ := hcontain i hi b c (Nat.pos_of_ne_zero hc)
    exact ⟨b', hs⟩)
  simpa only [FramedShape.toShape_squares, Cactus.encode_squares] using hc

/-- Partitioning by the actual receiver preserves the stronger cost budget.
No independent source-times are charged after their square images are grouped. -/
theorem contained_F_source_cost_sum_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (sources targets : Finset (Fin k)) (receiver : Fin k → Fin k)
    (htarget : ∀ i ∈ sources, receiver i ∈ targets)
    (hF : ∀ i ∈ sources, FirstBlockStep p i)
    (hcontain : ∀ i ∈ sources, SourceFullyReused p i (receiver i)) :
    (∑ i ∈ sources, (ts i).cost) ≤ ∑ j ∈ targets, (ts j).cost := by
  classical
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := sources) (t := targets) (g := receiver) htarget (fun i => (ts i).cost)
  rw [← hpart]
  apply Finset.sum_le_sum
  intro j _
  apply contained_F_source_cost_le_receiver ts p j (sources.filter (fun i => receiver i = j))
  · intro i hi
    exact hF i (Finset.mem_filter.mp hi).1
  · intro i hi
    obtain ⟨his, hij⟩ := Finset.mem_filter.mp hi
    simpa only [hij] using hcontain i his

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `deficit_exceptional_tag` -/

section

/-!
# Actual bounded exceptional tags for a fixed deficit

Every nonzero coordinate Wick witness has the proved exceptional-occurrence
capacity. The bounded tag records precisely its two restricted vertex
partitions, and its regular-row budget is fixed by the recorded square subset.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable def deficitExceptionalBudget (k r : ℕ) : ℕ := min k 3 * (k + 2 * r)

abbrev DeficitExceptionalTag {k : ℕ} (ts : Fin k → DerivationTree) (r : ℕ) :=
  BoundedExceptionalTags
    (SquareOccurrence (fun i => (Cactus.encode (ts i)).toShape))
    (CircleOccurrence (fun i => (Cactus.encode (ts i)).toShape))
    (deficitExceptionalBudget k r)

/-- This forgetful map retains the actual restricted setoids and only removes
proofs that their physical occurrence subsets fit the deficit budget. -/
def forgetDeficitExceptionalTag {k : ℕ} (ts : Fin k → DerivationTree) (r : ℕ)
    (E : DeficitExceptionalTag ts r) :
    ExceptionalPartitionRecord (SquareOccurrence (fun i => (Cactus.encode (ts i)).toShape)) ×
      ExceptionalPartitionRecord (CircleOccurrence (fun i => (Cactus.encode (ts i)).toShape)) :=
  (⟨E.1.1.val, E.1.2⟩, ⟨E.2.1.val, E.2.2⟩)

theorem deficitWick_exceptionalOccurrences_le {k : ℕ}
    (ts : Fin k → DerivationTree) {d : ℕ} (hd : 0 < d) (r : ℕ)
    (P : DeficitWickFamily ts r) :
    (exceptionalSquareOccurrences P.1.val).card +
      (exceptionalCircleOccurrences P.1.val).card ≤ deficitExceptionalBudget k r := by
  have hM := overlapMoment_ne_zero_of_witness ts hd P.1.val P.2
  have hnonneg := dimensionDeficit_nonneg ts d P.1.val hM
  have hr : (dimensionDeficit ts P.1.val).toNat = r := (Finset.mem_filter.mp P.1.property).2
  have he : dimensionDeficit ts P.1.val = (r : ℤ) := by omega
  have hbase := exceptionalOccurrences_card_le_deficit ts d P.1.val hM
  rw [he] at hbase
  have hsharp := exceptionalOccurrences_weighted_le_three_deficit ts d P.1.val hM
  rw [he] at hsharp
  have hsq : (0 : ℤ) ≤ ((exceptionalSquareOccurrences P.1.val).card : ℤ) := by positivity
  push_cast at hsharp hbase
  have hgen : ((exceptionalSquareOccurrences P.1.val).card : ℤ) +
      (exceptionalCircleOccurrences P.1.val).card ≤ (k : ℤ) * (k + 2 * (r : ℤ)) := by
    nlinarith only [hbase, (show (0 : ℤ) ≤ k by positivity)]
  unfold deficitExceptionalBudget
  rcases le_total k 3 with hk | hk
  · rw [min_eq_left hk]
    exact_mod_cast hgen
  · rw [min_eq_right hk]
    exact_mod_cast (show ((exceptionalSquareOccurrences P.1.val).card : ℤ) +
      (exceptionalCircleOccurrences P.1.val).card ≤ 3 * (k + 2 * (r : ℤ)) by omega)

/-- The bounded outer tag is built from the actual exceptional subsets and
actual restricted setoids, without an independent cut choice. -/
noncomputable def deficitExceptionalTag {k : ℕ}
    (ts : Fin k → DerivationTree) {d : ℕ} (hd : 0 < d) (r : ℕ)
    (P : DeficitWickFamily ts r) : DeficitExceptionalTag ts r := by
  have hsum := deficitWick_exceptionalOccurrences_le ts hd r P
  exact
    (⟨⟨exceptionalSquareOccurrences P.1.val, by omega⟩,
      Setoid.comap Subtype.val P.1.val.square⟩,
    ⟨⟨exceptionalCircleOccurrences P.1.val, by omega⟩,
      Setoid.comap Subtype.val P.1.val.circle⟩)

theorem forget_deficitExceptionalTag {k : ℕ}
    (ts : Fin k → DerivationTree) {d : ℕ} (hd : 0 < d) (r : ℕ)
    (P : DeficitWickFamily ts r) :
    forgetDeficitExceptionalTag ts r (deficitExceptionalTag ts hd r P) =
      (exceptionalPartitionRecord P.1.val.square Sigma.fst,
        exceptionalPartitionRecord P.1.val.circle Sigma.fst) := rfl

noncomputable def boundedTagRegularBudget {k : ℕ}
    (ts : Fin k → DerivationTree) (r : ℕ) (E : DeficitExceptionalTag ts r) : ℕ :=
  ((∑ i, (Cactus.encode (ts i)).toShape.squares) - E.1.1.val.card) / 2

/-- Each actual fixed-deficit tag fixes the earlier-row exponent exactly. -/
theorem boundedTagRegularBudget_eq_earlier {k : ℕ}
    (ts : Fin k → DerivationTree) {d : ℕ} (hd : 0 < d) (r : ℕ)
    (P : DeficitWickFamily ts r) :
    boundedTagRegularBudget ts r (deficitExceptionalTag ts hd r P) =
      (earlierRegularSquareOccurrences P.1.val).card := by
  have hM := overlapMoment_ne_zero_of_witness ts hd P.1.val P.2
  have hsplit := twice_earlierRegularSquareOccurrences_add_exceptional ts d P.1.val hM
  change ((∑ i, (Cactus.encode (ts i)).toShape.squares) -
    (exceptionalSquareOccurrences P.1.val).card) / 2 = _
  omega

/-- The tag's regular exponent is paid by the actual square-class aspect
weight of every witness represented by that tag. -/
theorem boundedTagRegularBudget_le_squareClasses {k : ℕ}
    (ts : Fin k → DerivationTree) {d : ℕ} (hd : 0 < d) (r : ℕ)
    (P : DeficitWickFamily ts r) :
    boundedTagRegularBudget ts r (deficitExceptionalTag ts hd r P) ≤
      Nat.card (Quotient P.1.val.square) := by
  rw [boundedTagRegularBudget_eq_earlier]
  exact earlierRegularSquareOccurrences_card_le_squareClasses ts d P.1.val
    (overlapMoment_ne_zero_of_witness ts hd P.1.val P.2)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
