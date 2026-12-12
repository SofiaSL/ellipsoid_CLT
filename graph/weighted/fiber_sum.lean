import graph.deficit_exceptional_tag
import graph.regular.aspect_damping
import Mathlib.Data.Sigma.Basic

/-!
# Fiber sum

This module collects the following parts, each in its own section:

- `source_cost`: The actual weighted cost of exceptional F sources
- `fiber_sum`: Aspect-weighted summation over actual finite encoding fibers
-/

/-! ## `source_cost` -/

section

/-!
# The actual weighted cost of exceptional F sources

Partial first reuses spend actual FirstGap witnesses at S blocks. Contained
sources have disjoint actual square images inside each receiver, so their
total source cost is bounded before the receiver size cap is applied.
The resulting bad-F cost budget is ten receiving-square caps per deficit.
This is a weighted source budget, not a high-moment decoder assumption.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Actual sources whose canonical first reuse omits a positive coordinate. -/
noncomputable def partialFirstReuseSources {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) : Finset (Fin k) :=
  Finset.univ.filter (fun i => FirstBlockStep p i ∧
    ¬SourceFullyReused p i (firstReuseReceiver ts d p h i))

/-- Actual fully contained first reuses whose receiving block is not R. -/
noncomputable def containedNonRFirstReuseSources {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) : Finset (Fin k) :=
  Finset.univ.filter (fun i => FirstBlockStep p i ∧
    SourceFullyReused p i (firstReuseReceiver ts d p h i) ∧
    ¬LastBlockStep p (firstReuseReceiver ts d p h i))

/-- Actual canonical strict-larger R first receivers. -/
noncomputable def strictRFirstReuseCostSources {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) : Finset (Fin k) :=
  Finset.univ.filter (fun i => FirstBlockStep p i ∧
    LastBlockStep p (firstReuseReceiver ts d p h i) ∧
    (ts i).cost < (ts (firstReuseReceiver ts d p h i)).cost)

theorem firstReuseReceiver_middle_of_not_last {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hF : FirstBlockStep p i)
    (hnotR : ¬LastBlockStep p (firstReuseReceiver ts d p h i)) :
    MiddleBlockStep p (firstReuseReceiver ts d p h i) := by
  obtain ⟨hij, _, hshare⟩ := firstReuseReceiver_spec ts d p h i hF
  exact ⟨firstSquareCharge_not_F p i _ hij
    (firstSquareCharge_of_shared_F p i _ hF hshare), hnotR⟩

/-- Partial canonical reuses have actual first-time witnesses at an S step. -/
theorem partialFirstReuseSources_gap {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k)
    (hi : i ∈ partialFirstReuseSources ts d p h) :
    FirstBlockStep p i ∧
      MiddleBlockStep p (firstReuseReceiver ts d p h i) ∧
      FirstGapWitness p i (firstReuseReceiver ts d p h i) := by
  classical
  obtain ⟨hF, hmiss⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨hij, hmin, hshare⟩ := firstReuseReceiver_spec ts d p h i hF
  have hex : ∃ b c, 0 < (Cactus.encode (ts i)).toShape.index b c ∧
      ¬CoordinateReusedAt p i b c (firstReuseReceiver ts d p h i) := by
    unfold SourceFullyReused at hmiss
    push Not at hmiss
    exact hmiss
  have hgap := partial_first_reuse_has_gap ts d p h i
    (firstReuseReceiver ts d p h i) hF hij hmin hshare hex
  have hnR : ¬LastBlockStep p (firstReuseReceiver ts d p h i) := by
    intro hR
    have hw := lastBlock_middle_weight_le_one p (firstReuseReceiver ts d p h i) hR
    omega
  exact ⟨hF, firstReuseReceiver_middle_of_not_last ts d p h i hF hnR, hgap.2⟩

/-- Only actual S-middle vertices pay for first-gap sources. -/
theorem firstGap_sources_card_le_middleStepWeight {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (sources : Finset (Fin k))
    (hcharge : ∀ i ∈ sources, ∃ j, MiddleBlockStep p j ∧ FirstGapWitness p i j) :
    sources.card ≤ middleStepWeight p := by
  classical
  let S := Finset.univ.filter (MiddleBlockStep p)
  let fiber := fun j => sources.filter (fun i => FirstGapWitness p i j)
  have hsub : sources ⊆ S.biUnion fiber := by
    intro i hi
    obtain ⟨j, hj, hgap⟩ := hcharge i hi
    exact Finset.mem_biUnion.mpr ⟨j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
      Finset.mem_filter.mpr ⟨hi, hgap⟩⟩
  calc
    sources.card ≤ (S.biUnion fiber).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ S, (fiber j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ S, (2 * (middleSquares p j).card + (middleCircles p j).card) := by
      apply Finset.sum_le_sum
      intro j _
      have hc := firstGapWitness_charge_count p j (fiber j)
        (fun i hi => (Finset.mem_filter.mp hi).2)
      omega
    _ = middleStepWeight p := by
      simp only [S, middleStepWeight, Finset.sum_filter]

/-- The number of partial F sources has no receiver-size multiplier. -/
theorem partialFirstReuseSources_card_le_four_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((partialFirstReuseSources ts d p h).card : ℤ) ≤ 4 * dimensionDeficit ts p := by
  have hc : ((partialFirstReuseSources ts d p h).card : ℤ) ≤ middleStepWeight p := by
    exact_mod_cast firstGap_sources_card_le_middleStepWeight p
      (partialFirstReuseSources ts d p h) (by
        intro i hi
        obtain ⟨_, hS, hgap⟩ := partialFirstReuseSources_gap ts d p h i hi
        exact ⟨firstReuseReceiver ts d p h i, hS, hgap⟩)
  exact hc.trans (middleStepWeight_le_four_deficit ts d p h)

/-- Partial sources spend at most four square caps per deficit in total cost. -/
theorem partialFirstReuseSources_cost_le_four_deficit {k T : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T) :
    ((∑ i ∈ partialFirstReuseSources ts d p h, (ts i).cost : ℕ) : ℤ) ≤
      4 * (T : ℤ) * dimensionDeficit ts p := by
  have hn : (∑ i ∈ partialFirstReuseSources ts d p h, (ts i).cost) ≤
      T * (partialFirstReuseSources ts d p h).card := by
    calc
      _ ≤ ∑ _i ∈ partialFirstReuseSources ts d p h, T :=
        Finset.sum_le_sum (fun i _ => hsize i)
      _ = _ := by simp [Nat.mul_comm]
  have hi : ((∑ i ∈ partialFirstReuseSources ts d p h, (ts i).cost : ℕ) : ℤ) ≤
      (T : ℤ) * ((partialFirstReuseSources ts d p h).card : ℤ) := by exact_mod_cast hn
  have hc := partialFirstReuseSources_card_le_four_deficit ts d p h
  have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg T : (0 : ℤ) ≤ T)
  nlinarith

/-- Contained non-R sources pay the total receiving cost, with no extra
source-size factor. Their receivers are actual S blocks. -/
theorem containedNonRFirstReuseSources_cost_le_two_deficit {k T : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T) :
    ((∑ i ∈ containedNonRFirstReuseSources ts d p h, (ts i).cost : ℕ) : ℤ) ≤
      2 * (T : ℤ) * dimensionDeficit ts p := by
  classical
  let sources := containedNonRFirstReuseSources ts d p h
  let receiver := firstReuseReceiver ts d p h
  let targets := sources.image receiver
  have htarget : ∀ i ∈ sources, receiver i ∈ targets := by
    intro i hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hF : ∀ i ∈ sources, FirstBlockStep p i := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2.1
  have hcontain : ∀ i ∈ sources, SourceFullyReused p i (receiver i) := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2.2.1
  have hS : ∀ j ∈ targets, MiddleBlockStep p j := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact firstReuseReceiver_middle_of_not_last ts d p h i (hF i hi)
      (Finset.mem_filter.mp hi).2.2.2
  have htNat : targets.card ≤ middleStepCount p := by
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS j hj⟩
  have hcostNat : (∑ i ∈ sources, (ts i).cost) ≤ T * targets.card := by
    calc
      _ ≤ ∑ j ∈ targets, (ts j).cost :=
        contained_F_source_cost_sum_le ts p sources targets receiver htarget hF hcontain
      _ ≤ ∑ _j ∈ targets, T := Finset.sum_le_sum (fun j _ => hsize j)
      _ = _ := by simp [Nat.mul_comm]
  have hcost : ((∑ i ∈ sources, (ts i).cost : ℕ) : ℤ) ≤
      (T : ℤ) * (targets.card : ℤ) := by exact_mod_cast hcostNat
  have ht : (targets.card : ℤ) ≤ middleStepCount p := by exact_mod_cast htNat
  have hg := middleStepCount_le_twice_deficit ts d p h
  have hm := mul_le_mul_of_nonneg_left (ht.trans hg)
    (Nat.cast_nonneg T : (0 : ℤ) ≤ T)
  change ((∑ i ∈ sources, (ts i).cost : ℕ) : ℤ) ≤ _
  nlinarith

/-- Strict-larger R sources fit disjoint source-square images into each
LastGap-charged receiver, so total cost uses four square caps per deficit. -/
theorem strictRFirstReuseCostSources_cost_le_four_deficit {k T : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T) :
    ((∑ i ∈ strictRFirstReuseCostSources ts d p h, (ts i).cost : ℕ) : ℤ) ≤
      4 * (T : ℤ) * dimensionDeficit ts p := by
  classical
  let sources := strictRFirstReuseCostSources ts d p h
  let receiver := firstReuseReceiver ts d p h
  let targets := sources.image receiver
  have htarget : ∀ i ∈ sources, receiver i ∈ targets := by
    intro i hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hF : ∀ i ∈ sources, FirstBlockStep p i := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2.1
  have hcontain : ∀ i ∈ sources, SourceFullyReused p i (receiver i) := by
    intro i hi
    obtain ⟨hij, hmin, hshare⟩ := firstReuseReceiver_spec ts d p h i (hF i hi)
    exact first_reuse_R_contains_source ts d p h i (receiver i) hij (hF i hi)
      (Finset.mem_filter.mp hi).2.2.1 hmin hshare
  have hcharge : ∀ j ∈ targets, ∃ s, MiddleBlockStep p s ∧ LastGapWitness p j s := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hij, hmin, hshare⟩ := firstReuseReceiver_spec ts d p h i (hF i hi)
    obtain ⟨s, _, _, hS, hgap⟩ := strict_size_R_receiver_has_last_gap ts d p h i
      (receiver i) (hF i hi) (Finset.mem_filter.mp hi).2.2.1 hij hmin hshare
      (Finset.mem_filter.mp hi).2.2.2
    exact ⟨s, hS, hgap⟩
  have hcostNat : (∑ i ∈ sources, (ts i).cost) ≤ T * targets.card := by
    calc
      _ ≤ ∑ j ∈ targets, (ts j).cost :=
        contained_F_source_cost_sum_le ts p sources targets receiver htarget hF hcontain
      _ ≤ ∑ _j ∈ targets, T := Finset.sum_le_sum (fun j _ => hsize j)
      _ = _ := by simp [Nat.mul_comm]
  have hcost : ((∑ i ∈ sources, (ts i).cost : ℕ) : ℤ) ≤
      (T : ℤ) * (targets.card : ℤ) := by exact_mod_cast hcostNat
  have ht := lastGap_targets_card_le_four_deficit ts d p h targets hcharge
  have hm := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg T : (0 : ℤ) ≤ T)
  change ((∑ i ∈ sources, (ts i).cost : ℕ) : ℤ) ≤ _
  nlinarith

theorem weightedSource_sum_union_le {α : Type*} [DecidableEq α]
    (S T : Finset α) (w : α → ℕ) :
    (∑ i ∈ S ∪ T, w i) ≤ (∑ i ∈ S, w i) + ∑ i ∈ T, w i := by
  have hh := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := w)
  omega

/-- The original actual exceptional source set has total source cost at
most ten receiving-square caps per deficit. In particular no squared graph
budget is introduced by multiplying source count and source size. -/
theorem exceptionalFirstReuseSources_cost_le_ten_deficit {k T : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T) :
    ((∑ i ∈ exceptionalFirstReuseSources ts p, (ts i).cost : ℕ) : ℤ) ≤
      10 * (T : ℤ) * dimensionDeficit ts p := by
  classical
  let P := partialFirstReuseSources ts d p h
  let C := containedNonRFirstReuseSources ts d p h
  let R := strictRFirstReuseCostSources ts d p h
  have hsub : exceptionalFirstReuseSources ts p ⊆ (P ∪ C) ∪ R := by
    intro i hi
    obtain ⟨hF, j, hij, hmin, hshare, hbad⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hiρ, hminρ, hshareρ⟩ := firstReuseReceiver_spec ts d p h i hF
    have hjρ := first_reuse_receiver_unique p i j (firstReuseReceiver ts d p h i)
      hij hiρ hmin hminρ hshare hshareρ
    rw [hjρ] at hbad
    by_cases hfull : SourceFullyReused p i (firstReuseReceiver ts d p h i)
    · by_cases hR : LastBlockStep p (firstReuseReceiver ts d p h i)
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF, hR,
          hbad.resolve_left (not_not.mpr hR)⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF, hfull, hR⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF, hfull⟩
  have hn : (∑ i ∈ exceptionalFirstReuseSources ts p, (ts i).cost) ≤
      (∑ i ∈ P, (ts i).cost) + (∑ i ∈ C, (ts i).cost) + ∑ i ∈ R, (ts i).cost := by
    have hsubsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => Nat.zero_le (ts i).cost)
    have hu := weightedSource_sum_union_le (P ∪ C) R (fun i => (ts i).cost)
    have hv := weightedSource_sum_union_le P C (fun i => (ts i).cost)
    omega
  have hi : ((∑ i ∈ exceptionalFirstReuseSources ts p, (ts i).cost : ℕ) : ℤ) ≤
      ((∑ i ∈ P, (ts i).cost : ℕ) : ℤ) + ((∑ i ∈ C, (ts i).cost : ℕ) : ℤ) +
        ((∑ i ∈ R, (ts i).cost : ℕ) : ℤ) := by exact_mod_cast hn
  have hp := partialFirstReuseSources_cost_le_four_deficit ts d p h hsize
  have hc := containedNonRFirstReuseSources_cost_le_two_deficit ts d p h hsize
  have hr := strictRFirstReuseCostSources_cost_le_four_deficit ts d p h hsize
  change ((∑ i ∈ P, (ts i).cost : ℕ) : ℤ) ≤ _ at hp
  change ((∑ i ∈ C, (ts i).cost : ℕ) : ℤ) ≤ _ at hc
  change ((∑ i ∈ R, (ts i).cost : ℕ) : ℤ) ≤ _ at hr
  nlinarith

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `fiber_sum` -/

section

/-!
# Aspect-weighted summation over actual finite encoding fibers

The regular-row budget is fixed by the exceptional tag. This lemma cancels
the complete two-valued star multiplicity inside each fiber before summing
over those tags. The fiber count remains an explicit hypothesis.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem sum_weighted_fibers_le {X T : Type*} [Fintype X] [Fintype T]
    (tag : X → T) (R : T → ℕ) (N : X → ℕ) {z M : ℝ}
    (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2) (hM : 0 ≤ M)
    (hR : ∀ x, R (tag x) ≤ N x)
    (hcard : ∀ t, (Nat.card {x : X // tag x = t} : ℝ) ≤ M * 2 ^ R t) :
    (∑ x : X, z ^ N x) ≤ (Fintype.card T : ℝ) * M := by
  classical
  have hfiber (t : T) : (∑ x : {x : X // tag x = t}, z ^ N x.val) ≤ M := by
    have hx (x : {x : X // tag x = t}) : R t ≤ N x.val := by
      simpa only [x.property] using hR x.val
    calc
      _ ≤ ∑ _x : {x : X // tag x = t}, z ^ R t :=
        Finset.sum_le_sum (fun x _ => pow_le_pow_of_le_one hz (by linarith) (hx x))
      _ = (Nat.card {x : X // tag x = t} : ℝ) * z ^ R t := by simp
      _ ≤ (M * 2 ^ R t) * z ^ R t :=
        mul_le_mul_of_nonneg_right (hcard t) (pow_nonneg hz _)
      _ = M * ((2 : ℝ) ^ R t * z ^ R t) := by ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left
        (by simpa only [mul_comm] using regular_aspect_damping hz hzhalf (le_refl (R t))) hM
      _ = M := mul_one _
  calc
    _ = ∑ t : T, ∑ x : {x : X // tag x = t}, z ^ N x.val := by
      rw [← (Equiv.sigmaFiberEquiv tag).sum_comp (fun x => z ^ N x), Fintype.sum_sigma]
      rfl
    _ ≤ ∑ _t : T, M := Finset.sum_le_sum (fun t _ => hfiber t)
    _ = _ := by simp

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
