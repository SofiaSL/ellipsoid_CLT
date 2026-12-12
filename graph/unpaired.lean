import graph.unmatched_receiver_budget
import graph.weighted.fiber_sum
import graph.small_coefficient_word_budget

/-!
# Unpaired

This module collects the following parts, each in its own section:

- `coefficient_budget`: Actual unmatched coefficient positions
- `cost_budget`: Weighted cost of the unmatched coefficient positions
- `vertex_budget`: Actual unmatched-position budgets from the original vertex cutoff
-/

/-! ## `coefficient_budget` -/

section

/-!
# Actual unmatched coefficient positions

The canonical first-reuse matching leaves at most a deficit-controlled
number of coefficient positions. The bound is also capped by the actual
trace length, so it can be used when the coefficient budget is below one.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem unpairedLastPositions_cost_le_twelve_deficit {k T : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T) :
    ((∑ j ∈ unpairedLastPositions ts d p h, (ts j).cost : ℕ) : ℤ) ≤
      12 * (T : ℤ) * dimensionDeficit ts p := by
  have hb := unpairedLastPositions_cost_le_exceptional_add_middle ts d p h hsize
  have hbInt : ((∑ j ∈ unpairedLastPositions ts d p h, (ts j).cost : ℕ) : ℤ) ≤
      ((∑ i ∈ exceptionalFirstReuseSources ts p, (ts i).cost : ℕ) : ℤ) +
      (T : ℤ) * (middleStepCount p : ℤ) := by exact_mod_cast hb
  have he := exceptionalFirstReuseSources_cost_le_ten_deficit ts d p h hsize
  have hs := middleStepCount_le_twice_deficit ts d p h
  have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg T : (0 : ℤ) ≤ T)
  nlinarith

theorem unpairedLastPositions_card_le_twelve_deficit {k T : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T) :
    ((unpairedLastPositions ts d p h).card : ℤ) ≤
      12 * (T : ℤ) * dimensionDeficit ts p := by
  have hc : ((unpairedLastPositions ts d p h).card : ℤ) ≤
      ((∑ j ∈ unpairedLastPositions ts d p h, (ts j).cost : ℕ) : ℤ) := by
    exact_mod_cast unpairedLastPositions_card_le_cost ts d p h
  exact hc.trans (unpairedLastPositions_cost_le_twelve_deficit ts d p h hsize)

noncomputable def unpairedCoefficientPositions {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) : Finset (Fin k) :=
  Finset.univ \ (goodFirstPositions ts p ∪ pairedLastPositions ts d p h)

theorem unpairedCoefficientPositions_subset {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    unpairedCoefficientPositions ts d p h ⊆
      (exceptionalFirstReuseSources ts p ∪ Finset.univ.filter (MiddleBlockStep p)) ∪
        unpairedLastPositions ts d p h := by
  classical
  intro i hi
  obtain ⟨_, hnot⟩ := Finset.mem_sdiff.mp hi
  have hng : i ∉ goodFirstPositions ts p := fun hg => hnot (Finset.mem_union_left _ hg)
  have hnp : i ∉ pairedLastPositions ts d p h := fun hp => hnot (Finset.mem_union_right _ hp)
  rcases blockStep_trichotomy p i with hF | hR | hS
  · have he : i ∈ exceptionalFirstReuseSources ts p := by
      by_contra hn
      exact hng ((mem_goodFirstPositions ts p i).mpr ⟨hF, hn⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩, hnp⟩)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩))

theorem unpairedCoefficientPositions_card_le_deficit {k T : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T) :
    ((unpairedCoefficientPositions ts d p h).card : ℤ) ≤
      (18 * (T : ℤ) + 2) * dimensionDeficit ts p := by
  have hn : (unpairedCoefficientPositions ts d p h).card ≤
      (exceptionalFirstReuseSources ts p).card + middleStepCount p +
        (unpairedLastPositions ts d p h).card := by
    have hu := Finset.card_union_le
      (exceptionalFirstReuseSources ts p ∪ Finset.univ.filter (MiddleBlockStep p))
      (unpairedLastPositions ts d p h)
    have hv := Finset.card_union_le (exceptionalFirstReuseSources ts p)
      (Finset.univ.filter (MiddleBlockStep p))
    have hc := Finset.card_le_card (unpairedCoefficientPositions_subset ts d p h)
    change _ ≤ (exceptionalFirstReuseSources ts p).card +
      (Finset.univ.filter (MiddleBlockStep p)).card + _
    omega
  have hi : ((unpairedCoefficientPositions ts d p h).card : ℤ) ≤
      ((exceptionalFirstReuseSources ts p).card : ℤ) + (middleStepCount p : ℤ) +
        ((unpairedLastPositions ts d p h).card : ℤ) := by exact_mod_cast hn
  have he := exceptionalFirstReuseSources_card_le_six_deficit ts d p h (D := T)
    (fun i => by simpa only [FramedShape.toShape_squares, Cactus.encode_squares] using hsize i)
  have hs := middleStepCount_le_twice_deficit ts d p h
  have hr := unpairedLastPositions_card_le_twelve_deficit ts d p h hsize
  nlinarith

/-- The trace-length cap retains all coefficient powers even for budgets
below one. The graph-degree budget `3*T+1` pays for all actual exceptions. -/
theorem unpairedCoefficientPositions_card_le_min {k T Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T)
    (hbudget : 3 * T + 1 ≤ Dv) :
    ((unpairedCoefficientPositions ts d p h).card : ℤ) ≤
      min (k : ℤ) (6 * (Dv : ℤ) * dimensionDeficit ts p) := by
  apply le_min
  · have hc := Finset.card_le_card
      (Finset.subset_univ (unpairedCoefficientPositions ts d p h))
    have hk : (unpairedCoefficientPositions ts d p h).card ≤ k := by simpa using hc
    exact_mod_cast hk
  · have hc := unpairedCoefficientPositions_card_le_deficit ts d p h hsize
    have hb : 3 * (T : ℤ) + 1 ≤ (Dv : ℤ) := by exact_mod_cast hbudget
    have hd := dimensionDeficit_nonneg ts d p h
    have hm := mul_le_mul_of_nonneg_right hb hd
    nlinarith

theorem goodFirstPositions_disjoint_pairedLastPositions {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    Disjoint (goodFirstPositions ts p) (pairedLastPositions ts d p h) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hF := ((mem_goodFirstPositions ts p i).mp hi).1
  have hR := (Finset.mem_filter.mp (pairedLastPositions_subset ts d p h hj)).2
  exact encoded_first_last_disjoint ts d p h i ⟨hF, hR⟩

theorem pairedLastPositions_card_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (pairedLastPositions ts d p h).card = (goodFirstPositions ts p).card := by
  classical
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  obtain ⟨hF, hg⟩ := (mem_goodFirstPositions ts p i).mp hi
  obtain ⟨hF', hg'⟩ := (mem_goodFirstPositions ts p j).mp hj
  exact nonexceptional_firstReuseReceiver_injective ts d p h i j hF hF' hg hg' hij

theorem unpairedCoefficientPositions_card_add_twice_pairs {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (unpairedCoefficientPositions ts d p h).card +
      2 * (goodFirstPositions ts p).card = k := by
  have hc := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (goodFirstPositions ts p ∪ pairedLastPositions ts d p h))
  rw [Finset.card_union_of_disjoint (goodFirstPositions_disjoint_pairedLastPositions ts d p h),
    pairedLastPositions_card_eq ts d p h] at hc
  simpa only [unpairedCoefficientPositions, Finset.card_univ, Fintype.card_fin,
    two_mul, Nat.add_assoc] using hc

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `cost_budget` -/

section

/-!
# Weighted cost of the unmatched coefficient positions

The source, S-block and unmatched receiver costs are charged before any
coefficient estimate is applied. Variance-normalized supported coefficients
are then bounded by three to their actual encoded cost.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem unpairedCoefficientPositions_cost_le_twentyfour_deficit {k T : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T) :
    ((∑ i ∈ unpairedCoefficientPositions ts d p h, (ts i).cost : ℕ) : ℤ) ≤
      24 * (T : ℤ) * dimensionDeficit ts p := by
  classical
  let S := Finset.univ.filter (MiddleBlockStep p)
  have hsNat : (∑ i ∈ S, (ts i).cost) ≤ T * middleStepCount p := by
    calc
      _ ≤ ∑ _i ∈ S, T := Finset.sum_le_sum (fun i _ => hsize i)
      _ = _ := by simp [S, middleStepCount, Nat.mul_comm]
  have hs : ((∑ i ∈ S, (ts i).cost : ℕ) : ℤ) ≤
      2 * (T : ℤ) * dimensionDeficit ts p := by
    have hc : ((∑ i ∈ S, (ts i).cost : ℕ) : ℤ) ≤
        (T : ℤ) * (middleStepCount p : ℤ) := by exact_mod_cast hsNat
    have hm := mul_le_mul_of_nonneg_left (middleStepCount_le_twice_deficit ts d p h)
      (Nat.cast_nonneg T : (0 : ℤ) ≤ T)
    nlinarith
  have hn : (∑ i ∈ unpairedCoefficientPositions ts d p h, (ts i).cost) ≤
      (∑ i ∈ exceptionalFirstReuseSources ts p, (ts i).cost) +
      (∑ i ∈ S, (ts i).cost) +
      ∑ i ∈ unpairedLastPositions ts d p h, (ts i).cost := by
    have hc := Finset.sum_le_sum_of_subset_of_nonneg
      (unpairedCoefficientPositions_subset ts d p h)
      (fun i _ _ => Nat.zero_le (ts i).cost)
    change (∑ i ∈ unpairedCoefficientPositions ts d p h, (ts i).cost) ≤
      ∑ i ∈ (exceptionalFirstReuseSources ts p ∪ S) ∪
        unpairedLastPositions ts d p h, (ts i).cost at hc
    have hu := weightedSource_sum_union_le (exceptionalFirstReuseSources ts p ∪ S)
      (unpairedLastPositions ts d p h) (fun i => (ts i).cost)
    have hv := weightedSource_sum_union_le (exceptionalFirstReuseSources ts p) S
      (fun i => (ts i).cost)
    omega
  have hi : ((∑ i ∈ unpairedCoefficientPositions ts d p h, (ts i).cost : ℕ) : ℤ) ≤
      ((∑ i ∈ exceptionalFirstReuseSources ts p, (ts i).cost : ℕ) : ℤ) +
      ((∑ i ∈ S, (ts i).cost : ℕ) : ℤ) +
      ((∑ i ∈ unpairedLastPositions ts d p h, (ts i).cost : ℕ) : ℤ) := by
    exact_mod_cast hn
  have he := exceptionalFirstReuseSources_cost_le_ten_deficit ts d p h hsize
  have hr := unpairedLastPositions_cost_le_twelve_deficit ts d p h hsize
  nlinarith

theorem unpairedCoefficientPositions_cost_le_eight_vertex_deficit {k T Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T)
    (hbudget : 3 * T + 1 ≤ Dv) :
    ((∑ i ∈ unpairedCoefficientPositions ts d p h, (ts i).cost : ℕ) : ℤ) ≤
      8 * (Dv : ℤ) * dimensionDeficit ts p := by
  have hc := unpairedCoefficientPositions_cost_le_twentyfour_deficit ts d p h hsize
  have hb : 3 * (T : ℤ) + 1 ≤ (Dv : ℤ) := by exact_mod_cast hbudget
  have hd := dimensionDeficit_nonneg ts d p h
  have hm := mul_le_mul_of_nonneg_right hb hd
  nlinarith

end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Graph.NormalizedCoefficients

open Quantitative ProperRecursion NonnegativeMoments

/-- The normalized coefficient estimate with the smaller integer base
needed for actual weighted exceptional-position products. -/
theorem coefficient_abs_le_three_pow_cost {f : DerivationTree →₀ ℝ}
    (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hvar : leadingVariance γ f = 1) {t : DerivationTree} (ht : t ∈ f.support) :
    |f t| ≤ (3 : ℝ) ^ t.cost := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  apply (coefficient_sq_le_eight_pow_cost hf hγ hvar ht).trans
  calc
    (8 : ℝ) ^ t.cost ≤ ((3 : ℝ) ^ 2) ^ t.cost :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((3 : ℝ) ^ t.cost) ^ 2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 t.cost]

theorem coefficient_abs_prod_le_three_pow_cost {I : Type*}
    (f : DerivationTree →₀ ℝ) (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hvar : leadingVariance γ f = 1) (ts : I → DerivationTree) (S : Finset I)
    (hsupport : ∀ i ∈ S, ts i ∈ f.support) :
    (∏ i ∈ S, |f (ts i)|) ≤ (3 : ℝ) ^ (∑ i ∈ S, (ts i).cost) := by
  calc
    _ ≤ ∏ i ∈ S, (3 : ℝ) ^ (ts i).cost := Finset.prod_le_prod₀
      (fun _ _ => abs_nonneg _) (fun i hi =>
        coefficient_abs_le_three_pow_cost hf hγ hvar (hsupport i hi))
    _ = _ := Finset.prod_pow_eq_pow_sum S (fun i => (ts i).cost) (3 : ℝ)

end EllipsoidFitting.Graph.NormalizedCoefficients

end

/-! ## `vertex_budget` -/

section

/-! # Actual unmatched-position budgets from the original vertex cutoff -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- The actual original graph vertex cutoff supplies the square cap used in
the matching estimates. No auxiliary receiving-size budget is required. -/
theorem unpairedCoefficientPositions_card_le_min_of_vertexCount {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0)
    (hsize : ∀ i, (Cactus.encode (ts i)).toShape.vertexCount ≤ Dv) :
    ((unpairedCoefficientPositions ts d p h).card : ℤ) ≤
      min (k : ℤ) (6 * (Dv : ℤ) * dimensionDeficit ts p) := by
  by_cases hk : k = 0
  · subst k
    have hc : (unpairedCoefficientPositions ts d p h).card = 0 := by
      apply Finset.card_eq_zero.mpr
      exact Finset.eq_empty_of_forall_notMem (fun i => Fin.elim0 i)
    simp only [hc, Nat.cast_zero]
    exact le_min (le_refl _) (by
      have hd := dimensionDeficit_nonneg ts d p h
      positivity)
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hv := hsize ⟨0, hkpos⟩
    rw [Cactus.encode_vertexCount] at hv
    have hDv : 1 ≤ Dv := by omega
    let T := (Dv - 1) / 3
    have hT : ∀ i, (ts i).cost ≤ T := by
      intro i
      have hi := hsize i
      rw [Cactus.encode_vertexCount] at hi
      dsimp [T]
      omega
    have hbudget : 3 * T + 1 ≤ Dv := by
      have hd := Nat.div_mul_le_self (Dv - 1) 3
      dsimp [T]
      omega
    exact unpairedCoefficientPositions_card_le_min ts d p h hT hbudget

/-- The same vertex cutoff controls the total actual unmatched graph cost. -/
theorem unpairedCoefficientPositions_cost_le_vertexCount_deficit {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0)
    (hsize : ∀ i, (Cactus.encode (ts i)).toShape.vertexCount ≤ Dv) :
    ((∑ i ∈ unpairedCoefficientPositions ts d p h, (ts i).cost : ℕ) : ℤ) ≤
      8 * (Dv : ℤ) * dimensionDeficit ts p := by
  by_cases hk : k = 0
  · subst k
    have hs : (∑ i ∈ unpairedCoefficientPositions ts d p h, (ts i).cost) = 0 :=
      Finset.sum_eq_zero (fun i _ => Fin.elim0 i)
    rw [hs, Nat.cast_zero]
    have hd := dimensionDeficit_nonneg ts d p h
    positivity
  · have hv := hsize ⟨0, Nat.pos_of_ne_zero hk⟩
    rw [Cactus.encode_vertexCount] at hv
    let T := (Dv - 1) / 3
    have hT : ∀ i, (ts i).cost ≤ T := by
      intro i
      have hi := hsize i
      rw [Cactus.encode_vertexCount] at hi
      dsimp [T]
      omega
    have hbudget : 3 * T + 1 ≤ Dv := by
      have hd := Nat.div_mul_le_self (Dv - 1) 3
      dsimp [T]
      omega
    exact unpairedCoefficientPositions_cost_le_eight_vertex_deficit ts d p h hT hbudget

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
