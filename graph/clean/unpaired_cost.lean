import graph.clean.unpaired_budget
import graph.unpaired
import graph.variance.seminorm

/-!
# The actual cost of unmatched positions after clean-pair extraction

Marking a formerly matched good pair adds its source and receiver to the
unmatched set. There are at most two marked sources per deficit. Charging
both block costs gives `28*T*δ`, or `10*Dv*δ` under `3*T+1 ≤ Dv`.
Coefficient bounds keep the exact unmatched variance exponent throughout.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

/-- The only new unmatched positions are the two endpoints of marked
canonical pairs. No additional block or receiver labels are introduced. -/
theorem cleanUnpairedPositions_subset_original_and_marked {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    cleanUnpairedPositions ts d p h ⊆
      (unpairedCoefficientPositions ts d p h ∪ markedGoodFirstPositions ts p) ∪
        (markedGoodFirstPositions ts p).image (firstReuseReceiver ts d p h) := by
  classical
  intro i hi
  have hiClean : i ∉ cleanGoodFirstPositions ts p :=
    fun hh => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ hh)
  have hiLast : i ∉ cleanLastPositions ts d p h :=
    fun hh => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ hh)
  by_cases hiorig : i ∈ unpairedCoefficientPositions ts d p h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hiorig)
  have hipair : i ∈ goodFirstPositions ts p ∪ pairedLastPositions ts d p h := by
    by_contra hn
    exact hiorig (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
  rcases Finset.mem_union.mp hipair with hiG | hiR
  · have hiM : i ∈ markedGoodFirstPositions ts p := by
      by_contra hn
      exact hiClean (Finset.mem_sdiff.mpr ⟨hiG, hn⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hiM)
  · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hiR
    by_cases hjM : j ∈ markedGoodFirstPositions ts p
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hjM, hji⟩)
    · have hjC : j ∈ cleanGoodFirstPositions ts p := Finset.mem_sdiff.mpr ⟨hj, hjM⟩
      exact (hiLast (Finset.mem_image.mpr ⟨j, hjC, hji⟩)).elim

private theorem cleanUnpairedCost_sum_union_le {α : Type*} [DecidableEq α]
    (S R : Finset α) (w : α → ℕ) :
    (∑ i ∈ S ∪ R, w i) ≤ (∑ i ∈ S, w i) + ∑ i ∈ R, w i := by
  have hh := Finset.sum_union_inter (s₁ := S) (s₂ := R) (f := w)
  omega

theorem cleanUnpairedPositions_cost_le_twenty_eight_deficit {k T : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T) :
    ((∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost : ℕ) : ℤ) ≤
      28 * (T : ℤ) * dimensionDeficit ts p := by
  classical
  let M := markedGoodFirstPositions ts p
  let R := M.image (firstReuseReceiver ts d p h)
  have hMNat : (∑ i ∈ M, (ts i).cost) ≤ T * M.card := by
    calc
      _ ≤ ∑ _i ∈ M, T := Finset.sum_le_sum (fun i _ => hsize i)
      _ = _ := by simp [Nat.mul_comm]
  have hRNat : (∑ i ∈ R, (ts i).cost) ≤ T * M.card := by
    calc
      _ ≤ ∑ _i ∈ R, T := Finset.sum_le_sum (fun i _ => hsize i)
      _ = T * R.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_image_le)
  have hcost : (∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost) ≤
      (∑ i ∈ unpairedCoefficientPositions ts d p h, (ts i).cost) +
        (∑ i ∈ M, (ts i).cost) + ∑ i ∈ R, (ts i).cost := by
    have hc := Finset.sum_le_sum_of_subset_of_nonneg
      (cleanUnpairedPositions_subset_original_and_marked ts d p h)
      (fun i _ _ => Nat.zero_le (ts i).cost)
    have hu := cleanUnpairedCost_sum_union_le
      (unpairedCoefficientPositions ts d p h ∪ M) R (fun i => (ts i).cost)
    have hv := cleanUnpairedCost_sum_union_le
      (unpairedCoefficientPositions ts d p h) M (fun i => (ts i).cost)
    change (∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost) ≤
      ∑ i ∈ (unpairedCoefficientPositions ts d p h ∪ M) ∪ R, (ts i).cost at hc
    omega
  have hcostInt : ((∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost : ℕ) : ℤ) ≤
      ((∑ i ∈ unpairedCoefficientPositions ts d p h, (ts i).cost : ℕ) : ℤ) +
        ((∑ i ∈ M, (ts i).cost : ℕ) : ℤ) +
        ((∑ i ∈ R, (ts i).cost : ℕ) : ℤ) := by exact_mod_cast hcost
  have hM : ((∑ i ∈ M, (ts i).cost : ℕ) : ℤ) ≤ (T : ℤ) * (M.card : ℤ) := by
    exact_mod_cast hMNat
  have hR : ((∑ i ∈ R, (ts i).cost : ℕ) : ℤ) ≤ (T : ℤ) * (M.card : ℤ) := by
    exact_mod_cast hRNat
  have hmarked : (M.card : ℤ) ≤ 2 * dimensionDeficit ts p :=
    markedGoodFirstPositions_card_le_twice_deficit ts d p h
  have hpaid := mul_le_mul_of_nonneg_left hmarked (Nat.cast_nonneg T : (0 : ℤ) ≤ T)
  have horig := unpairedCoefficientPositions_cost_le_twentyfour_deficit ts d p h hsize
  nlinarith

theorem cleanUnpairedPositions_cost_le_ten_vertex_deficit {k T Dv : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T)
    (hbudget : 3 * T + 1 ≤ Dv) :
    ((∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost : ℕ) : ℤ) ≤
      10 * (Dv : ℤ) * dimensionDeficit ts p := by
  have hc := cleanUnpairedPositions_cost_le_twenty_eight_deficit ts d p h hsize
  have hb : 3 * (T : ℤ) + 1 ≤ (Dv : ℤ) := by exact_mod_cast hbudget
  have hscale : 28 * (T : ℤ) ≤ 10 * (Dv : ℤ) := by omega
  exact hc.trans (mul_le_mul_of_nonneg_right hscale (dimensionDeficit_nonneg ts d p h))

end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Graph.VarianceCostCoefficients

open Quantitative ProperRecursion NonnegativeMoments OriginalEstimatesProof

/-- The cleaned unmatched coefficient product keeps one variance factor per
actual unmatched position, including for zero or subunit variance. -/
theorem clean_unpaired_abs_prod_sq_le_square_deficit {k T : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T)
    (f : DerivationTree →₀ ℝ) (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hsupport : ∀ i ∈ cleanUnpairedPositions ts d p h, ts i ∈ f.support) :
    (∏ i ∈ cleanUnpairedPositions ts d p h, |f (ts i)|) ^ 2 ≤
      (8 : ℝ) ^ (28 * T * (dimensionDeficit ts p).toNat) *
        leadingVariance γ f ^ (cleanUnpairedPositions ts d p h).card := by
  have hcost : (∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost) ≤
      28 * T * (dimensionDeficit ts p).toNat := by
    have hc := cleanUnpairedPositions_cost_le_twenty_eight_deficit ts d p h hsize
    rw [← Int.toNat_of_nonneg (dimensionDeficit_nonneg ts d p h)] at hc
    exact_mod_cast hc
  have hV : 0 ≤ leadingVariance γ f := leadingVariance_nonneg (by linarith) f
  exact (coefficient_abs_prod_sq_le_cost_mul_variance_power f hf hγ ts
    (cleanUnpairedPositions ts d p h) hsupport).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hcost)
      (pow_nonneg hV _))

theorem clean_unpaired_abs_prod_sq_le_vertex_deficit {k T Dv : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T)
    (hbudget : 3 * T + 1 ≤ Dv)
    (f : DerivationTree →₀ ℝ) (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hsupport : ∀ i ∈ cleanUnpairedPositions ts d p h, ts i ∈ f.support) :
    (∏ i ∈ cleanUnpairedPositions ts d p h, |f (ts i)|) ^ 2 ≤
      (8 : ℝ) ^ (10 * Dv * (dimensionDeficit ts p).toNat) *
        leadingVariance γ f ^ (cleanUnpairedPositions ts d p h).card := by
  have hcost : (∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost) ≤
      10 * Dv * (dimensionDeficit ts p).toNat := by
    have hc := cleanUnpairedPositions_cost_le_ten_vertex_deficit ts d p h hsize hbudget
    rw [← Int.toNat_of_nonneg (dimensionDeficit_nonneg ts d p h)] at hc
    exact_mod_cast hc
  have hV : 0 ≤ leadingVariance γ f := leadingVariance_nonneg (by linarith) f
  exact (coefficient_abs_prod_sq_le_cost_mul_variance_power f hf hγ ts
    (cleanUnpairedPositions ts d p h) hsupport).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hcost)
      (pow_nonneg hV _))

end EllipsoidFitting.Graph.VarianceCostCoefficients
