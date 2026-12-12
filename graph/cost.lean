import graph.counting
import graph.variance.seminorm
import Mathlib.Algebra.Order.Chebyshev

/-!
# Cost

This module collects the following parts, each in its own section:

- `constrained_word_count`: Fixed-length tree words counted by their total cost
- `constrained_coefficient_mass`: Two simultaneous bounds for actual cost-constrained coefficient sums
- `constrained_cauchy_mass`: A single word-count factor in cost-constrained coefficient mass
-/

/-! ## `constrained_word_count` -/

section

/-!
# Fixed-length tree words counted by their total cost

A word is encoded as one ordered binary forest, including all separators.
The code has at most twice the total derivation cost, so there is no
independent composition record or maximum-cost-to-word-length factor.
Finite Cauchy--Schwarz then bounds the summed supported coefficient mass
while retaining the exact variance exponent, also when it is below one.
These are coarse cost-sensitive bounds, not the final noise estimate.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.CostConstrainedWords

open Quantitative ProperRecursion NonnegativeMoments

def wordCode {u : ℕ} (w : Fin u → DerivationTree) : BinaryTree Unit :=
  DerivationCode.forest ((List.ofFn w).map DerivationCode.encode)

@[simp] theorem decodeForest_wordCode {u : ℕ} (w : Fin u → DerivationTree) :
    DerivationCode.decodeForest (wordCode w) = List.ofFn w := by
  simp only [wordCode, DerivationCode.decodeForest_forest, List.map_map,
    Function.comp_def, DerivationCode.decode_encode]
  change (List.ofFn w).map id = List.ofFn w
  exact List.map_id (List.ofFn w)

theorem wordCode_injective (u : ℕ) :
    Function.Injective (wordCode : (Fin u → DerivationTree) → BinaryTree Unit) := by
  intro w z hwz
  apply List.ofFn_injective
  simpa only [decodeForest_wordCode] using congrArg DerivationCode.decodeForest hwz

/-- The forest separators are already paid for in encode_numNodes_le. -/
theorem wordCode_numNodes_le {u : ℕ} (w : Fin u → DerivationTree) :
    (wordCode w).numNodes ≤ 2 * (∑ i, (w i).cost) := by
  calc
    _ = ∑ i, ((DerivationCode.encode (w i)).numNodes + 1) := by
      simp only [wordCode, DerivationCode.forest_numNodes ,
        List.map_ofFn, Function.comp_def, List.sum_ofFn]
    _ ≤ ∑ i, 2 * (w i).cost :=
      Finset.sum_le_sum (fun i _ => DerivationCode.encode_numNodes_le (w i))
    _ = _ := by rw [Finset.mul_sum]

def wordCountEnvelope (R : ℕ) : ℕ := (2 * R + 1) * 4 ^ (2 * R)

/-- Any distinct finite word family with total cost at most R fits into
the single binary-tree codebook codesUpTo(2R). -/
theorem family_card_le_of_total_cost {I : Type*} {u : ℕ}
    (S : Finset I) (word : I → Fin u → DerivationTree)
    (hinj : Function.Injective word) (R : ℕ)
    (hcost : ∀ w ∈ S, (∑ i, (word w i).cost) ≤ R) :
    S.card ≤ wordCountEnvelope R := by
  classical
  have hcodeinj : Function.Injective (fun w => wordCode (word w)) :=
    (wordCode_injective u).comp hinj
  have hsub : S.image (fun w => wordCode (word w)) ⊆ DerivationCode.codesUpTo (2 * R) := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    apply DerivationCode.mem_codesUpTo.mpr
    exact (wordCode_numNodes_le (word w)).trans (Nat.mul_le_mul_left 2 (hcost w hw))
  calc
    S.card = (S.image (fun w => wordCode (word w))).card :=
      (Finset.card_image_of_injective S hcodeinj).symm
    _ ≤ (DerivationCode.codesUpTo (2 * R)).card := Finset.card_le_card hsub
    _ ≤ _ := DerivationCode.card_codesUpTo_le (2 * R)

theorem word_family_card_le {u : ℕ} (S : Finset (Fin u → DerivationTree)) (R : ℕ)
    (hcost : ∀ w ∈ S, (∑ i, (w i).cost) ≤ R) :
    S.card ≤ (2 * R + 1) * 4 ^ (2 * R) :=
  family_card_le_of_total_cost S id Function.injective_id R hcost

/-- Finite Cauchy--Schwarz keeps one variance factor per word position.
The bound uses the actual number of words, before applying any code count. -/
theorem coefficient_family_sum_sq_le_card {I : Type*} {u : ℕ}
    (S : Finset I) (word : I → Fin u → DerivationTree) (R : ℕ)
    (f : DerivationTree →₀ ℝ) (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hcost : ∀ w ∈ S, (∑ i, (word w i).cost) ≤ R)
    (hsupport : ∀ w ∈ S, ∀ i, word w i ∈ f.support) :
    (∑ w ∈ S, ∏ i, |f (word w i)|) ^ 2 ≤
      (S.card : ℝ) ^ 2 * (8 : ℝ) ^ R * leadingVariance γ f ^ u := by
  classical
  have hV : 0 ≤ leadingVariance γ f := leadingVariance_nonneg (by linarith) f
  have hpoint (w : I) (hw : w ∈ S) :
      (∏ i, |f (word w i)|) ^ 2 ≤ (8 : ℝ) ^ R * leadingVariance γ f ^ u := by
    have hp := VarianceCostCoefficients.coefficient_abs_prod_sq_le_cost_mul_variance_power
      f hf hγ (word w) Finset.univ (fun i _ => hsupport w hw i)
    simp only [Finset.card_univ, Fintype.card_fin] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) (hcost w hw)) (pow_nonneg hV _))
  calc
    _ ≤ (S.card : ℝ) * ∑ w ∈ S, (∏ i, |f (word w i)|) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (S.card : ℝ) * ∑ _w ∈ S, (8 : ℝ) ^ R * leadingVariance γ f ^ u :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- The total-cost code count controls the SUMMED coefficient mass. No
variance exponent is replaced by a larger one, and V=0 is allowed. -/
theorem coefficient_family_sum_sq_le_total_cost {I : Type*} {u : ℕ}
    (S : Finset I) (word : I → Fin u → DerivationTree)
    (hinj : Function.Injective word) (R : ℕ)
    (f : DerivationTree →₀ ℝ) (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hcost : ∀ w ∈ S, (∑ i, (word w i).cost) ≤ R)
    (hsupport : ∀ w ∈ S, ∀ i, word w i ∈ f.support) :
    (∑ w ∈ S, ∏ i, |f (word w i)|) ^ 2 ≤
      (wordCountEnvelope R : ℝ) ^ 2 * (8 : ℝ) ^ R * leadingVariance γ f ^ u := by
  have hV : 0 ≤ leadingVariance γ f := leadingVariance_nonneg (by linarith) f
  have hc : (S.card : ℝ) ≤ wordCountEnvelope R := by
    exact_mod_cast family_card_le_of_total_cost S word hinj R hcost
  calc
    _ ≤ (S.card : ℝ) ^ 2 * (8 : ℝ) ^ R * leadingVariance γ f ^ u :=
      coefficient_family_sum_sq_le_card S word R f hf hγ hcost hsupport
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) (by positivity))
      (pow_nonneg hV _)

noncomputable def supportedWordsWithinCost (f : DerivationTree →₀ ℝ) (u R : ℕ) :
    Finset (Fin u → f.support) :=
  Finset.univ.filter (fun w => (∑ i, ((w i).val).cost) ≤ R)

private theorem support_word_values_injective (f : DerivationTree →₀ ℝ) (u : ℕ) :
    Function.Injective (fun w : Fin u → f.support => fun i => (w i).val) := by
  intro w z hwz
  funext i
  exact Subtype.ext (congrFun hwz i)

theorem supportedWordsWithinCost_card_le (f : DerivationTree →₀ ℝ) (u R : ℕ) :
    (supportedWordsWithinCost f u R).card ≤ wordCountEnvelope R :=
  family_card_le_of_total_cost (supportedWordsWithinCost f u R)
    (fun w i => (w i).val) (support_word_values_injective f u) R
    (fun _w hw => (Finset.mem_filter.mp hw).2)

/-- Direct specialization to the actual supported unmatched-word sum with
a total-cost constraint. The estimate has no independent u-composition count. -/
theorem supportedWord_coefficient_sum_sq_le (f : DerivationTree →₀ ℝ)
    (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ) (u R : ℕ) :
    (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|) ^ 2 ≤
      (wordCountEnvelope R : ℝ) ^ 2 * (8 : ℝ) ^ R * leadingVariance γ f ^ u :=
  coefficient_family_sum_sq_le_total_cost (supportedWordsWithinCost f u R)
    (fun w i => (w i).val) (support_word_values_injective f u) R f hf hγ
    (fun _w hw => (Finset.mem_filter.mp hw).2) (fun w _ i => (w i).property)

end EllipsoidFitting.Graph.CostConstrainedWords

end

/-! ## `constrained_coefficient_mass` -/

section

/-!
# Two simultaneous bounds for actual cost-constrained coefficient sums

The supported total-cost family is a subset of all supported words, so its
absolute coefficient mass is at most L1 to the word length. The binary-forest
count and cost-sensitive variance estimate supply the second bound. Both
are retained as a minimum. Multiplying by clean covariance powers preserves
the exact variance exponent, including zero and subunit variance.
No normalization or final high-moment noise bound is asserted.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.CostConstrainedWords

open Quantitative ProperRecursion NonnegativeMoments

theorem supportedWord_coefficient_sum_nonneg (f : DerivationTree →₀ ℝ) (u R : ℕ) :
    0 ≤ ∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val| :=
  Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))

/-- The actual constrained word sum is a positive sub-sum of the complete
support-word expansion of the absolute coefficient sum. -/
theorem supportedWord_coefficient_sum_le_l1_pow (f : DerivationTree →₀ ℝ) (u R : ℕ) :
    (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|) ≤
      finiteCoefficientL1 f ^ u := by
  calc
    _ ≤ ∑ w : Fin u → f.support, ∏ i, |f (w i).val| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro w _ _
      exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    _ = _ := NormalizedCoefficients.sum_word_abs_coefficients_eq_l1_pow f u

theorem supportedWord_coefficient_sum_sq_le_l1_pow (f : DerivationTree →₀ ℝ) (u R : ℕ) :
    (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|) ^ 2 ≤
      finiteCoefficientL1 f ^ (2 * u) := by
  calc
    _ ≤ (finiteCoefficientL1 f ^ u) ^ 2 :=
      pow_le_pow_left₀ (supportedWord_coefficient_sum_nonneg f u R)
        (supportedWord_coefficient_sum_le_l1_pow f u R) 2
    _ = _ := by rw [← pow_mul, Nat.mul_comm u 2]

/-- Keep both actual coefficient bounds. The variance power is exactly the
number of unmatched positions, rather than an enlarged exponent. -/
theorem supportedWord_coefficient_sum_sq_le_min (f : DerivationTree →₀ ℝ)
    (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ) (u R : ℕ) :
    (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|) ^ 2 ≤
      min (finiteCoefficientL1 f ^ (2 * u))
        ((wordCountEnvelope R : ℝ) ^ 2 * (8 : ℝ) ^ R * leadingVariance γ f ^ u) :=
  le_min (supportedWord_coefficient_sum_sq_le_l1_pow f u R)
    (supportedWord_coefficient_sum_sq_le f hf hγ u R)

/-- An actual p-pair covariance weight leaves the two distinct variance
powers visible. The second branch has exactly the full position exponent
2p+u, and remains valid when the variance is zero or below one. -/
theorem supportedWord_paired_mass_sq_le_min (f : DerivationTree →₀ ℝ)
    (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ) (p u R : ℕ) :
    (leadingVariance γ f ^ p *
      (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|)) ^ 2 ≤
      min (leadingVariance γ f ^ (2 * p) * finiteCoefficientL1 f ^ (2 * u))
        ((wordCountEnvelope R : ℝ) ^ 2 * (8 : ℝ) ^ R *
          leadingVariance γ f ^ (2 * p + u)) := by
  have hV : 0 ≤ leadingVariance γ f := leadingVariance_nonneg (by linarith) f
  have hfactor :
      (leadingVariance γ f ^ p *
        (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|)) ^ 2 =
      leadingVariance γ f ^ (2 * p) *
        (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|) ^ 2 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm p 2]
  rw [hfactor]
  apply le_min
  · exact mul_le_mul_of_nonneg_left (supportedWord_coefficient_sum_sq_le_l1_pow f u R)
      (pow_nonneg hV _)
  · calc
      _ ≤ leadingVariance γ f ^ (2 * p) *
          ((wordCountEnvelope R : ℝ) ^ 2 * (8 : ℝ) ^ R * leadingVariance γ f ^ u) :=
        mul_le_mul_of_nonneg_left (supportedWord_coefficient_sum_sq_le f hf hγ u R)
          (pow_nonneg hV _)
      _ = _ := by rw [pow_add]; ring

end EllipsoidFitting.Graph.CostConstrainedWords

end

/-! ## `constrained_cauchy_mass` -/

section

/-!
# A single word-count factor in cost-constrained coefficient mass

Separated leading variance controls the SUM of discounted coefficient
squares. Expanding that sum over all supported words before applying
Cauchy--Schwarz avoids paying the word count twice. The variance power is
exact, with no normalization and no lower bound on the variance.

This improves a coefficient alphabet estimate. It supplies neither an
overlap decoder nor the final high-moment numerical envelope.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.CostConstrainedWords

open Quantitative ProperRecursion NonnegativeMoments

private theorem cauchyMass_self_lower {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (t : DerivationTree) :
    (1 / 8 : ℝ) ^ t.cost ≤ Cactus.leadingCovariance γ t t := by
  have hcard : 1 ≤ (Fintype.card
      (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode t).toShape) : ℝ) := by
    have hc : 0 < Fintype.card
        (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode t).toShape) :=
      Fintype.card_pos_iff.mpr ⟨BipartiteShape.Iso.refl _⟩
    exact_mod_cast Nat.succ_le_of_lt hc
  have hleaf : (1 : ℝ) ≤ 2 ^ t.leafCount := one_le_pow₀ (by norm_num)
  have hmult : (1 : ℝ) ≤ (Fintype.card
      (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode t).toShape) : ℝ) *
      2 ^ t.leafCount := by
    simpa only [one_mul] using mul_le_mul hcard hleaf (by norm_num : (0 : ℝ) ≤ 1)
      (zero_le_one.trans hcard)
  unfold Cactus.leadingCovariance
  calc
    (1 / 8 : ℝ) ^ t.cost ≤ (γ / 2) ^ t.cost :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmult
        (pow_nonneg (by linarith : (0 : ℝ) ≤ γ / 2) t.cost)

/-- The actual diagonal variance pays the discounted squared coefficients
jointly, rather than providing a separate copy of variance for each tree. -/
theorem sum_discounted_coefficient_sq_le_variance (f : DerivationTree →₀ ℝ)
    (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ) :
    (∑ t ∈ f.support, (f t) ^ 2 * (1 / 8 : ℝ) ^ t.cost) ≤
      leadingVariance γ f := by
  rw [variance_diagonal hf γ]
  exact Finset.sum_le_sum (fun t _ =>
    mul_le_mul_of_nonneg_left (cauchyMass_self_lower hγ t) (sq_nonneg _))

private theorem cauchyMass_word_sq_le (f : DerivationTree →₀ ℝ)
    {u R : ℕ} (w : Fin u → f.support)
    (hcost : (∑ i, ((w i).val).cost) ≤ R) :
    (∏ i, |f (w i).val|) ^ 2 ≤ (8 : ℝ) ^ R *
      ∏ i, (f (w i).val) ^ 2 * (1 / 8 : ℝ) ^ ((w i).val).cost := by
  have hcancel : (8 : ℝ) ^ (∑ i, ((w i).val).cost) *
      (1 / 8 : ℝ) ^ (∑ i, ((w i).val).cost) = 1 := by
    rw [← mul_pow]
    norm_num
  have hsplit : (∏ i, (f (w i).val) ^ 2) =
      (8 : ℝ) ^ (∑ i, ((w i).val).cost) *
        ∏ i, (f (w i).val) ^ 2 * (1 / 8 : ℝ) ^ ((w i).val).cost := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    calc
      _ = ((8 : ℝ) ^ (∑ i, ((w i).val).cost) *
          (1 / 8 : ℝ) ^ (∑ i, ((w i).val).cost)) *
            ∏ i, (f (w i).val) ^ 2 := by rw [hcancel, one_mul]
      _ = _ := by ring
  calc
    _ = ∏ i, |f (w i).val| ^ 2 :=
      (Finset.prod_pow Finset.univ 2 (fun i => |f (w i).val|)).symm
    _ = ∏ i, (f (w i).val) ^ 2 := by simp only [sq_abs]
    _ = _ := hsplit
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hcost)
      (Finset.prod_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)))

/-- Summing squared word coefficients costs one variance factor per actual
position, but no word-count factor. The total-cost cutoff pays the entire
discount correction at once. -/
theorem supportedWord_sum_coefficient_sq_le_variance (f : DerivationTree →₀ ℝ)
    (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ) (u R : ℕ) :
    (∑ w ∈ supportedWordsWithinCost f u R, (∏ i, |f (w i).val|) ^ 2) ≤
      (8 : ℝ) ^ R * leadingVariance γ f ^ u := by
  classical
  have hweight0 : 0 ≤ ∑ t ∈ f.support,
      (f t) ^ 2 * (1 / 8 : ℝ) ^ t.cost :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (by positivity))
  have hsum :
      (∑ w : Fin u → f.support,
        ∏ i, (f (w i).val) ^ 2 * (1 / 8 : ℝ) ^ ((w i).val).cost) =
      (∑ t ∈ f.support, (f t) ^ 2 * (1 / 8 : ℝ) ^ t.cost) ^ u := by
    have hsingle : (∑ t : f.support,
        (f t.val) ^ 2 * (1 / 8 : ℝ) ^ t.val.cost) =
        ∑ t ∈ f.support, (f t) ^ 2 * (1 / 8 : ℝ) ^ t.cost := by
      rw [Finset.univ_eq_attach]
      exact f.support.sum_attach (fun t => (f t) ^ 2 * (1 / 8 : ℝ) ^ t.cost)
    calc
      _ = (∑ t : f.support,
          (f t.val) ^ 2 * (1 / 8 : ℝ) ^ t.val.cost) ^ u :=
        (Fintype.sum_pow (fun t : f.support =>
          (f t.val) ^ 2 * (1 / 8 : ℝ) ^ t.val.cost) u).symm
      _ = _ := congrArg (fun x : ℝ => x ^ u) hsingle
  calc
    _ ≤ ∑ w ∈ supportedWordsWithinCost f u R, (8 : ℝ) ^ R *
        ∏ i, (f (w i).val) ^ 2 * (1 / 8 : ℝ) ^ ((w i).val).cost :=
      Finset.sum_le_sum (fun w hw =>
        cauchyMass_word_sq_le f w (Finset.mem_filter.mp hw).2)
    _ = (8 : ℝ) ^ R * ∑ w ∈ supportedWordsWithinCost f u R,
        ∏ i, (f (w i).val) ^ 2 * (1 / 8 : ℝ) ^ ((w i).val).cost :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (8 : ℝ) ^ R * ∑ w : Fin u → f.support,
        ∏ i, (f (w i).val) ^ 2 * (1 / 8 : ℝ) ^ ((w i).val).cost := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Finset.prod_nonneg
          (fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)))
    _ = (8 : ℝ) ^ R *
        (∑ t ∈ f.support, (f t) ^ 2 * (1 / 8 : ℝ) ^ t.cost) ^ u := by rw [hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hweight0 (sum_discounted_coefficient_sq_le_variance f hf hγ) u)
      (by positivity)

/-- One use of Cauchy--Schwarz now pays the constrained word count once. -/
theorem supportedWord_coefficient_sum_sq_le_single_count (f : DerivationTree →₀ ℝ)
    (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ) (u R : ℕ) :
    (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|) ^ 2 ≤
      (wordCountEnvelope R : ℝ) * (8 : ℝ) ^ R * leadingVariance γ f ^ u := by
  have hV : 0 ≤ leadingVariance γ f := leadingVariance_nonneg (by linarith) f
  have hc : ((supportedWordsWithinCost f u R).card : ℝ) ≤ wordCountEnvelope R := by
    exact_mod_cast supportedWordsWithinCost_card_le f u R
  calc
    _ ≤ ((supportedWordsWithinCost f u R).card : ℝ) *
        ∑ w ∈ supportedWordsWithinCost f u R, (∏ i, |f (w i).val|) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ ((supportedWordsWithinCost f u R).card : ℝ) *
        ((8 : ℝ) ^ R * leadingVariance γ f ^ u) :=
      mul_le_mul_of_nonneg_left (supportedWord_sum_coefficient_sq_le_variance f hf hγ u R)
        (Nat.cast_nonneg _)
    _ ≤ (wordCountEnvelope R : ℝ) * ((8 : ℝ) ^ R * leadingVariance γ f ^ u) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) (pow_nonneg hV _))
    _ = _ := by ring

theorem supportedWord_coefficient_sum_sq_le_min_single_count
    (f : DerivationTree →₀ ℝ) (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (u R : ℕ) :
    (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|) ^ 2 ≤
      min (finiteCoefficientL1 f ^ (2 * u))
        ((wordCountEnvelope R : ℝ) * (8 : ℝ) ^ R * leadingVariance γ f ^ u) :=
  le_min (supportedWord_coefficient_sum_sq_le_l1_pow f u R)
    (supportedWord_coefficient_sum_sq_le_single_count f hf hγ u R)

/-- Clean covariance powers retain the precise variance exponent after the
improved constrained coefficient sum, including for zero or subunit variance. -/
theorem supportedWord_paired_mass_sq_le_min_single_count
    (f : DerivationTree →₀ ℝ) (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (p u R : ℕ) :
    (leadingVariance γ f ^ p *
      (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|)) ^ 2 ≤
      min (leadingVariance γ f ^ (2 * p) * finiteCoefficientL1 f ^ (2 * u))
        ((wordCountEnvelope R : ℝ) * (8 : ℝ) ^ R *
          leadingVariance γ f ^ (2 * p + u)) := by
  have hV : 0 ≤ leadingVariance γ f := leadingVariance_nonneg (by linarith) f
  have hfactor :
      (leadingVariance γ f ^ p *
        (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|)) ^ 2 =
      leadingVariance γ f ^ (2 * p) *
        (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|) ^ 2 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm p 2]
  rw [hfactor]
  apply le_min
  · exact mul_le_mul_of_nonneg_left (supportedWord_coefficient_sum_sq_le_l1_pow f u R)
      (pow_nonneg hV _)
  · calc
      _ ≤ leadingVariance γ f ^ (2 * p) *
          ((wordCountEnvelope R : ℝ) * (8 : ℝ) ^ R * leadingVariance γ f ^ u) :=
        mul_le_mul_of_nonneg_left
          (supportedWord_coefficient_sum_sq_le_single_count f hf hγ u R) (pow_nonneg hV _)
      _ = _ := by rw [pow_add]; ring

end EllipsoidFitting.Graph.CostConstrainedWords

end
