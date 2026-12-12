import graph.overlap.dimension_bound
import graph.overlap.rough_count
import Mathlib.Algebra.Order.Field.GeomSum
import graph.coefficient_bounds

/-!
# Small coefficient word budget

This module collects the following parts, each in its own section:

- `deficit_mass`: Grouping the actual overlap weights by their integer dimension deficit
- `nonnegative_moments`: Reduction of signed trace moments to nonnegative, separated coefficients
- `normalized_coefficients`: Intrinsic coefficient bounds from normalized graph variance
- `small_coefficient_word_budget`: An arbitrarily small fixed fraction of the original coefficient budget
-/

/-! ## `deficit_mass` -/

section

/-!
# Grouping the actual overlap weights by their integer dimension deficit

The contraction mass below sums the actual finite overlap patterns. The
Gaussian dimension bound groups exactly by that statistic. A separate finite
geometric-sum lemma shows how a future reconstruction bound on each mass would
sum; no such reconstruction estimate is assumed as a theorem here.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

/-- The natural part of the integer deficit is bounded uniformly over every
pattern, including those whose contraction counts vanish. -/
theorem dimensionDeficit_toNat_le {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    (dimensionDeficit ts p).toNat ≤ 2 * (∑ i, (ts i).cost) + 1 := by
  unfold dimensionDeficit
  omega

/-- Actual aspect-weighted Wick contraction mass at a specified deficit.
Negative deficits have zero contraction count and hence add no mass at zero. -/
noncomputable def deficitContractionMass {k : ℕ} (ts : Fin k → DerivationTree)
    (z : ℝ) (r : ℕ) : ℝ :=
  ∑ p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape),
    if (dimensionDeficit ts p).toNat = r then
      z ^ Nat.card (Quotient p.square) * (overlapContractionCount p : ℝ) else 0

theorem deficitContractionMass_nonneg {k : ℕ} (ts : Fin k → DerivationTree)
    {z : ℝ} (hz : 0 ≤ z) (r : ℕ) : 0 ≤ deficitContractionMass ts z r := by
  apply Finset.sum_nonneg
  intro p _
  split_ifs <;> positivity

private theorem contraction_dimensionPower_eq_nat {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    (d : ℝ) ^ (-(dimensionDeficit ts p : ℝ)) * (overlapContractionCount p : ℝ) =
      (d : ℝ)⁻¹ ^ (dimensionDeficit ts p).toNat * (overlapContractionCount p : ℝ) := by
  by_cases hc : overlapContractionCount p = 0
  · simp only [hc, Nat.cast_zero, mul_zero]
  · have hn := dimensionDeficit_nonneg_of_contractionCount_ne_zero ts p hc
    have he : (dimensionDeficit ts p : ℝ) = ((dimensionDeficit ts p).toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hn).symm
    rw [he, Real.rpow_neg (Nat.cast_nonneg d), Real.rpow_natCast, inv_pow]

/-- The complete finite overlap sum is bounded by its actual deficit-indexed
contraction masses, with one inverse-dimension power for each unit of deficit. -/
theorem sum_overlapWeight_le_deficitMass {k : ℕ} (ts : Fin k → DerivationTree)
    {d m : ℕ} (hd : 0 < d) :
    (∑ p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape),
      overlapWeight d m p) ≤
      d * ∑ r ∈ Finset.range (2 * (∑ i, (ts i).cost) + 2),
        (d : ℝ)⁻¹ ^ r * deficitContractionMass ts ((m : ℝ) / (d : ℝ) ^ 2) r := by
  classical
  let P := TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)
  let z := (m : ℝ) / (d : ℝ) ^ 2
  let N := 2 * (∑ i, (ts i).cost) + 2
  let G (p : P) := (d : ℝ)⁻¹ ^ (dimensionDeficit ts p).toNat *
    (z ^ Nat.card (Quotient p.square) * (overlapContractionCount p : ℝ))
  have hp (p : P) : overlapWeight d m p ≤ d * G p := by
    have hh := overlapWeight_le_dimensionDeficit ts (m := m) hd p
    rw [mul_assoc ((d : ℝ) * _), contraction_dimensionPower_eq_nat ts d p] at hh
    convert hh using 1
    dsimp [G, z]
    ring
  have hsum : (∑ p : P, overlapWeight d m p) ≤ d * ∑ p : P, G p := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => hp p)
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset P)) (t := Finset.range N)
    (g := fun p => (dimensionDeficit ts p).toNat)
    (fun p _ => Finset.mem_range.mpr (by
      have hb := dimensionDeficit_toNat_le ts p
      dsimp [N]
      omega)) G
  apply hsum.trans_eq
  congr 1
  rw [← hpart]
  apply Finset.sum_congr rfl
  intro r _
  unfold deficitContractionMass
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases he : (dimensionDeficit ts p).toNat = r
  · simp only [G, z, he, ite_true]
  · simp only [he, ite_false, mul_zero]

/-- An explicit numerical mass bound sums geometrically. This lemma does not
assert that the actual overlap masses satisfy its hypothesis. -/
theorem deficitMass_geometric_tail_le {M H B : ℝ} {R : ℕ}
    (hM : 0 < M) (hH : 0 ≤ H) (hB : 0 ≤ B) (hsmall : B / M ≤ 1 / 2)
    (F : ℕ → ℝ) (hF : ∀ r ∈ Finset.Ico 1 (R + 1), F r ≤ H * B ^ r) :
    (∑ r ∈ Finset.Ico 1 (R + 1), M⁻¹ ^ r * F r) ≤ 2 * H * B / M := by
  have hratio : 0 ≤ B / M := div_nonneg hB hM.le
  have hratio1 : B / M < 1 := by linarith
  calc
    _ ≤ ∑ r ∈ Finset.Ico 1 (R + 1), M⁻¹ ^ r * (H * B ^ r) := by
      apply Finset.sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left (hF r hr) (pow_nonneg (inv_nonneg.mpr hM.le) _)
    _ = H * ∑ r ∈ Finset.Ico 1 (R + 1), (B / M) ^ r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [div_eq_mul_inv, mul_pow]
      ring
    _ ≤ H * ((B / M) / (1 - B / M)) := by
      apply mul_le_mul_of_nonneg_left _ hH
      simpa only [pow_one] using (geom_sum_Ico_le_of_lt_one hratio hratio1
        (m := 1) (n := R + 1))
    _ ≤ _ := by
      have hden : 0 < 1 - B / M := by linarith
      have hgeo : (B / M) / (1 - B / M) ≤ 2 * (B / M) := by
        apply (div_le_iff₀ hden).mpr
        nlinarith [mul_nonneg hratio (sub_nonneg.mpr hsmall)]
      have hh := mul_le_mul_of_nonneg_left hgeo hH
      convert hh using 1
      ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `nonnegative_moments` -/

section

/-!
# Reduction of signed trace moments to nonnegative, separated coefficients

Isomorphic graph coefficients must be collected before taking absolute values.
After collection, the variance kernel is diagonal, so absolute values preserve
leading variance. Every exact Gaussian overlap weight is nonnegative; hence the
absolute trace moment is bounded by that of the collected absolute expansion.
The reduction preserves support budgets and contracts the coefficient budget.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.NonnegativeMoments

open Quantitative ProperRecursion IsomorphismReduction OriginalEstimatesProof

/-- There is at most one supported representative of every actual graph class. -/
def Separated (f : DerivationTree →₀ ℝ) : Prop :=
  ∀ t ∈ f.support, ∀ u ∈ f.support,
    Nonempty (BipartiteShape.Iso (Cactus.encode t).toShape
      (Cactus.encode u).toShape) → t = u

noncomputable def absolute (f : DerivationTree →₀ ℝ) : DerivationTree →₀ ℝ :=
  Finsupp.mapRange abs (abs_zero : |(0 : ℝ)| = 0) f

@[simp] theorem absolute_apply (f : DerivationTree →₀ ℝ) (t : DerivationTree) :
    absolute f t = |f t| := rfl

@[simp] theorem absolute_support (f : DerivationTree →₀ ℝ) :
    (absolute f).support = f.support := by
  ext t
  simp only [Finsupp.mem_support_iff, absolute_apply, abs_ne_zero]

@[simp] theorem absolute_l1 (f : DerivationTree →₀ ℝ) :
    finiteCoefficientL1 (absolute f) = finiteCoefficientL1 f := by
  simp only [finiteCoefficientL1, Finsupp.sum, absolute_support, absolute_apply, abs_abs]

theorem absolute_nonneg (f : DerivationTree →₀ ℝ) (t : DerivationTree) :
    0 ≤ absolute f t := abs_nonneg _

theorem absolute_separated {f : DerivationTree →₀ ℝ} (hf : Separated f) :
    Separated (absolute f) := by
  simpa only [Separated, absolute_support] using hf

/-- On a separated expansion all cross-class covariance terms vanish. -/
theorem variance_diagonal {f : DerivationTree →₀ ℝ} (hf : Separated f) (z : ℝ) :
    leadingVariance z f =
      ∑ t ∈ f.support, (f t) ^ 2 * Cactus.leadingCovariance z t t := by
  unfold leadingVariance
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.sum_eq_single t]
  · ring
  · intro u hu hut
    have hc : Cactus.graphClass t ≠ Cactus.graphClass u := by
      intro heq
      exact hut (hf t ht u hu ((Cactus.graphClass_eq_iff t u).mp heq)).symm
    rw [Cactus.leadingCovariance_eq_classWeight, ite_eq_right hc]
    ring
  · intro hnot
    exact (hnot ht).elim

/-- Absolute values preserve the leading variance AFTER graph-class collection. -/
theorem absolute_variance {f : DerivationTree →₀ ℝ} (hf : Separated f) (z : ℝ) :
    leadingVariance z (absolute f) = leadingVariance z f := by
  rw [variance_diagonal (absolute_separated hf), variance_diagonal hf]
  simp only [absolute_support, absolute_apply, sq_abs]

private theorem overlap_sum_nonneg {d m k : ℕ} (f : DerivationTree →₀ ℝ)
    (ts : Fin k → f.support) :
    0 ≤ ∑ p : TraceOverlapPattern (fun i => (Cactus.encode (ts i).val).toShape),
      overlapWeight d m p :=
  Finset.sum_nonneg (fun p _ => overlapWeight_nonneg d m p)

/-- Absolute values dominate every positive-order Gaussian trace moment. -/
theorem absolute_trace_moment {d m k : ℕ} (f : DerivationTree →₀ ℝ) (hk : 0 < k) :
    |∫ v, (evaluate v f ^ k).trace ∂gaussianSample d m| ≤
      ∫ v, (evaluate v (absolute f) ^ k).trace ∂gaussianSample d m := by
  rw [evaluate_trace_overlap_expansion f k hk,
    evaluate_trace_overlap_expansion (absolute f) k hk]
  let e : f.support ≃ (absolute f).support :=
    { toFun := fun t => ⟨t.val, by simpa only [absolute_support] using t.property⟩
      invFun := fun t => ⟨t.val, by simpa only [absolute_support] using t.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E : (Fin k → f.support) ≃ (Fin k → (absolute f).support) :=
    Equiv.piCongrRight (fun _ => e)
  unfold traceOverlapSum
  calc
    _ ≤ ∑ ts : Fin k → f.support,
        |(∏ i, f (ts i).val) *
          ∑ p : TraceOverlapPattern (fun i => (Cactus.encode (ts i).val).toShape),
            overlapWeight d m p| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Fintype.sum_equiv E
      intro ts
      change |(∏ i, f (ts i).val) *
          ∑ p : TraceOverlapPattern (fun i => (Cactus.encode (ts i).val).toShape),
            overlapWeight d m p| =
        (∏ i, |f (ts i).val|) *
          ∑ p : TraceOverlapPattern (fun i => (Cactus.encode (ts i).val).toShape),
            overlapWeight d m p
      rw [abs_mul, Finset.abs_prod, abs_of_nonneg (overlap_sum_nonneg f ts)]

/-- The zeroth trace moment is unchanged, including in dimension zero. -/
theorem absolute_trace_moment_all {d m : ℕ} (f : DerivationTree →₀ ℝ) (k : ℕ) :
    |∫ v, (evaluate v f ^ k).trace ∂gaussianSample d m| ≤
      ∫ v, (evaluate v (absolute f) ^ k).trace ∂gaussianSample d m := by
  by_cases hk : k = 0
  · simp [hk]
  · exact absolute_trace_moment f (Nat.pos_of_ne_zero hk)

/-- The complete coefficient reduction for the global moment count. No sign,
positivity of the aspect ratio, or lower dimension assumptions are needed. -/
theorem exists_nonnegative_separated_majorant (f : DerivationTree →₀ ℝ) :
    ∃ g : DerivationTree →₀ ℝ,
      g.support ⊆ f.support ∧ finiteCoefficientL1 g ≤ finiteCoefficientL1 f ∧
      Separated g ∧ (∀ t, 0 ≤ g t) ∧
      (∀ z : ℝ, leadingVariance z g = leadingVariance z f) ∧
      (∀ d m k : ℕ,
        |∫ v, (evaluate v f ^ k).trace ∂gaussianSample d m| ≤
          ∫ v, (evaluate v g ^ k).trace ∂gaussianSample d m) := by
  refine ⟨absolute (collect f), ?_, ?_, ?_, absolute_nonneg _, ?_, ?_⟩
  · simpa only [absolute_support] using collect_support f
  · rw [absolute_l1]
    exact finiteCoefficientL1_mapDomain_le _ f
  · exact absolute_separated (collect_reduced f)
  · intro z
    rw [absolute_variance (collect_reduced f), collect_variance]
  · intro d m k
    have heq : (∫ v, (evaluate v f ^ k).trace ∂gaussianSample d m) =
        ∫ v, (evaluate v (collect f) ^ k).trace ∂gaussianSample d m := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun v => by
        change (evaluate v f ^ k).trace = (evaluate v (collect f) ^ k).trace
        rw [collect_evaluate])
    rw [heq]
    exact absolute_trace_moment_all (collect f) k

end EllipsoidFitting.Graph.NonnegativeMoments

end

/-! ## `normalized_coefficients` -/

section

/-!
# Intrinsic coefficient bounds from normalized graph variance

After collecting graph isomorphism classes, every diagonal variance weight is
at least `8⁻cost` throughout the calibrated aspect window. Normalization thus
bounds each coefficient and, through the degree-independent derivation count,
its total absolute mass. For scalar trace words, this gives the exact allowed
coefficient-budget exponent `3 Dv`, with only a quadratic exponential in the
word length. No probabilistic estimate or reconstruction count is assumed.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.NormalizedCoefficients

open Quantitative ProperRecursion NonnegativeMoments

private theorem leadingCovariance_self_ge {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (t : DerivationTree) :
    (1 / 8 : ℝ) ^ t.cost ≤ Cactus.leadingCovariance γ t t := by
  have hcard : 1 ≤ (Fintype.card
      (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode t).toShape) : ℝ) := by
    have hc :
      0 < Fintype.card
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

/-- In a separated variance-one expansion, a supported coefficient has square
at most `8^cost` throughout the fixed lower aspect window. -/
theorem coefficient_sq_le_eight_pow_cost {f : DerivationTree →₀ ℝ}
    (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hvar : leadingVariance γ f = 1) {t : DerivationTree} (ht : t ∈ f.support) :
    (f t) ^ 2 ≤ (8 : ℝ) ^ t.cost := by
  have hγ0 : 0 ≤ γ := by linarith
  have hmass : (f t) ^ 2 * Cactus.leadingCovariance γ t t ≤ 1 := by
    have hsingle := Finset.single_le_sum (s := f.support)
      (f := fun u => (f u) ^ 2 * Cactus.leadingCovariance γ u u)
      (fun u _ => mul_nonneg (sq_nonneg _) (Cactus.leadingCovariance_nonneg hγ0 u u)) ht
    rw [← variance_diagonal hf γ, hvar] at hsingle
    exact hsingle
  have hsmall : (f t) ^ 2 * (1 / 8 : ℝ) ^ t.cost ≤ 1 :=
    (mul_le_mul_of_nonneg_left (leadingCovariance_self_ge hγ t) (sq_nonneg _)).trans hmass
  have hinv : (1 / 8 : ℝ) ^ t.cost * (8 : ℝ) ^ t.cost = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (f t) ^ 2 = ((f t) ^ 2 * (1 / 8 : ℝ) ^ t.cost) * (8 : ℝ) ^ t.cost := by
      rw [mul_assoc, hinv, mul_one]
    _ ≤ 1 * (8 : ℝ) ^ t.cost :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := one_mul _

theorem coefficient_abs_le_five_pow_cost {f : DerivationTree →₀ ℝ}
    (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hvar : leadingVariance γ f = 1) {t : DerivationTree} (ht : t ∈ f.support) :
    |f t| ≤ (5 : ℝ) ^ t.cost := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  apply (coefficient_sq_le_eight_pow_cost hf hγ hvar ht).trans
  calc
    (8 : ℝ) ^ t.cost ≤ ((5 : ℝ) ^ 2) ^ t.cost :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((5 : ℝ) ^ t.cost) ^ 2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 t.cost]

/-- A variance-one separated expansion has an intrinsic finite coefficient
budget. No coefficient bound from a particular iterative construction is used. -/
theorem l1_le_intrinsic {f : DerivationTree →₀ ℝ}
    (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hvar : leadingVariance γ f = 1) {Dv : ℕ}
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) :
    finiteCoefficientL1 f ≤ ((2 * Dv + 1 : ℕ) : ℝ) * 80 ^ Dv := by
  apply tree_coefficient_envelope f Dv
  · intro t ht
    have h := hsize t ht
    rw [Cactus.encode_vertexCount] at h
    omega
  · intro t ht
    exact coefficient_abs_le_five_pow_cost hf hγ hvar ht

theorem l1_le_exp {f : DerivationTree →₀ ℝ}
    (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hvar : leadingVariance γ f = 1) {Dv : ℕ}
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) :
    finiteCoefficientL1 f ≤ Real.exp (85 * ((Dv : ℝ) + 1)) := by
  have h := l1_le_intrinsic hf hγ hvar hsize
  have hexp := three_coefficient_bound_le_exp Dv
  have hn : (0 : ℝ) ≤ ((2 * Dv + 1 : ℕ) : ℝ) * 80 ^ Dv := by positivity
  linarith

/-- The coefficient mass of a scalar trace word uses at most the required
`A^(3 Dv)` budget. The remaining factor depends only on its word length. -/
theorem l1_pow_le_budget_mul_exp {f : DerivationTree →₀ ℝ}
    (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hvar : leadingVariance γ f = 1) {Dv : ℕ}
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    {A : ℝ} (hA : finiteCoefficientL1 f ≤ A) (k : ℕ) :
    finiteCoefficientL1 f ^ k ≤
      (max 1 A) ^ (3 * Dv) * Real.exp (85 * ((k : ℝ) + 1) ^ 2) := by
  have hbase : (1 : ℝ) ≤ max 1 A := le_max_left _ _
  have hbase0 : (0 : ℝ) ≤ max 1 A := zero_le_one.trans hbase
  have hpowbase : (1 : ℝ) ≤ (max 1 A) ^ (3 * Dv) := one_le_pow₀ hbase
  by_cases hk : k ≤ 3 * Dv
  · have hL : finiteCoefficientL1 f ≤ max 1 A := hA.trans (le_max_right _ _)
    have hpow := pow_le_pow_left₀ (finiteCoefficientL1_nonneg f) hL k
    have he : (1 : ℝ) ≤ Real.exp (85 * ((k : ℝ) + 1) ^ 2) :=
      Real.one_le_exp (by positivity)
    exact hpow.trans ((pow_le_pow_right₀ hbase hk).trans
      (le_mul_of_one_le_right (pow_nonneg hbase0 _) he))
  · have hD : Dv ≤ k := by omega
    have hDR : (Dv : ℝ) ≤ k := by exact_mod_cast hD
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hprod : (k : ℝ) * ((Dv : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hDR 1) hk0
      nlinarith
    have hpow : finiteCoefficientL1 f ^ k ≤
        Real.exp (85 * (k : ℝ) * ((Dv : ℝ) + 1)) := by
      calc
        _ ≤ (Real.exp (85 * ((Dv : ℝ) + 1))) ^ k :=
          pow_le_pow_left₀ (finiteCoefficientL1_nonneg f) (l1_le_exp hf hγ hvar hsize) k
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have he : finiteCoefficientL1 f ^ k ≤ Real.exp (85 * ((k : ℝ) + 1) ^ 2) :=
      hpow.trans (Real.exp_le_exp.mpr (by nlinarith))
    exact he.trans (le_mul_of_one_le_left (Real.exp_nonneg _) hpowbase)

theorem sum_word_abs_coefficients_eq_l1_pow (f : DerivationTree →₀ ℝ) (k : ℕ) :
    (∑ ts : Fin k → f.support, ∏ i, |f (ts i).val|) = finiteCoefficientL1 f ^ k := by
  classical
  have hsum : (∑ t : f.support, |f t.val|) = finiteCoefficientL1 f := by
    unfold finiteCoefficientL1 Finsupp.sum
    rw [Finset.univ_eq_attach]
    exact f.support.sum_attach (fun t => |f t|)
  calc
    _ = (∑ t : f.support, |f t.val|) ^ k :=
      (Fintype.sum_pow (fun t : f.support => |f t.val|) k).symm
    _ = _ := congrArg (fun x : ℝ => x ^ k) hsum

theorem sum_word_abs_coefficients_le_budget_mul_exp {f : DerivationTree →₀ ℝ}
    (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hvar : leadingVariance γ f = 1) {Dv : ℕ}
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    {A : ℝ} (hA : finiteCoefficientL1 f ≤ A) (k : ℕ) :
    (∑ ts : Fin k → f.support, ∏ i, |f (ts i).val|) ≤
      (max 1 A) ^ (3 * Dv) * Real.exp (85 * ((k : ℝ) + 1) ^ 2) := by
  rw [sum_word_abs_coefficients_eq_l1_pow]
  exact l1_pow_le_budget_mul_exp hf hγ hvar hsize hA k

end EllipsoidFitting.Graph.NormalizedCoefficients

end

/-! ## `small_coefficient_word_budget` -/

section

/-! # An arbitrarily small fixed fraction of the original coefficient budget -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.NormalizedCoefficients
open Quantitative ProperRecursion NonnegativeMoments

/-- A larger fixed arity exponential allows the A-budget exponent D/L,
which is useful only in the large-noise regime. -/
theorem l1_pow_le_fractional_budget_mul_exp {f : DerivationTree →₀ ℝ}
    (hf : Separated f) {γ : ℝ} (hγ : 1/4 ≤ γ) (hvar : leadingVariance γ f = 1)
    {D : ℕ} (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    {A : ℝ} (hA : finiteCoefficientL1 f ≤ A) (L : ℕ) (hL : 0 < L) (j : ℕ) :
    finiteCoefficientL1 f^j ≤ (max 1 A)^(D/L)*Real.exp (85*(L : ℝ)*((j : ℝ)+1)^2) := by
  have hbase : 1 ≤ max 1 A := le_max_left _ _
  have hbase0 : 0 ≤ max 1 A := zero_le_one.trans hbase
  have hbudget1 : 1 ≤ (max 1 A)^(D/L) := one_le_pow₀ hbase
  by_cases hj : j ≤ D/L
  · have hp : finiteCoefficientL1 f^j ≤ (max 1 A)^(D/L) :=
      (pow_le_pow_left₀ (finiteCoefficientL1_nonneg f) (hA.trans (le_max_right _ _)) j).trans
        (pow_le_pow_right₀ hbase hj)
    exact hp.trans (le_mul_of_one_le_right (pow_nonneg hbase0 _) (Real.one_le_exp (by positivity)))
  · have hD : D < j*L := (Nat.div_lt_iff_lt_mul hL).mp (by omega)
    have hDR : (D : ℝ)+1 ≤ (j : ℝ)*L := by exact_mod_cast (by omega : D+1 ≤ j*L)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hjL := mul_le_mul_of_nonneg_left hDR hj0
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hs : (j : ℝ)*((D : ℝ)+1) ≤ (L : ℝ)*((j : ℝ)+1)^2 := by nlinarith
    have hp : finiteCoefficientL1 f^j ≤ Real.exp (85*(j : ℝ)*((D : ℝ)+1)) := by
      calc
        _ ≤ (Real.exp (85*((D : ℝ)+1)))^j :=
          pow_le_pow_left₀ (finiteCoefficientL1_nonneg f) (l1_le_exp hf hγ hvar hsize) j
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    exact (hp.trans (Real.exp_le_exp.mpr (by nlinarith))).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) hbudget1)

end EllipsoidFitting.Graph.NormalizedCoefficients

end
