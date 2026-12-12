import graph.ideal.power_weight
import graph.ideal.dyck_count
import graph.finite.label.deficit
import graph.small_coefficient_word_budget
import graph.ideal.word_weight
import graph.scalar.nonideal_trace

/-!
# Trace decomposition

This module collects the following parts, each in its own section:

- `catalan_equality`: Exact Catalan leading contribution
- `label_depletion`: Finite-label depletion of the complete ideal contribution
- `trace_decomposition`: Exact ideal and positive-deficit decomposition of actual trace moments
-/

/-! ## `catalan_equality` -/

section

/-!
# Exact Catalan leading contribution

Genuine reconstruction gives equality of the actual power-label ideal sum
with its Dyck code sum. Every valid nonempty word contracts to the same
variance power, and there are exactly Catalan many valid words. Empty traces
are excluded from this ideal-overlap identity: their matrix root is the
separate constant moment, not an empty zero-deficit overlap.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

private theorem weightedCodeMass_eq_dyck_even {T : Type*} [Fintype T]
    (d m : ℕ) (tree : T → DerivationTree) (c : T → ℝ) {γ : ℝ}
    (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (k : ℕ)
    (hk : 0 < k) (heven : Even k) (bits : DyckBits k) :
    weightedCodeMass d m tree c k bits.val =
      (d : ℝ) * familyLeadingVariance γ tree c ^ (k / 2) := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => simp at heven
      | succ k =>
        cases k with
        | zero => simpa using weightedCodeMass_two d m tree c bits.val hγ
        | succ n =>
          let a : SelectedBitPeak bits.val :=
            Classical.choice (selectedBitPeak_nonempty_of_dyck bits)
          let : Unique (SelectedBitPeak bits.val) := uniqueOfSubsingleton a
          rw [weightedCodeMass_step n d m tree c bits.val hγ, Fintype.sum_unique]
          let child : DyckBits (n + 1) :=
            ⟨(fun r => bits.val (adjacentSkip (default : SelectedBitPeak bits.val).val r)),
              dyckBits_delete_selected bits (default : SelectedBitPeak bits.val)⟩
          have hchildEven : Even (n + 1) := by
            obtain ⟨r, hr⟩ := heven
            exact ⟨r - 1, by omega⟩
          have ht := ih (n + 1) (by omega) (by omega) hchildEven child
          change familyLeadingVariance γ tree c *
            weightedCodeMass d m tree c (n + 1) child.val = _
          rw [ht, show (n + 3) / 2 = (n + 1) / 2 + 1 by omega, pow_succ]
          ring

/-- Every valid nonempty original word contracts to the same leading variance
power. The two-block covariance is the terminal case. -/
theorem weightedCodeMass_eq_dyck {T : Type*} [Fintype T]
    (d m : ℕ) (tree : T → DerivationTree) (c : T → ℝ) {γ : ℝ}
    (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (q : ℕ)
    (bits : DyckBits (2 * (q + 1))) :
    weightedCodeMass d m tree c (2 * (q + 1)) bits.val =
      (d : ℝ) * familyLeadingVariance γ tree c ^ (q + 1) := by
  simpa only [Nat.mul_div_cancel_left (q + 1) (by decide : 0 < 2)] using
    weightedCodeMass_eq_dyck_even d m tree c hγ (2 * (q + 1))
      (by omega) ⟨q + 1, by omega⟩ bits

/-- Power labels describe the ideal leading contribution, before finite
injective-label depletion is applied. -/
noncomputable def idealPowerTraceContribution (d m : ℕ) (f : DerivationTree →₀ ℝ) (k : ℕ) : ℝ :=
  ∑ ts : Fin k → f.support, (∏ i, f (ts i).val) *
    ∑ p : IdealOverlap (fun i => (ts i).val) d, overlapPowerWeight d m p.val

/-- Exact leading Catalan contribution, including all supported tree words,
all signed coefficients, graph-isomorphism multiplicities, and the trace root.
The exponent is positive; the empty matrix moment is treated separately. -/
theorem idealPowerTraceContribution_eq_catalan {d m : ℕ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) {γ : ℝ}
    (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (q : ℕ) :
    idealPowerTraceContribution d m f (2 * (q + 1)) =
      (d : ℝ) * (catalan (q + 1) : ℝ) * (leadingVariance γ f) ^ (q + 1) := by
  classical
  have hcard : Fintype.card (DyckBits (2 * (q + 1))) = catalan (q + 1) := by
    simpa only [Nat.card_eq_fintype_card] using dyckBits_card_eq_catalan (q + 1)
  calc
    _ = ∑ bits : DyckBits (2 * (q + 1)),
        weightedCodeMass d m (fun t : f.support => t.val) (fun t => f t.val)
          (2 * (q + 1)) bits.val := by
      unfold idealPowerTraceContribution
      simp_rw [sum_idealOverlap_power_eq_codes hd]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [weightedCodeMass, Finset.mul_sum]
    _ = ∑ _bits : DyckBits (2 * (q + 1)),
        (d : ℝ) * (leadingVariance γ f) ^ (q + 1) := by
      apply Finset.sum_congr rfl
      intro bits _
      simpa only [familyLeadingVariance_support] using
        weightedCodeMass_eq_dyck d m (fun t : f.support => t.val) (fun t => f t.val) hγ q bits
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `label_depletion` -/

section

/-!
# Finite-label depletion of the complete ideal contribution

The leading power-label normalization is exact, while injective finite labels
contribute one elementary birthday-collision factor for each quotient color.
Zero deficit bounds both class counts by three times the total decorated cost.
The resulting comparison is valid even when there are too few available labels.
Signed coefficients are paid by the absolute expansion; after graph-class
separation its leading variance is unchanged.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion NonnegativeMoments

theorem overlapPowerWeight_nonneg {k : ℕ} {τ : Fin k → BipartiteShape}
    (d m : ℕ) (p : TraceOverlapPattern τ) : 0 ≤ overlapPowerWeight d m p := by
  unfold overlapPowerWeight
  exact mul_nonneg (by positivity) (overlapMoment_nonneg d p)

/-- The two quotient colors have exactly their finite injective-label ratios. -/
theorem overlapWeight_eq_power_mul_finiteLabelFactor {k : ℕ}
    {τ : Fin k → BipartiteShape} {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (p : TraceOverlapPattern τ) :
    overlapWeight d m p = overlapPowerWeight d m p *
      finiteLabelFactor d m (Nat.card (Quotient p.circle)) (Nat.card (Quotient p.square)) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  change (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
      (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * overlapMoment d p = _
  unfold overlapPowerWeight finiteLabelFactor finiteLabelRatio
  field_simp [hdR, hmR]

/-- A pointwise finite-label error, with the actual quotient class counts. -/
theorem overlapPowerWeight_sub_overlapWeight_le {k : ℕ}
    {τ : Fin k → BipartiteShape} {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (p : TraceOverlapPattern τ) :
    0 ≤ overlapPowerWeight d m p - overlapWeight d m p ∧
      overlapPowerWeight d m p - overlapWeight d m p ≤
        ((Nat.card (Quotient p.circle) : ℝ) ^ 2 / d +
          (Nat.card (Quotient p.square) : ℝ) ^ 2 / m) * overlapPowerWeight d m p := by
  rw [overlapWeight_eq_power_mul_finiteLabelFactor hd hm p]
  have heq : overlapPowerWeight d m p - overlapPowerWeight d m p *
      finiteLabelFactor d m (Nat.card (Quotient p.circle)) (Nat.card (Quotient p.square)) =
      (1 - finiteLabelFactor d m (Nat.card (Quotient p.circle))
        (Nat.card (Quotient p.square))) * overlapPowerWeight d m p := by ring
  rw [heq]
  have hh := finiteLabelFactor_deficit_le hd hm
    (Nat.card (Quotient p.circle)) (Nat.card (Quotient p.square))
  exact ⟨mul_nonneg hh.1 (overlapPowerWeight_nonneg d m p),
    mul_le_mul_of_nonneg_right hh.2 (overlapPowerWeight_nonneg d m p)⟩

/-- The zero-deficit identity itself bounds both quotient colors. The trace
is nonempty, so the total cost is positive and absorbs its one root circle. -/
theorem idealOverlap_label_cards_le {k d : ℕ} (hk : 0 < k)
    (ts : Fin k → DerivationTree) (p : IdealOverlap ts d) :
    Nat.card (Quotient p.val.square) ≤ ∑ i, (ts i).cost ∧
      Nat.card (Quotient p.val.circle) ≤ 3 * ∑ i, (ts i).cost := by
  let i : Fin k := ⟨0, hk⟩
  have hi : (ts i).cost ≤ ∑ j, (ts j).cost :=
    Finset.single_le_sum (f := fun j => (ts j).cost)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hp := (ts i).cost_pos
  have hdef := p.property.2
  unfold dimensionDeficit at hdef
  omega

/-- A uniform relative deficit for one actual ideal overlap. -/
theorem idealOverlap_label_depletion_le {k d m B : ℕ} (hk : 0 < k)
    (hd : 0 < d) (hm : 0 < m) (ts : Fin k → DerivationTree)
    (p : IdealOverlap ts d) (hcost : (∑ i, (ts i).cost) ≤ B) :
    0 ≤ overlapPowerWeight d m p.val - overlapWeight d m p.val ∧
      overlapPowerWeight d m p.val - overlapWeight d m p.val ≤
        (9 * (B : ℝ) ^ 2 * (1 / d + 1 / m)) * overlapPowerWeight d m p.val := by
  have hlabels := idealOverlap_label_cards_le hk ts p
  have hs : (Nat.card (Quotient p.val.square) : ℝ) ≤ 3 * (B : ℝ) := by
    exact_mod_cast (show Nat.card (Quotient p.val.square) ≤ 3 * B by omega)
  have hc : (Nat.card (Quotient p.val.circle) : ℝ) ≤ 3 * (B : ℝ) := by
    exact_mod_cast (hlabels.2.trans (Nat.mul_le_mul_left 3 hcost))
  have hsq : (Nat.card (Quotient p.val.square) : ℝ) ^ 2 ≤ (3 * (B : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
  have hci : (Nat.card (Quotient p.val.circle) : ℝ) ^ 2 ≤ (3 * (B : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
  have hh := overlapPowerWeight_sub_overlapWeight_le hd hm p.val
  refine ⟨hh.1, hh.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (overlapPowerWeight_nonneg d m p.val)
  calc
    _ ≤ (3 * (B : ℝ)) ^ 2 / d + (3 * (B : ℝ)) ^ 2 / m :=
      add_le_add (div_le_div_of_nonneg_right hci (Nat.cast_nonneg _))
        (div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _))
    _ = _ := by ring

theorem idealOverlap_sum_label_depletion_le {k d m B : ℕ} (hk : 0 < k)
    (hd : 0 < d) (hm : 0 < m) (ts : Fin k → DerivationTree)
    (hcost : (∑ i, (ts i).cost) ≤ B) :
    0 ≤ (∑ p : IdealOverlap ts d, overlapPowerWeight d m p.val) -
      (∑ p : IdealOverlap ts d, overlapWeight d m p.val) ∧
    (∑ p : IdealOverlap ts d, overlapPowerWeight d m p.val) -
        (∑ p : IdealOverlap ts d, overlapWeight d m p.val) ≤
      (9 * (B : ℝ) ^ 2 * (1 / d + 1 / m)) *
        (∑ p : IdealOverlap ts d, overlapPowerWeight d m p.val) := by
  rw [← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg (fun p _ =>
      (idealOverlap_label_depletion_le hk hd hm ts p hcost).1)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ =>
      (idealOverlap_label_depletion_le hk hd hm ts p hcost).2)

private theorem supported_word_cost_le {k D : ℕ} (f : DerivationTree →₀ ℝ)
    (hcost : ∀ t ∈ f.support, t.cost ≤ D) (ts : Fin k → f.support) :
    (∑ i, (ts i).val.cost) ≤ k * D := by
  calc
    _ ≤ ∑ _i : Fin k, D := Finset.sum_le_sum (fun i _ => hcost _ (ts i).property)
    _ = _ := by simp

/-- Signed ideal errors are bounded by the complete absolute-coefficient
leading contribution, with no loss for the number of supported graphs. -/
theorem idealTraceContribution_abs_power_deficit_le {k d m D : ℕ}
    (hk : 0 < k) (hd : 0 < d) (hm : 0 < m) (f : DerivationTree →₀ ℝ)
    (hcost : ∀ t ∈ f.support, t.cost ≤ D) :
    |idealPowerTraceContribution d m f k - idealTraceContribution d m f k| ≤
      (9 * ((k * D : ℕ) : ℝ) ^ 2 * (1 / d + 1 / m)) *
        idealPowerTraceContribution d m (absolute f) k := by
  classical
  let E : ℝ := 9 * ((k * D : ℕ) : ℝ) ^ 2 * (1 / d + 1 / m)
  let P (ts : Fin k → f.support) :=
    ∑ p : IdealOverlap (fun i => (ts i).val) d, overlapPowerWeight d m p.val
  let L (ts : Fin k → f.support) :=
    ∑ p : IdealOverlap (fun i => (ts i).val) d, overlapWeight d m p.val
  have hword (ts : Fin k → f.support) : 0 ≤ P ts - L ts ∧ P ts - L ts ≤ E * P ts :=
    idealOverlap_sum_label_depletion_le hk hd hm _ (supported_word_cost_le f hcost ts)
  have hdiff : idealPowerTraceContribution d m f k - idealTraceContribution d m f k =
      ∑ ts : Fin k → f.support, (∏ i, f (ts i).val) * (P ts - L ts) := by
    unfold idealPowerTraceContribution idealTraceContribution
    simp only [mul_sub, Finset.sum_sub_distrib, P, L]
  let e : f.support ≃ (absolute f).support :=
    { toFun := fun t => ⟨t.val, by simpa only [absolute_support] using t.property⟩
      invFun := fun t => ⟨t.val, by simpa only [absolute_support] using t.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eword : (Fin k → f.support) ≃ (Fin k → (absolute f).support) :=
    Equiv.piCongrRight (fun _ => e)
  have habs : (∑ ts : Fin k → f.support, (∏ i, |f (ts i).val|) * P ts) =
      idealPowerTraceContribution d m (absolute f) k := by
    unfold idealPowerTraceContribution
    apply Fintype.sum_equiv eword
    intro ts
    rfl
  rw [hdiff]
  calc
    _ ≤ ∑ ts : Fin k → f.support,
        |(∏ i, f (ts i).val) * (P ts - L ts)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ts : Fin k → f.support,
        (∏ i, |f (ts i).val|) * (P ts - L ts) := by
      apply Finset.sum_congr rfl
      intro ts _
      rw [abs_mul, Finset.abs_prod, abs_of_nonneg (hword ts).1]
    _ ≤ ∑ ts : Fin k → f.support, E * ((∏ i, |f (ts i).val|) * P ts) := by
      apply Finset.sum_le_sum
      intro ts _
      calc
        _ ≤ (∏ i, |f (ts i).val|) * (E * P ts) :=
          mul_le_mul_of_nonneg_left (hword ts).2 (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
        _ = _ := by ring
    _ = _ := by rw [← Finset.mul_sum, habs]

/-- After class separation, the absolute expansion has exactly the same
leading variance. Thus finite ideal labels have a relative Catalan error. -/
theorem idealTraceContribution_catalan_error_le {d m D : ℕ}
    (hd : 0 < d) (hm : 0 < m) (f : DerivationTree →₀ ℝ)
    (hf : Separated f) (hcost : ∀ t ∈ f.support, t.cost ≤ D) {γ : ℝ}
    (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (q : ℕ) :
    |idealTraceContribution d m f (2 * (q + 1)) -
        (d : ℝ) * (catalan (q + 1) : ℝ) * (leadingVariance γ f) ^ (q + 1)| ≤
      (9 * (((2 * (q + 1)) * D : ℕ) : ℝ) ^ 2 * (1 / d + 1 / m)) *
        ((d : ℝ) * (catalan (q + 1) : ℝ) * (leadingVariance γ f) ^ (q + 1)) := by
  have hh := idealTraceContribution_abs_power_deficit_le
    (by omega : 0 < 2 * (q + 1)) hd hm f hcost
  rw [idealPowerTraceContribution_eq_catalan hd f hγ,
    idealPowerTraceContribution_eq_catalan hd (absolute f) hγ,
    absolute_variance hf] at hh
  rwa [abs_sub_comm] at hh

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `trace_decomposition` -/

section

/-!
# Exact ideal and positive-deficit decomposition of actual trace moments

Zero Gaussian moments contribute zero overlap weight. Every remaining overlap
has nonnegative integer deficit, so the ideal and strictly positive-deficit
parts exhaust the exact nonempty trace expansion. Taking absolute values pays
only the existing positive-deficit coefficient sum.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

theorem overlapWeight_eq_zero_of_moment_eq_zero {k : ℕ}
    {τ : Fin k → BipartiteShape} (d m : ℕ) (p : TraceOverlapPattern τ)
    (h : overlapMoment d p = 0) : overlapWeight d m p = 0 := by
  change (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
    (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * overlapMoment d p = 0
  rw [h, mul_zero]

/-- The complete overlap sum has exactly two surviving deficit ranges. -/
theorem sum_overlapWeight_eq_ideal_add_positiveDeficit {k d m : ℕ}
    (ts : Fin k → DerivationTree) :
    (∑ p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape),
      overlapWeight d m p) =
      (∑ p : IdealOverlap ts d, overlapWeight d m p.val) +
        positiveDeficitTraceContribution ts d m := by
  classical
  let P := TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)
  have hpoint (p : P) : overlapWeight d m p =
      (if overlapMoment d p ≠ 0 ∧ dimensionDeficit ts p = 0 then overlapWeight d m p else 0) +
        (if 0 < dimensionDeficit ts p then overlapWeight d m p else 0) := by
    by_cases hm : overlapMoment d p = 0
    · have hw := overlapWeight_eq_zero_of_moment_eq_zero d m p hm
      simp only [hw, ite_self, add_zero]
    · have hnonneg := dimensionDeficit_nonneg ts d p hm
      by_cases hz : dimensionDeficit ts p = 0
      · rw [ite_eq_left ⟨hm, hz⟩,
          ite_eq_right (show ¬0 < dimensionDeficit ts p by omega), add_zero]
      · have hpos : 0 < dimensionDeficit ts p := by omega
        simp only [hz, and_false, ite_false, hpos, ite_true, zero_add]
  have hideal : (∑ p : P,
      if overlapMoment d p ≠ 0 ∧ dimensionDeficit ts p = 0 then overlapWeight d m p else 0) =
      ∑ p : IdealOverlap ts d, overlapWeight d m p.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _
      (by intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
  calc
    _ = ∑ p : P, ((if overlapMoment d p ≠ 0 ∧ dimensionDeficit ts p = 0
        then overlapWeight d m p else 0) +
        (if 0 < dimensionDeficit ts p then overlapWeight d m p else 0)) :=
      Finset.sum_congr rfl (fun p _ => hpoint p)
    _ = _ := by
      rw [Finset.sum_add_distrib, hideal]
      congr 1
      exact (Finset.sum_filter _ _).symm

/-- The signed positive-deficit contribution of all supported tree words. -/
noncomputable def signedPositiveDeficitTraceContribution (d m : ℕ)
    (f : DerivationTree →₀ ℝ) (k : ℕ) : ℝ :=
  ∑ ts : Fin k → f.support, (∏ i, f (ts i).val) *
    positiveDeficitTraceContribution (fun i => (ts i).val) d m

/-- Exact decomposition of the actual positive-order Gaussian trace moment. -/
theorem evaluate_trace_eq_ideal_add_positiveDeficit {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (k : ℕ) (hk : 0 < k) :
    (∫ v, (evaluate v f ^ k).trace ∂gaussianSample d m) =
      idealTraceContribution d m f k + signedPositiveDeficitTraceContribution d m f k := by
  rw [evaluate_trace_overlap_expansion f k hk]
  unfold traceOverlapSum idealTraceContribution signedPositiveDeficitTraceContribution
  simp_rw [sum_overlapWeight_eq_ideal_add_positiveDeficit, mul_add]
  rw [Finset.sum_add_distrib]

theorem gaussianPolynomialExpectation_trace_eq_ideal_add_positiveDeficit {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (k : ℕ) (hk : 0 < k) :
    gaussianPolynomialExpectation d m (traceMomentPolynomial d m f k) =
      idealTraceContribution d m f k + signedPositiveDeficitTraceContribution d m f k := by
  rw [← integral_evaluate_trace_pow]
  exact evaluate_trace_eq_ideal_add_positiveDeficit f k hk

theorem idealOverlap_isEmpty_of_odd {k d : ℕ} (ts : Fin k → DerivationTree)
    (hk : Odd k) : IsEmpty (IdealOverlap ts d) := by
  refine ⟨fun p => ?_⟩
  exact (Nat.not_even_iff_odd.mpr hk)
    (traceLength_even_of_deficit_zero ts d p.val p.property.1 p.property.2)

/-- Odd scalar moments have no ideal part at all. -/
theorem idealTraceContribution_odd_eq_zero {d m k : ℕ}
    (f : DerivationTree →₀ ℝ) (hk : Odd k) : idealTraceContribution d m f k = 0 := by
  classical
  unfold idealTraceContribution
  apply Finset.sum_eq_zero
  intro ts _
  let : IsEmpty (IdealOverlap (fun i => (ts i).val) d) := idealOverlap_isEmpty_of_odd _ hk
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
