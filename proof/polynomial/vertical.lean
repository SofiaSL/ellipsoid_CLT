import quantitative.polynomial
import graph.polynomial.random_collision_mean
import proof.endpoint
import proof.dual
import proof.seed.trace_bound
import proof.seed.middle
import graph.polynomial.horizontal.envelope
import graph.polynomial.spectral_escape
import model.invariance
import proof.polynomial.dual.objective

/-!
# Vertical

This module collects the following parts, each in its own section:

- `witness_bounds`: Gaussian estimates for the two polynomial-degree witnesses
- `empirical_energy`: The three empirical horizontal pairings at the refutation sample
- `energy_refutation`: Refutation at the upper polynomial sample from the horizontal energies
- `vertical`: Reduction of the vertical correction to logarithmic path length
-/

/-! ## `witness_bounds` -/

section

/-! # Gaussian estimates for the two polynomial-degree witnesses -/

open Filter Topology Asymptotics MeasureTheory
namespace EllipsoidFitting.Quantitative
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion
  EllipsoidFitting.Graph.OriginalEstimatesProof EllipsoidFitting.Graph.RemainingScaffold

namespace polynomialWitness

local notation "K" => polynomialDegree
local notation "δ" => inverseDegreeCube polynomialDegree
local notation "τ" => inverseDegreeEighth polynomialDegree

/-- At both calibrated samples the retained variance loses at most an inverse
dimension. The primal estimate includes the error from rounding the sample size. -/
theorem retained_variance : ∀ᶠ d : ℕ in atTop,
    (1 - 1/(d:ℝ) ≤ leadingVariance (polynomialWitness.aspectMinus d) (polynomialWitness.primalExpansion d) ∧
      leadingVariance (polynomialWitness.aspectMinus d) (polynomialWitness.primalExpansion d) ≤ 1) ∧
    (1 - 1/(d:ℝ) ≤ leadingVariance (polynomialWitness.aspectPlus d) (polynomialWitness.dualExpansion d) ∧
      leadingVariance (polynomialWitness.aspectPlus d) (polynomialWitness.dualExpansion d) ≤ 1) := by
  let C := polynomialSizeCutoff
  have hC : 0 < C+1 := by norm_num [C, polynomialSizeCutoff]
  have hlim := (polynomialDegree.pow_div_dimension 1 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  filter_upwards [polynomial_truncation, polynomialWitness.parameters, polynomialWitness.eventually_scalar_parameters,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1, eventually_ge_atTop (6:ℕ),
    (positiveLocalizedActivation_mass_tendsto.comp polynomialDegree.tendsto_degree).eventually_le_const
      (by norm_num : (1:ℝ)<2), hlim.eventually_le_const (by positivity : 0 < 1/(12*(C+1)))]
    with d htr hp hs hk hd hm hsmall
  have hk1 : (1:ℝ) ≤ K d := by exact_mod_cast hk
  have hd6 : (6:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hdim := polynomialDegree.dimension_le_three_hundred d
  have hpow : (d:ℝ)^2 ≤ (K d:ℝ)^616 := calc
    _ ≤ ((K d:ℝ)^300)^2 := pow_le_pow_left₀ hd0.le hdim _
    _ = (K d:ℝ)^600 := by rw [←pow_mul]
    _ ≤ _ := pow_le_pow_right₀ hk1 (by decide)
  have htail : 3*(K d:ℝ)^(-(616:ℝ)) ≤ 1/(2*(d:ℝ)) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat, ←div_eq_mul_inv]
    have h6d : 6*(d:ℝ) ≤ (d:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right hd6 hd0.le]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h6d, hpow]
  have hround : witnessRoundingLoss C (K d) d ≤ 1/(2*(d:ℝ)) := by
    change activationMass (fun x => (positiveLocalizedActivation (K d)).eval x) ≤ 2 at hm
    have hsz := (localizedSizeCutoff_bounds (by norm_num [C, polynomialSizeCutoff] : 0 ≤ C) (K d)).2
    have hmass : 0 ≤ activationMass (fun x => (positiveLocalizedActivation (K d)).eval x) := by
      linarith only [positiveLocalizedActivation_gap_nonneg (K d)]
    simp only [pow_one, Real.rpow_one] at hsmall
    have hscale := (div_le_div_iff₀ hd0 (by positivity)).mp hsmall
    calc
      _ ≤ ((C+1)*(K d:ℝ)) * (6/(d:ℝ)^2) := by
        unfold witnessRoundingLoss
        apply mul_le_mul (by linarith only [hsz,hk1])
          (div_le_div_of_nonneg_right (by linarith only [hm]) (sq_nonneg _)) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_right hscale hd0.le]
  have hminus := htr.primalMass d (by omega) hp.2.1
  have hplus := htr.dualMass (polynomialWitness.aspectPlus d) (by linarith only [hs.2.2.1.1])
    hs.2.2.1.2 hs.2.2.2.2.2.1
  change 1-3*(K d:ℝ)^(-(616:ℝ))-witnessRoundingLoss C (K d) d ≤ _ ∧ _ at hminus
  have hsplit : 1/(2*(d:ℝ)) + 1/(2*(d:ℝ)) = 1/(d:ℝ) := by ring
  exact ⟨⟨le_trans (by linarith only [htail,hround,hsplit]) hminus.1, hminus.2⟩,
    ⟨le_trans (by linarith only [htail,hsplit,show 0 ≤ 1/(2*(d:ℝ)) by positivity]) hplus.1, hplus.2⟩⟩

private theorem residual_failure {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (hvar : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (residual (c d) (K d) (polynomialWitness.arity d) (polynomialWitness.size d)) ≤ (K d : ℝ)^(-(616 : ℝ))) :
    ∀ᶠ d in atTop, gaussianSample d (m d)
      {v | ¬QFBound (evaluate v (residual (c d) (K d) (polynomialWitness.arity d) (polynomialWitness.size d))) (τ d)} ≤
        ENNReal.ofReal (1/(d : ℝ)) := by
  filter_upwards [hvar, eventually_gt_atTop (0 : ℕ),
    polynomialDegree.tendsto_degree.eventually_gt_atTop 0] with d hv hd hk
  exact evaluate_failure_le_inverse_dimension _ hd hk (polynomialDegree.dimension_le_three_hundred d)
    (by unfold aspect; linarith only [show 2 * (m d : ℝ) / (d : ℝ)^2 =
      2 * ((m d : ℝ) / (d : ℝ)^2) by ring]) hv

/-- Actual first-exit matrices at the fitting and refutation sample sizes. -/
theorem boundary_probability :
    (∀ᶠ d in atTop, gaussianSample d (polynomialWitness.sampleMinus d) {v | ¬QFBound (evaluate v
      (residual (polynomialWitness.primalCoefficients d) (K d) (polynomialWitness.arity d) (polynomialWitness.size d))) (τ d)} ≤
        ENNReal.ofReal (1/(d : ℝ))) ∧
    (∀ᶠ d in atTop, gaussianSample d (polynomialWitness.samplePlus d) {v | ¬QFBound (evaluate v
      (residual (polynomialWitness.dualCoefficients d) (K d) (polynomialWitness.arity d) (polynomialWitness.size d))) (τ d)} ≤
        ENNReal.ofReal (1/(d : ℝ))) :=
  ⟨residual_failure _ (polynomialWitness.primal_certificate_of_truncation polynomial_truncation),
   residual_failure _ (polynomialWitness.dual_certificate_of_truncation polynomial_truncation)⟩

theorem tendsto_zero_of_inverse_dimension {f : ℕ → ENNReal}
    (h : ∀ᶠ d in atTop, f d ≤ ENNReal.ofReal (1/(d : ℝ))) : Tendsto f atTop (𝓝 0) := by
  have hlim : Tendsto (fun d : ℕ => 1/(d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ENNReal.tendsto_ofReal hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ht) (.of_forall fun _ => zero_le) h

/-- The full projected identity has a high-probability operator radius negligible
relative to the inverse-cubic activation slack at polynomial degree. -/
theorem projection_gap :
    ∃ R : ℕ → ℝ, R =o[atTop] δ ∧ Tendsto (fun d => gaussianSample d (polynomialWitness.samplePlus d)
        {v | ¬QFBound (projPerp v 1) (R d)}) atTop (𝓝 0) := by
  have hpow {t : ℝ} (ht : polynomialWindowExponent < t) : (fun d : ℕ => (d : ℝ)^(-t)) =o[atTop] δ := by
    simpa only [pow_zero, one_div, Real.rpow_neg (Nat.cast_nonneg _)] using
      polynomialDegree.pow_div_dimension 0 (t := t) (by norm_num at ht ⊢; linarith)
  exact calibrated_projection_gap_of_ridge polynomialWitness
    (by simpa only [pow_zero, Real.rpow_one] using
      polynomialDegree.pow_div_dimension 0 (t := 1) (by norm_num))
    (ridgeGapRadius_isLittleO_of_powers (hpow (by norm_num)) (hpow (by norm_num)))

/-- The scalar trace of the affine seed at the dual sample requires only the
Gram and row-norm estimates. Its concentration holds at the polynomial slack. -/
theorem calR_trace : Tendsto (fun d => gaussianSample d (polynomialWitness.samplePlus d)
    {v | ¬ |(calR v).trace| ≤ δ d / 10000 * (d : ℝ)}) atTop (𝓝 0) := by
  let m := polynomialWitness.samplePlus
  let γ := polynomialWitness.aspectPlus
  obtain ⟨C, hC, htrace⟩ := eventually_trace_calR_bound polynomialWitness.endpointDualAdmissible
  have hr := (polynomialDegree.pow_div_dimension 0 (t := 7/8) (by norm_num)).const_mul_left C
  have hsc : ∀ᶠ d : ℕ in atTop, C * (d : ℝ)^(1/8 : ℝ) ≤ δ d / 10000 * (d : ℝ) := by
    filter_upwards [hr.bound (by norm_num : (0 : ℝ) < 1/10000), polynomialWitness.slack_pos,
      eventually_gt_atTop (0 : ℕ)] with d h hδ hd
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have h' : C / (d : ℝ)^(7/8 : ℝ) ≤ δ d / 10000 := by
      simpa [Real.norm_eq_abs, abs_of_pos hC, abs_of_nonneg (Real.rpow_nonneg hdR.le _),
        abs_of_pos hδ, div_eq_mul_inv, mul_comm] using h
    apply le_trans _ (mul_le_mul_of_nonneg_right h' hdR.le)
    apply le_of_eq
    rw [div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    rw [show (1/8 : ℝ) = 1 - 7/8 by norm_num, Real.rpow_sub hdR, Real.rpow_one]
  apply tendsto_zero_of_inverse_dimension
  filter_upwards [htrace, hsc, seed_window_good_failure polynomialWitness.endpointDualAdmissible,
    eventually_offdiagWindow_failure_le polynomialWitness.endpointDualAdmissible,
    eventually_ge_atTop (1 : ℕ)] with d ht hs hseed hoff hd
  let S := {v : Fin (m d) → Fin d → ℝ | ¬SeedWindowGood (γ d) v}
  let O := {v : Fin (m d) → Fin d → ℝ | ¬OffdiagWindowGood (γ d) v}
  let T := {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧
    OffdiagWindowGood (γ d) v ∧ C*(d : ℝ)^(1/8 : ℝ) < |(calR v).trace|}
  have hsub : {v : Fin (m d) → Fin d → ℝ | ¬ |(calR v).trace| ≤ δ d / 10000 * (d : ℝ)}
      ⊆ S ∪ (O ∪ T) := by
    intro v hv
    by_cases h₁ : SeedWindowGood (γ d) v
    · by_cases h₂ : OffdiagWindowGood (γ d) v
      · exact Or.inr (Or.inr ⟨h₁, h₂, lt_of_le_of_lt hs (lt_of_not_ge hv)⟩)
      · exact Or.inr (Or.inl h₂)
    · exact Or.inl h₁
  calc
    _ ≤ gaussianSample d (m d) S + (gaussianSample d (m d) O + gaussianSample d (m d) T) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add (le_refl _) (measure_union_le _ _)))
    _ ≤ (1/4 : ENNReal)*smallFailure d + ((1/32 : ENNReal)*smallFailure d +
          (1/32 : ENNReal)*smallFailure d) := add_le_add hseed (add_le_add hoff ht)
    _ ≤ smallFailure d := by
      rw [← add_mul, ← add_mul]
      have hh : (1/4 : ENNReal)+(1/32+1/32) ≤ 1 := by
        have h₄ : ENNReal.ofReal (1/4 : ℝ) = 1/4 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        have h₃₂ : ENNReal.ofReal (1/32 : ℝ) = 1/32 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        rw [← h₄, ← h₃₂, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      exact (mul_le_mul_of_nonneg_right hh zero_le).trans_eq (one_mul _)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      change (d : ℝ)^(-(2 : ℝ)) ≤ 1 / (d : ℝ)
      simpa only [Real.rpow_neg (Nat.cast_nonneg d), Real.rpow_one, one_div] using
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1 : ℝ) ≤ d)
          (by norm_num : -(2 : ℝ) ≤ -1))

end polynomialWitness
end EllipsoidFitting.Quantitative

end

/-! ## `empirical_energy` -/

section

/-! # The three empirical horizontal pairings at the refutation sample -/

open Filter Topology MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion EllipsoidFitting.Graph.OriginalEstimatesProof EllipsoidFitting.Graph.RemainingScaffold
local notation "K" => polynomialDegree

private theorem escape_covers_double : ∀ᶠ d in atTop,
    2*(12*K d+2) ≤ polynomialEscapeLength K d := by
  filter_upwards [tendsto_log_dimension.eventually_ge_atTop 1, eventually_gt_atTop (0:ℕ)] with d hl hd
  have hlog : 1 ≤ Real.log ((d:ℝ)+1) := hl.trans
    (Real.log_le_log (by exact_mod_cast hd) (by linarith))
  let D := 12*K d+2
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have he : D ≤ ⌈8*(12*(K d:ℝ)+2)*Real.log ((d:ℝ)+1)⌉₊ := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ (Nat.le_ceil _)
    change ((12*K d+2:ℕ):ℝ) ≤ _
    push_cast at *
    nlinarith only [mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ) ≤ 8*(12*(K d:ℝ)+2)), Nat.cast_nonneg (α:=ℝ) (K d)]
  change 2*D ≤ D+_
  omega

/-- The energy of the retained matrix, the energy of its nonlinear horizontal
source and their pairing are all controlled by the original collision event. -/
theorem dual_empirical_energies
    (hraw : Tendsto (fun d => gaussianSample d (polynomialWitness.samplePlus d) {v | ∃ s ∈ Finset.Ico 1 (polynomialEscapeLength K d),
      polynomialCollisionRadius K d < ‖semicircleCollision (polynomialWitness.dualExpansion d) s v‖}) atTop (𝓝 0)) :
    GaussianSampleGood (fun d (v : Fin (polynomialWitness.samplePlus d) → Fin d → ℝ) =>
      let W := evaluate v (polynomialWitness.dualExpansion d)
      let H := calibratedDualHorizontal polynomialWitness d v
      (1-horizontalGramRadius d)*d ≤ frobInner W W ∧
      frobInner H H ≤ (polynomialWitness.mass d - polynomialWitness.constant d^2 + horizontalGramRadius d)*d ∧
      |frobInner W H| ≤ horizontalGramRadius d*d) := by
  let f := polynomialWitness.dualExpansion
  have henv := horizontal_energy_probability polynomialWitness.samplePlus polynomialWitness.dualCoefficients
    (polynomialWitness.eventually_dual_coefficients.mono fun _ h => h.1) (polynomialWitness.eventually_dual_variance.mono fun _ h => h.2)
  have hgood : GaussianSampleGood (fun d (v : Fin (polynomialWitness.samplePlus d) → Fin d → ℝ) =>
      ∀ j ∈ Finset.range (2*(12*K d+2)+1),
        frobInner (horizontalRecurrenceLevel (f d) j v) (horizontalRecurrenceLevel (f d) j v) ≤
          (d:ℝ)*horizontalEnergyEnvelope d^2) := by
    simpa only [GaussianSampleGood, not_forall, not_le, exists_prop, f, WitnessGeometry.dualExpansion, WitnessGeometry.arity, polynomialWitness_degree] using henv
  have hcollision : GaussianSampleGood (fun d (v : Fin (polynomialWitness.samplePlus d) → Fin d → ℝ) =>
      ∀ j ∈ Finset.Ico 1 (polynomialEscapeLength K d),
        ‖semicircleCollision (f d) j v‖ ≤ polynomialCollisionRadius K d) := by
    simpa only [GaussianSampleGood, not_forall, not_le, exists_prop] using hraw
  apply (hgood.and hcollision).mono
  filter_upwards [escape_covers_double] with d hJ v h
  let D := 12*K d+2
  let r := polynomialCollisionRadius K d
  let M := horizontalEnergyEnvelope d
  have hr : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hM : 0 ≤ M := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hH (j : ℕ) (hj : j ≤ 2*D) := h.1 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hc (s : ℕ) (hs : s ∈ Finset.Ico 1 (2*D)) := h.2 s (Finset.Ico_subset_Ico_right hJ hs)
  have hw := horizontal_gram_close (f d) v hM hr hH hc 1 1 (by dsimp [D]; omega)
  simp only [horizontalRecurrenceLevel_one, ite_true, Nat.cast_one, mul_one] at hw
  have hww := (abs_le.mp hw).1
  have hh := @activation_empirical_energy d _ (K d) (f d) v M r hM hr hH hc
  have hm := @activation_empirical_mixed d _ (K d) (f d) v M r hM hr hH hc
  have hs := mul_le_mul_of_nonneg_left (nonlinear_activation_mass_le (K d)) (Nat.cast_nonneg (α:=ℝ) d)
  have he := mul_le_mul_of_nonneg_left (horizontalGramRadius_ge d) (Nat.cast_nonneg (α:=ℝ) d)
  let W := evaluate v (f d)
  let H := calibratedDualHorizontal polynomialWitness d v
  let b := activationCoefficients (K d)
  let B := ∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val), (b j.val)^2
  change -(2*((d:ℝ)*M*r)) ≤ frobInner W W - (d:ℝ) at hww
  change |frobInner H H - (d:ℝ)*B| ≤ (d:ℝ)*horizontalGramRadius d at hh
  change |frobInner W H| ≤ (d:ℝ)*horizontalGramRadius d at hm
  change (d:ℝ)*B ≤ (d:ℝ)*(polynomialWitness.mass d-polynomialWitness.constant d^2) at hs
  change (d:ℝ)*(2*M*r) ≤ (d:ℝ)*horizontalGramRadius d at he
  exact ⟨by change _ ≤ frobInner W W; linarith only [hww,he],
    by change frobInner H H ≤ _; linarith only [(abs_le.mp hh).2,hs], by simpa only [mul_comm] using hm⟩

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `energy_refutation` -/

section

/-! # Refutation at the upper polynomial sample from the horizontal energies -/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion
  EllipsoidFitting.Graph.OriginalEstimatesProof EllipsoidFitting.Graph.RemainingScaffold

private theorem eventually_radius_le {a : ℝ} (ha : 0 < a) {r : ℕ → ℝ}
    (hr : r =o[atTop] inverseDegreeCube polynomialDegree) :
    ∀ᶠ d in atTop, r d ≤ a * inverseDegreeCube polynomialDegree d := by
  filter_upwards [hr.def ha, polynomialWitness.slack_pos] with d h hd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hd.le] at h
  exact (le_abs_self _).trans h

theorem refutation_of_horizontal_energies
    (CD : ConstructionControl 0 polynomialWitness.samplePlus polynomialDegree polynomialWitness.size
      polynomialWitness.aspectPlus polynomialWitness.dualCoefficients
      (inverseDegreeCube polynomialDegree) polynomialEdgeMargin)
    (hraw : Tendsto (fun d => gaussianSample d (polynomialWitness.samplePlus d)
      {v | ∃ s ∈ Finset.Ico 1 (polynomialEscapeLength polynomialDegree d),
        polynomialCollisionRadius polynomialDegree d < ‖semicircleCollision (polynomialWitness.dualExpansion d) s v‖})
      atTop (𝓝 0)) :
    Tendsto (fun d => fitProb d (polynomialWitness.samplePlus d)) atTop (𝓝 0) := by
  let P := polynomialWitness
  let δ := inverseDegreeCube polynomialDegree
  let W := fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) => evaluate v (P.dualExpansion d)
  let H := calibratedDualHorizontal P
  let B := fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    evaluate v (residual (P.dualCoefficients d) (P.degree d) (P.arity d) (P.size d))
  let J := fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) => dualStepError v (P.aspectPlus d)
    (P.constant d) (P.dualFactor d) (H d v) (P.dualCoefficients d) (P.degree d) (P.arity d) (P.size d)
  obtain ⟨u,hu0,hus,hu⟩ := calibrated_dual_step_error_control P CD
  obtain ⟨R,hRs,hR⟩ := projection_gap
  let t := fun d => u d + |CD.boundaryRadius d|
  have hbs : (fun d => |CD.boundaryRadius d|) =o[atTop] δ := by simpa only [Real.norm_eq_abs] using CD.boundary_small.norm_left
  have hts : t =o[atTop] δ := hus.add hbs
  have hbudget := eventually_radius_le P.floor_pos (((CD.horizon_small.add hus).add CD.boundary_small).add
    (bounded_mul_isLittleO δ P.eventually_constant_abs hRs))
  have hm : ∀ᶠ d in atTop, (P.samplePlus d : ℝ) ≤ (1+P.width*δ d)*(d:ℝ)^2/4 := P.parameters.mono fun _ h => h.2.2.2.2.1
  have hw : Tendsto (fun d => P.width*δ d) atTop (𝓝 0) := by simpa only [mul_zero] using P.slack_tendsto.const_mul P.width
  have hunit : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) => IsUnit (gramMatrix v).det) :=
    tendsto_gaussianSample_gram_singular_of_le hw hm
  have hspec : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (W d v) (2+polynomialEdgeMargin d)) := CD.spectral
  have hhor : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (horizonErr (P.constant d) (P.polynomial d) (W d v) (H d v)) (CD.horizonRadius d)) := CD.horizon
  have hstep : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (J d v) (u d)) := hu
  have hres : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (B d v) (CD.boundaryRadius d)) := CD.boundary
  have hgap : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (projPerp v 1) (R d)) := hR
  have htr : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    |(calR v).trace| ≤ δ d/10000*(d:ℝ)) := calR_trace
  have htz : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    |(calibratedDualZ P d v).trace| ≤ δ d/10000*(d:ℝ)) := calibrated_Z_trace_of_control P
      (show (fun d : ℕ => (polynomialDegree d : ℝ)^2 / Real.sqrt (d : ℝ)) =o[atTop]
        inverseDegreeCube polynomialDegree from by
        simpa only [Real.sqrt_eq_rpow, one_div] using
          polynomialDegree.pow_div_dimension 2 (t := 1/2) (by norm_num)) CD
  have hgood := (hunit.and hspec).and ((hhor.and hstep).and ((hres.and hgap).and ((htr.and htz).and (dual_empirical_energies hraw))))
  have hnofit : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) => ¬ HasEllipsoidFit v) := by
    apply hgood.mono
    filter_upwards [P.parameters, P.eventually_scalar_parameters, P.slack_pos, hbudget,
      eventually_radius_le (a:=1/10^7) (by norm_num) horizontalGramRadius_small,
      eventually_radius_le (a:=1/10^7) (by norm_num) hts, dual_energy_margin,
      (positiveLocalizedActivation_mass_tendsto.comp polynomialDegree.tendsto_degree).eventually_le_const (by norm_num : (1:ℝ)<2),
      P.slack_tendsto.eventually_le_const zero_lt_one, eventually_gt_atTop (0:ℕ)] with d hp hs hδ hb he ht hmargin hmass hδ1 hd v hv
    obtain ⟨⟨hunit,hW⟩,⟨hh,hj⟩,⟨hbdy,hgap⟩,⟨htr,htz⟩,hww,hHH,hwh⟩ := hv
    let γ := P.aspectPlus d
    let C := P.constant d
    let c := P.dualFactor d
    have hγ : 1/2 ≤ γ := hs.2.2.1.1.le
    have hγ1 : γ < 1 := by change P.aspectPlus d < 1; linarith only [hs.2.2.1.2]
    have hC : 0 < C := by change 0 < P.constant d; linarith only [hs.2.2.2.2.2.2.1]
    have hρ := hs.2.2.2.1
    have hc : 0 < c := lt_of_lt_of_le (mul_pos hρ (by linarith only [hδ] : 0 < 1+δ d/400)) hs.2.2.2.2.2.2.2.2.1
    have hc1 : |c-1| ≤ 1 := abs_le.mpr ⟨by linarith only [hc], by change P.dualFactor d - 1 ≤ 1; linarith only [hs.2.2.2.2.2.2.2.2.2]⟩
    have hpsd := dualWitness_posSemidef v hC (P.polynomial d) (H d v) (P.dualCoefficients d)
      (P.degree d) (P.arity d) (P.size d) hW hp.2.2.2.2.2.2.2.2 hh hj hbdy hgap hb
    rw [dualWitness_eq_dualZ _ (by linarith only [hγ] : γ ≠ 0) hC.ne'] at hpsd
    have heq : W d v - ((C*c) • calR v + corrDual v γ (H d v)) = J d v - B d v := by
      change _ = (evaluate v (step _ _ _ _) - (C*c) • calR v - corrDual v γ (H d v)) - _
      dsimp only [W,B]
      rw [←evaluate_residual]
      change evaluate v (retained _ _ _ _) - _ = _
      abel
    have hstep' : QFBound (W d v - ((C*c) • calR v + corrDual v γ (H d v))) (t d) := by
      rw [heq]; exact hj.sub (hbdy.mono (le_abs_self _))
    have hedge : polynomialEdgeMargin d ≤ 1 := by
      unfold polynomialEdgeMargin
      apply (div_le_one (by positivity)).mpr
      nlinarith [Nat.cast_nonneg (α:=ℝ) (polynomialDegree d)]
    have herr : horizontalGramRadius d ≤ δ d/10^7 := by linarith only [he]
    have hterr : t d ≤ δ d/10^7 := by linarith only [ht]
    have herr1 : horizontalGramRadius d ≤ 1 := by
      change δ d ≤ 1 at hδ1
      linarith only [herr,hδ1]
    change P.mass d ≤ 2 at hmass
    have hH4 := hHH.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hmass,herr1,sq_nonneg C] : P.mass d-C^2+horizontalGramRadius d ≤ 4) (Nat.cast_nonneg d))
    exact dual_refutes_of_energy v hd hunit (H d v) (W d v) hγ hγ1 hC hc hc1
      (add_nonneg (hu0 _) (abs_nonneg _)) hpsd htr htz (hW.mono (by linarith only [hedge]))
      hstep' hww hHH hH4 hwh (hmargin _ _ herr hterr)
  simpa only [GaussianSampleGood, not_not, fitProb] using hnofit

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `vertical` -/

section

/-! # Reduction of the vertical correction to logarithmic path length -/

open Filter Topology Asymptotics MeasureTheory
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion
  EllipsoidFitting.Graph.VerticalRawEvaluation EllipsoidFitting.Graph.VerticalTailVariance

local notation "K" => polynomialDegree
local notation "τ" => inverseDegreeEighth polynomialDegree

/-- The full horizontal source of the actual witness. -/
noncomputable def horizontalSource (c : ℕ → ℕ → ℝ) (d : ℕ) : FramedCombination :=
  properHorizontalPolynomial (activationCoefficients (K d)) (12*K d+2)
    (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))

/-- Raw Marchenko–Pastur approximation at the logarithmic path cutoff,
including the exact projection correction. -/
noncomputable def rawVerticalError {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  rawVerticalLeading v γ ⌈1280 * Real.log (d : ℝ)⌉₊ H + corrPrimal v γ (evaluateFramed v H)

/-- For the actual retained source the long root paths are negligible on
the polynomial slack scale, uniformly in the two calibrated samples. -/
theorem vertical_cap_probability (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (hγ : ∀ᶠ d in atTop, 0 ≤ aspect d (m d) ∧ aspect d (m d) ≤ 3/4)
    (hc : ∀ᶠ d in atTop, c d 1 = 0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    ∀ᶠ d in atTop, gaussianSample d (m d) {v | ¬QFBound
      (verticalError v (aspect d (m d)) (K d) (horizontalSource c d) -
        rawVerticalError v (aspect d (m d)) (horizontalSource c d))
      (τ d)} ≤ ENNReal.ofReal ((d : ℝ)⁻¹^2) := by
  have hm := (positiveLocalizedActivation_mass_tendsto.comp polynomialDegree.tendsto_degree
    ).eventually_le_const (by norm_num : (1 : ℝ) < 4)
  filter_upwards [PolynomialPathTail.polynomial_cap_failure (κ := 1280) (A := 2)
    (by norm_num) (by norm_num), hγ, hc, hv, hm] with d hcap hg h1 hvar hmass
  let f := retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)
  let b := activationCoefficients (K d)
  have he : (m d : ℝ)/(d : ℝ)^2 ≤ aspect d (m d)/2 := by unfold aspect; apply le_of_eq; ring
  have hw : orderedMass (aspect d (m d)) f ≤ 1 := by
    rwa [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hsum : ∑ j : Fin (12*K d+2+1), nonconstantCoefficients b j.val ^ 2 ≤ (2 : ℝ)^2 := by
    apply (nonconstant_square_sum_le _ _).trans
    change ∑ j : Fin (12*K d+2+1), activationCoefficients (K d) j.val ^ 2 ≤ _
    rw [← show (∑ j : Fin (12*K d+2+1), primalActivationCoefficients (K d) j.val ^ 2) =
      (∑ j : Fin (12*K d+2+1), activationCoefficients (K d) j.val ^ 2) by
        simp only [primalActivationCoefficients, neg_sq], primalActivationCoefficients_mass]
    rw [show (2 : ℝ)^2 = 4 by norm_num]
    exact hmass
  have h := hcap he hg.1 hg.2 (nonconstantCoefficients b) (by simp [b]) f
    (retained_support_proper _ _ _ _ h1) hw hsum
  simpa only [nonconstantCoefficients_zero, zero_smul, zero_add, nonconstant_horizontal,
    horizontalSource, rawVerticalError, verticalError, add_sub_add_right_eq_sub, f, b] using h

end EllipsoidFitting.Quantitative.polynomialWitness

end
