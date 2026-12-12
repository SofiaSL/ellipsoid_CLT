import proof.polynomial.vertical.diagonal_response
import proof.polynomial.seed
import proof.polynomial.vertical
import graph.polynomial.random_collision_mean
import graph.polynomial.spectral_escape
import proof.endpoint
import graph.polynomial.terminal_chain
import graph.polynomial.horizontal.unpaired
import graph.polynomial.horizontal.profile_asymptotics

/-!
# Horizontal profiles

This module collects the following parts, each in its own section:

- `threshold`: Reduction of polynomial threshold slack to witness-specific graph estimates
- `horizontal_profiles`: Polynomial threshold from the remaining vertical comparison
-/

/-! ## `threshold` -/

section

/-! # Reduction of polynomial threshold slack to witness-specific graph estimates

The primal conclusion uses the horizontal and vertical comparison estimates at
the lower calibrated sample. The dual conclusion uses their counterparts at
the upper sample. The signed dual objective follows from the empirical energies. The terminal-chain
second moment and the deterministic recurrence give the retained spectral edge
from the horizontal comparison.
-/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace EllipsoidFitting.Quantitative
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion
  EllipsoidFitting.Graph.OriginalEstimatesProof EllipsoidFitting.Graph.RemainingScaffold

namespace polynomialWitness
open EllipsoidFitting.Graph.HorizontalJoin

local notation "K" => polynomialDegree
local notation "δ" => inverseDegreeCube polynomialDegree
local notation "τ" => inverseDegreeEighth polynomialDegree

/-- The graph estimates used by the construction at one calibrated sample.
The horizontal field is proved in `proof.polynomial_horizontal_profiles`. -/
structure GraphComparison (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) where
  verticalRadius : ℕ → ℝ
  vertical_small : verticalRadius =o[atTop] δ
  collisions : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (polynomialEscapeLength K d),
    polynomialCollisionRadius K d / 2 < ‖randomCollisionPart
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) s v‖})
    atTop (𝓝 0)
  vertical : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
    (verticalTraceFreeRemainder v (aspect d (m d)) (horizontalSource c d)) (verticalRadius d)})
    atTop (𝓝 0)

private theorem raw_collisions {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hcoll : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (polynomialEscapeLength K d),
      polynomialCollisionRadius K d / 2 < ‖randomCollisionPart
        (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) s v‖}) atTop (𝓝 0))
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, let f := retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)
      1 - 1/(d:ℝ) ≤ leadingVariance (aspect d (m d)) f ∧ leadingVariance (aspect d (m d)) f ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (polynomialEscapeLength K d),
      polynomialCollisionRadius K d < ‖semicircleCollision
        (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) s v‖}) atTop (𝓝 0) := by
  let f := fun d => retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)
  have hm : ∀ᶠ d in atTop, d ≤ m d := by
    filter_upwards [ha.aspect_range, eventually_ge_atTop (8:ℕ)] with d hg hd
    have hd8 : (8:ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0:ℝ) < d := by linarith
    have h := (le_div_iff₀ (sq_pos_of_pos hd0)).mp hg.1
    exact_mod_cast (show (d:ℝ) ≤ m d by nlinarith only [h, mul_le_mul_of_nonneg_right hd8 hd0.le])
  have hnorm := backtrack_correction_failure m c hm hc hv
  apply failure_tendsto_zero_of_le_add hcoll hnorm
  apply Eventually.of_forall
  intro d
  apply (measure_mono ?_).trans (measure_union_le _ _)
  rintro v ⟨s, hs, hbad⟩
  by_cases hr : polynomialCollisionRadius K d/2 < ‖randomCollisionPart (f d) s v‖
  · exact Or.inl ⟨s, hs, hr⟩
  · apply Or.inr
    refine ⟨s, hs, ?_⟩
    have he := semicircleCollision_eq_three_sectors (f d) (Finset.mem_Ico.mp hs).1 v
    change semicircleCollision (f d) s v = randomCollisionPart (f d) s v + backtrackNormCorrection (f d) s v at he
    rw [he] at hbad
    change polynomialCollisionRadius K d / 4 < ‖backtrackNormCorrection (f d) s v‖
    have hr0 : 0 ≤ polynomialCollisionRadius K d := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hquarter : polynomialCollisionRadius K d/4 ≤ polynomialCollisionRadius K d/2 := by linarith only [hr0]
    by_contra! hsmall
    exact hbad.not_ge ((norm_add_le _ _).trans ((add_le_add (le_of_not_gt hr)
      (hsmall.trans hquarter)).trans_eq (by ring)))

/-- The spectral and horizon estimates of the retained witness use only horizontal collisions. -/
theorem retained_spectral_and_horizon {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hcoll : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (polynomialEscapeLength K d),
      polynomialCollisionRadius K d / 2 < ‖randomCollisionPart
        (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) s v‖}) atTop (𝓝 0))
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, 1 - 1/(d:ℝ) ≤ leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ∧ leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1)
    : let f := fun d => retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)
      Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (evaluate v (f d)) (2+polynomialEdgeMargin d)}) atTop (𝓝 0) ∧
      Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
        (horizonErr (activationCoefficients (K d) 0) (positiveLocalizedActivation (K d))
          (evaluate v (f d)) (evaluateFramed v (horizontalSource c d))) (polynomialHorizonRadius K d)}) atTop (𝓝 0) := by
  dsimp only
  have hedge : ∀ᶠ d in atTop, 0 ≤ polynomialEdgeMargin d ∧ polynomialEdgeMargin d ≤ 1 ∧
      ((12*K d+2 : ℕ) : ℝ)^2 * polynomialEdgeMargin d ≤ 1 := by
    apply Eventually.of_forall
    intro d
    have hx : 2 ≤ 12*(K d : ℝ)+2 := by linarith only [Nat.cast_nonneg (α := ℝ) (K d)]
    unfold polynomialEdgeMargin
    push_cast
    refine ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (12*(K d:ℝ))]), ?_⟩
    rw [mul_one_div, div_le_one (by positivity)]
    nlinarith [sq_nonneg (12*(K d:ℝ)+2)]
  let f := fun d => retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)
  let J := polynomialEscapeLength K
  have hraw := raw_collisions hcoll ha hc hv
  have hshort : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (12*K d+2),
      polynomialCollisionRadius K d < ‖semicircleCollision (f d) s v‖}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hraw (.of_forall fun _ => zero_le)
    exact .of_forall fun d => measure_mono fun v ⟨s, hs, h⟩ =>
      ⟨s, Finset.Ico_subset_Ico_right (polynomialEscapeLength_ge K d) hs, h⟩
  have hterminal : Tendsto (fun d => gaussianSample d (m d) {v |
      (d:ℝ) < ‖horizontalRecurrenceLevel (f d) (J d) v‖}) atTop (𝓝 0) := by
    have ht : Tendsto (fun d : ℕ => 2/(d:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht) (.of_forall fun _ => zero_le)
    filter_upwards [eventually_gt_atTop (0:ℕ), ha.aspect_range, hc, hv] with d hd hg h₁ hvar
    have hj : 2 ≤ J d := le_trans (by omega : 2 ≤ 12*K d+2) (polynomialEscapeLength_ge K d)
    simp_rw [horizontalRecurrenceLevel_pos _ (by omega : 0 < J d)]
    exact TerminalChain.retained_terminal_norm_failure hd (by linarith only [hg.1])
      (by unfold aspect; apply le_of_eq; ring) _ _ _ _ h₁ hvar.2 _ hj
  have hedgeFailure := failure_tendsto_zero_of_le_add hterminal hraw (polynomial_retained_edge_failure m f)
  exact ⟨hedgeFailure,activation_horizon_failure_at_margin K m f polynomialEdgeMargin hedge hedgeFailure hshort⟩

private noncomputable def GraphComparison.construction {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (G : GraphComparison m c)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, 1 - 1/(d:ℝ) ≤ leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ∧ leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1)
    (hb : ∀ᶠ d in atTop, gaussianSample d (m d) {v | ¬QFBound
      (evaluate v (residual (c d) (K d) (12*K d+2) (polynomialWitness.size d)))
      (τ d)} ≤ ENNReal.ofReal (1/(d : ℝ))) :
    ConstructionControl 0 m K polynomialWitness.size (fun d => aspect d (m d)) c δ polynomialEdgeMargin := by
  apply Classical.choice
  obtain ⟨C, hC, hseed⟩ := polynomial_seed_error ha
  have hsmall : (fun d : ℕ => C * (d : ℝ)^(-1/60 : ℝ)) =o[atTop] δ := by
    simpa only [show (-1/60 : ℝ) = -(1/60 : ℝ) by norm_num, pow_zero,
      Real.rpow_neg (Nat.cast_nonneg _), one_div] using
      (polynomialDegree.pow_div_dimension 0 (t := 1/60) (by norm_num)).const_mul_left C
  have hzero : Tendsto smallFailure atTop (𝓝 0) := by
    change Tendsto (fun d : ℕ => ENNReal.ofReal ((d : ℝ)^(-2 : ℝ))) atTop (𝓝 0)
    have ht : Tendsto (fun d : ℕ => (d : ℝ)^(-2 : ℝ)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [smallFailure, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  have h8 : Tendsto (fun d => (8 : ENNReal)*smallFailure d) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (8 : ENNReal)) hzero (by simp)
  have hcap := vertical_cap_probability m c
    (ha.aspect_range.mono fun _ h => ⟨by linarith only [h.1], h.2⟩) hc (hv.mono fun _ h => h.2)
  have hvertical := raw_vertical_of_traceFree_remainder c ha hc (hv.mono fun _ h => h.2) G.verticalRadius G.vertical
  let r := fun d => G.verticalRadius d + verticalRemainderRadius d
  obtain ⟨hedgeFailure,hhorizon⟩ := retained_spectral_and_horizon G.collisions ha hc hv
  refine ⟨{
    horizonRadius := polynomialHorizonRadius K
    seedRadius := fun d => C * (d : ℝ)^(-1/60 : ℝ)
    verticalRadius := fun d => τ d + r d
    boundaryRadius := τ
    horizon_small := polynomialHorizonRadius_isLittleO polynomialDegree.tendsto_degree
    seed_small := hsmall
    vertical_small := (quadraticDegree.neg_power polynomialDegree.tendsto_degree (by norm_num : (3:ℝ)<8)).add (G.vertical_small.add verticalRemainderRadius_small)
    boundary_small := quadraticDegree.neg_power polynomialDegree.tendsto_degree (by norm_num)
    spectral := hedgeFailure
    horizon := hhorizon
    seed := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h8
      (.of_forall fun _ => zero_le) hseed
    vertical := ?_
    boundary := tendsto_zero_of_inverse_dimension hb }⟩
  apply failure_tendsto_zero_of_le_add hzero hvertical
  filter_upwards [hcap] with d h
  let R := fun v : Fin (m d) → Fin d → ℝ => rawVerticalError v (aspect d (m d)) (horizontalSource c d)
  let V := fun v : Fin (m d) → Fin d → ℝ => verticalError v (aspect d (m d)) (K d) (horizontalSource c d)
  have hsub : {v | ¬QFBound (V v) (τ d + r d)} ⊆
      {v | ¬QFBound (V v - R v) (τ d)} ∪ {v | ¬QFBound (R v) (r d)} := by
    intro v hv
    by_cases hd : QFBound (V v - R v) (τ d)
    · exact Or.inr (fun hr => hv (by simpa only [sub_add_cancel] using hd.add hr))
    · exact Or.inl hd
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
  simpa only [smallFailure, Real.rpow_neg (Nat.cast_nonneg d), Real.rpow_two, inv_pow] using h

private theorem additive_window {C : ℝ} (hC : activationWindowConstant / 1024^3 ≤ C) :
    ∀ᶠ d : ℕ in atTop,
    polynomialWitness.width * δ d * (d : ℝ)^2 / 4 ≤
      C * (d : ℝ) ^ (2 - polynomialWindowExponent) := by
  filter_upwards [polynomialDegree.window_bound, eventually_gt_atTop (0 : ℕ)] with d hw hd
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  rw [polynomialWitness_width, Real.rpow_sub hdp, Real.rpow_two]
  rw [Real.rpow_neg hdp.le] at hw
  have hA : 0 ≤ activationWindowConstant := by norm_num [activationWindowConstant]
  have hdk : 0 ≤ ((d : ℝ)^polynomialWindowExponent)⁻¹ := by positivity
  calc
    _ ≤ 4 * activationWindowConstant * ((1024^3 : ℝ)⁻¹ * ((d : ℝ)^polynomialWindowExponent)⁻¹) *
        (d : ℝ)^2 / 4 := by
      gcongr
    _ = activationWindowConstant / 1024^3 * ((d : ℝ)^polynomialWindowExponent)⁻¹ * (d : ℝ)^2 := by
      ring
    _ ≤ C * ((d : ℝ)^polynomialWindowExponent)⁻¹ * (d : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hdk) (sq_nonneg _)
    _ = _ := by ring

private theorem positive_at_coefficient {C : ℝ} (hC : activationWindowConstant / 1024^3 ≤ C)
    (Gminus : GraphComparison polynomialWitness.sampleMinus polynomialWitness.primalCoefficients)
    (m : ℕ → ℕ)
    (hm : ∀ᶠ d : ℕ in atTop, m d ≤ d ^ 2 / 4 -
      C * d ^ (2 - polynomialWindowExponent)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  let CP := Gminus.construction polynomialWitness.endpointPrimalAdmissible
    (polynomialWitness.eventually_primal_coefficients.mono fun _ h => h.1)
    (retained_variance.mono fun _ h => h.1) boundary_probability.1
  apply calibrated_primal_threshold polynomialWitness CP m
  filter_upwards [hm, additive_window hC] with d h hw
  linarith only [h, hw]

private theorem negative_at_coefficient {C : ℝ} (hC : activationWindowConstant / 1024^3 ≤ C)
    (Gplus : GraphComparison polynomialWitness.samplePlus polynomialWitness.dualCoefficients)
    (m : ℕ → ℕ)
    (hm : ∀ᶠ d : ℕ in atTop, d ^ 2 / 4 +
      C * d ^ (2 - polynomialWindowExponent) ≤ m d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  let CD := Gplus.construction polynomialWitness.endpointDualAdmissible
    (polynomialWitness.eventually_dual_coefficients.mono fun _ h => h.1)
    (retained_variance.mono fun _ h => h.2) boundary_probability.2
  have hraw := raw_collisions Gplus.collisions polynomialWitness.endpointDualAdmissible
    (polynomialWitness.eventually_dual_coefficients.mono fun _ h => h.1)
    (retained_variance.mono fun _ h => h.2)
  have hbase := refutation_of_horizontal_energies CD hraw
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase (.of_forall fun _ => zero_le)
  filter_upwards [hm, additive_window hC, polynomialWitness.parameters] with d h hw hp
  apply fitProb_antitone
  apply (Nat.cast_le (α:=ℝ)).mp
  have hcal := hp.2.2.2.2.1
  change (polynomialWitness.samplePlus d : ℝ) ≤ (1+polynomialWitness.width*δ d)*(d:ℝ)^2/4 at hcal
  linarith only [h,hw,hcal]

/-- The lower sample-size bound requires the two graph estimates at the primal witness. -/
theorem positive_of_graph_estimates
    (Gminus : GraphComparison polynomialWitness.sampleMinus polynomialWitness.primalCoefficients)
    (m : ℕ → ℕ)
    (hm : ∀ᶠ d : ℕ in atTop, m d ≤ d ^ 2 / 4 -
      polynomialWindowConstant * d ^ (2 - polynomialWindowExponent)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) :=
  positive_at_coefficient activationWindowConstant_le Gminus m hm

/-- The upper sample-size bound uses the two graph estimates at the dual witness. -/
theorem negative_of_graph_estimates
    (Gplus : GraphComparison polynomialWitness.samplePlus polynomialWitness.dualCoefficients)
    (m : ℕ → ℕ)
    (hm : ∀ᶠ d : ℕ in atTop, d ^ 2 / 4 +
      polynomialWindowConstant * d ^ (2 - polynomialWindowExponent) ≤ m d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) :=
  negative_at_coefficient activationWindowConstant_le Gplus m hm

end polynomialWitness
end EllipsoidFitting.Quantitative

end

/-! ## `horizontal_profiles` -/

section

/-! # Polynomial threshold from the remaining vertical comparison

The native horizontal fourth-moment estimate applies at both calibrated sample
sizes. The two threshold corollaries expose just the vertical estimate needed
at the corresponding sample. -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion
  EllipsoidFitting.Graph.OriginalEstimatesProof EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
  EllipsoidFitting.Graph.RemainingScaffold EllipsoidFitting.Graph.HorizontalJoin

local notation "K" => polynomialDegree
local notation "J" => polynomialEscapeLength polynomialDegree
local notation "N" => horizontalProfileVolume

/-- The simultaneous random horizontal collision estimate tested by the
polynomial spectral detector. -/
def HorizontalCollisionEstimate (m : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ) : Prop :=
  Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
    polynomialCollisionRadius K d/2 < ‖randomCollisionPart (f d) s v‖}) atTop (𝓝 0)

private theorem calibrated_collision (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (hm : ∀ᶠ d : ℕ in atTop, d^2 ≤ 8*m d ∧ m d ≤ d^2 ∧ 2*N d ≤ m d)
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    HorizontalCollisionEstimate m
      (fun d => retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) := by
  apply horizontal_collision_of_native_profiles
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [horizontalProfile_sample_dimensions,horizontalProfileVolume_bound,
      hlarge.eventually_ge_atTop ((2:ℝ)^440),hm,hc,hv] with d hd hvol hbig hm hc hv
  intro n hn
  let f := retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)
  have hcal : (m d:ℝ)/(d:ℝ)^2=aspect d (m d)/2 := by unfold aspect; ring
  have hmass : VerticalTailVariance.orderedMass (aspect d (m d)) f ≤ 1 := by
    rwa [retained_leadingVariance_eq _ _ _ _ hc] at hv
  have hlen : 2*((n+1)*polynomialWitness.size d)+1 ≤ N d := by
    have hJ := (Finset.mem_Ico.mp hn).2
    unfold horizontalProfileVolume
    rw [Nat.mul_comm (n+1) (polynomialWitness.size d),←Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  exact HorizontalPins.native_fourth_bound hd.1 hd.2.1 hm.1 hm.2.1 hm.2.2 hd.2.2.1
    hvol hbig (by unfold aspect; positivity) hcal.le f (retained_support_proper _ _ _ _ hc)
    (retained_support_cost _ _ _ _) hmass hlen

/-- Both calibrated polynomial witnesses satisfy the horizontal field
unconditionally. -/
theorem collision_at_calibrated_samples :
    HorizontalCollisionEstimate polynomialWitness.sampleMinus polynomialWitness.primalExpansion ∧
    HorizontalCollisionEstimate polynomialWitness.samplePlus polynomialWitness.dualExpansion :=
  ⟨calibrated_collision _ _ (horizontalProfile_sample_dimensions.mono (fun _ h => h.2.2.2.1))
    (polynomialWitness.eventually_primal_coefficients.mono (fun _ h => h.1))
    (polynomialWitness.eventually_primal_variance.mono (fun _ h => h.2)),
   calibrated_collision _ _ (horizontalProfile_sample_dimensions.mono (fun _ h => h.2.2.2.2))
    (polynomialWitness.eventually_dual_coefficients.mono (fun _ h => h.1))
    (polynomialWitness.eventually_dual_variance.mono (fun _ h => h.2))⟩

/-- The vertical trace-free error bound at one calibrated sample. -/
structure VerticalComparison (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) where
  verticalRadius : ℕ → ℝ
  vertical_small : verticalRadius =o[atTop] inverseDegreeCube K
  vertical : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
    (verticalTraceFreeRemainder v (aspect d (m d)) (horizontalSource c d)) (verticalRadius d)}) atTop (𝓝 0)

private def VerticalComparison.graph {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (V : VerticalComparison m c)
    (h : HorizontalCollisionEstimate m
      (fun d => retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))) : GraphComparison m c :=
  ⟨V.verticalRadius,V.vertical_small,h,V.vertical⟩

/-- Both thresholds at the coefficient given by the activation and degree scale. -/
theorem threshold_at_calibrated_coefficient
    (Vminus : VerticalComparison polynomialWitness.sampleMinus polynomialWitness.primalCoefficients)
    (Vplus : VerticalComparison polynomialWitness.samplePlus polynomialWitness.dualCoefficients)
    (m : ℕ → ℕ) :
    let w (d : ℕ) := (activationWindowConstant / 1024^3) * (d : ℝ) ^ (2 - polynomialWindowExponent)
    ((∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ)^2 / 4 - w d) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1)) ∧
    ((∀ᶠ d : ℕ in atTop, (d : ℝ)^2 / 4 + w d ≤ (m d : ℝ)) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0)) := by
  exact ⟨positive_at_coefficient le_rfl (Vminus.graph collision_at_calibrated_samples.1) m,
    negative_at_coefficient le_rfl (Vplus.graph collision_at_calibrated_samples.2) m⟩

/-- Below the polynomial window, the primal vertical estimate suffices to
prove that the fitting probability tends to one. -/
theorem positive_of_vertical_estimate
    (V : VerticalComparison polynomialWitness.sampleMinus polynomialWitness.primalCoefficients)
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, m d ≤ d^2/4 -
      polynomialWindowConstant * d ^ (2 - polynomialWindowExponent)) : Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) :=
  positive_of_graph_estimates (V.graph collision_at_calibrated_samples.1) m hm

/-- Above the polynomial window, the dual vertical estimate suffices to
prove that the fitting probability tends to zero. -/
theorem negative_of_vertical_estimate
    (V : VerticalComparison polynomialWitness.samplePlus polynomialWitness.dualCoefficients)
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, d^2/4 +
      polynomialWindowConstant * d ^ (2 - polynomialWindowExponent) ≤ m d) : Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) :=
  negative_of_graph_estimates (V.graph collision_at_calibrated_samples.2) m hm

end EllipsoidFitting.Quantitative.polynomialWitness

end
