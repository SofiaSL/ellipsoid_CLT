import graph.sharpened_truncation
import quantitative.rounding_asymptotics

/-! # Calibrated witnesses with an independently chosen activation degree

The sample gap may have a fixed positive prefactor, while every error is measured
against the original slack. This separates selection of the degree from the scalar
and probabilistic estimates for the two witnesses.
-/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Quantitative
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion

noncomputable def witnessRoundingLoss (cutoff : ℝ) (K d : ℕ) : ℝ := by
  classical
  exact (localizedSizeCutoff cutoff K : ℝ) *
    (2 * (1 + activationMass (fun x => (positiveLocalizedActivation K).eval x)) / (d : ℝ) ^ 2)

noncomputable def witnessDefect (cutoff : ℝ) (K d : ℕ) : ℝ :=
  3 * (K : ℝ) ^ (-16 : ℝ) + witnessRoundingLoss cutoff K d

/-- Finite calibration for the fitting and refutation samples at an arbitrary degree. -/
def WitnessCalibration (δ window τ floor : ℝ) (K d plus : ℕ) : Prop :=
  let p := positiveLocalizedActivation K
  let A := activationMass (fun x => p.eval x)
  let C := positiveLocalizedOffspringCoefficients K 0
  let minus := calibratedSampleSize A d
  let γ := aspect d plus
  let ρ := dualRatio γ
  2 * (1 + A) ≤ (d : ℝ) ^ 2 ∧
    (1 - window) * (d : ℝ) ^ 2 / 4 ≤ (minus : ℝ) ∧
    (minus : ℝ) ≤ (d : ℝ) ^ 2 / 4 ∧
    (plus : ℝ) ≤ (1 + window) * (d : ℝ) ^ 2 / 4 ∧
    γ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 4) ∧
    ρ * (1 + δ / 400) ≤ cR ρ C A ∧ cR ρ C A ≤ 2 ∧
    ∀ x ∈ Set.Icc (-(2 + τ)) (2 + τ), floor * δ ≤ p.eval x

/-- Deterministic data shared by both witnesses. The graph estimates are supplied
separately at the indicated degree and sample counts. -/
structure WitnessGeometry (η : ℝ) (slack : ℕ → ℝ := sharpenedSlack η)
    (margin : ℕ → ℝ := degreeAdjustedMargin η) where
  degree : ℕ → ℕ
  samplePlus : ℕ → ℕ
  cutoff : ℝ
  cutoff_pos : 0 < cutoff
  width : ℝ
  width_ge_one : 1 ≤ width
  floor : ℝ
  floor_pos : 0 < floor
  degree_tendsto : Tendsto degree atTop atTop
  slack_pos : ∀ᶠ d in atTop, 0 < slack d
  parameters : ∀ᶠ d in atTop, SharpenedTruncation (degree d) cutoff 16 ∧
    WitnessCalibration (slack d) (width * slack d)
      (margin d) floor (degree d) d (samplePlus d)


namespace WitnessGeometry
variable {η : ℝ} {slack margin : ℕ → ℝ} (P : WitnessGeometry η slack margin)

/-- The degree `12K + 2` of the activation polynomial. -/
noncomputable def arity (d : ℕ) : ℕ := 12 * P.degree d + 2

/-- The size cutoff `⌈C K⌉` of the graph-matrix expansions. -/
noncomputable def size (d : ℕ) : ℕ := localizedSizeCutoff P.cutoff (P.degree d)

/-- The activation polynomial `p_K`. -/
noncomputable def polynomial (d : ℕ) : Polynomial ℝ := positiveLocalizedActivation (P.degree d)

/-- The nonlinear Chebyshev mass `A = ∫ p_K² dμ_sc − 1` of the activation. -/
noncomputable def mass (d : ℕ) : ℝ := activationMass (fun x => (P.polynomial d).eval x)

/-- The constant Chebyshev coefficient of the activation. -/
noncomputable def constant (d : ℕ) : ℝ := activationCoefficients (P.degree d) 0

/-- The sample size `m₋(d) = ⌊d² / (2 (1 + A))⌋` of the fitting witness. -/
noncomputable def sampleMinus (d : ℕ) : ℕ := calibratedSampleSize (P.mass d) d

/-- The aspect ratio `γ₋ = 2 m₋ / d²`. -/
noncomputable def aspectMinus (d : ℕ) : ℝ := aspect d (P.sampleMinus d)

/-- The aspect ratio `γ₊ = 2 m₊ / d²`. -/
noncomputable def aspectPlus (d : ℕ) : ℝ := aspect d (P.samplePlus d)

/-- The Chebyshev coefficients of the activation, with the linear one removed. -/
noncomputable def coefficients (d : ℕ) : ℕ → ℝ := activationCoefficients (P.degree d)

/-- The coefficients of the refutation witness: the constant one is adjusted by `c_R`, the others
are multiplied by `ρ = (1 − γ₊) / γ₊`. -/
noncomputable def dualCoefficients (d : ℕ) : ℕ → ℝ :=
  dualActivationCoefficients (P.degree d) (dualRatio (P.aspectPlus d))


noncomputable def primalCoefficients (d : ℕ) : ℕ → ℝ := primalActivationCoefficients (P.degree d)
noncomputable def primalExpansion (d : ℕ) : DerivationTree →₀ ℝ :=
  retained (P.primalCoefficients d) (P.degree d) (P.arity d) (P.size d)
noncomputable def dualExpansion (d : ℕ) : DerivationTree →₀ ℝ :=
  retained (P.dualCoefficients d) (P.degree d) (P.arity d) (P.size d)

noncomputable def defect (d : ℕ) : ℝ := witnessDefect P.cutoff (P.degree d) d

private theorem roundingLoss_nonneg (C : ℝ) (K d : ℕ) : 0 ≤ witnessRoundingLoss C K d := by
  have hm := positiveLocalizedActivation_gap_nonneg K
  have hA : 0 ≤ activationMass (fun x => (positiveLocalizedActivation K).eval x) := by linarith
  unfold witnessRoundingLoss
  positivity

theorem defect_nonneg (d : ℕ) : 0 ≤ P.defect d := by
  exact add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (roundingLoss_nonneg _ _ _)

noncomputable def dualFactor (d : ℕ) : ℝ :=
  cR (dualRatio (P.aspectPlus d)) (P.constant d) (P.mass d)

private theorem subcritical_of_cR_ge {ρ C A : ℝ} (hρ : 0 < ρ) (hC : C ≠ 0)
    (hge : ρ ≤ cR ρ C A) : ρ * A ≤ 1 := by
  have hp : 0 < cR ρ C A := hρ.trans_le hge
  have hr : 0 ≤ ρ * (1 - ρ * (A - C ^ 2)) / C ^ 2 :=
    (Real.sqrt_pos.mp hp).le
  have hs : cR ρ C A ^ 2 = ρ * (1 - ρ * (A - C ^ 2)) / C ^ 2 := Real.sq_sqrt hr
  have he := (eq_div_iff (pow_ne_zero 2 hC)).mp hs
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le hge 2) (sq_nonneg C)
  have hproduct : ρ * (ρ * A - 1) ≤ 0 := by nlinarith
  by_contra hn
  have hp' : 0 < ρ * A - 1 := sub_pos.mpr (lt_of_not_ge hn)
  exact (not_lt_of_ge hproduct) (mul_pos hρ hp')

theorem eventually_scalar_parameters : ∀ᶠ d in atTop,
    0 ≤ P.aspectMinus d ∧ P.aspectMinus d ≤ 1 / 2 ∧
    P.aspectPlus d ∈ Set.Ioc (1 / 2 : ℝ) (3 / 4) ∧
    0 < dualRatio (P.aspectPlus d) ∧ dualRatio (P.aspectPlus d) ≤ 1 ∧
    dualRatio (P.aspectPlus d) * P.mass d ≤ 1 ∧
    1 / 2 ≤ P.constant d ∧ (∀ j, |P.dualCoefficients d j| ≤ 5) ∧
    dualRatio (P.aspectPlus d) * (1 + slack d / 400) ≤ P.dualFactor d ∧
    P.dualFactor d ≤ 2 := by
  filter_upwards [P.parameters, P.degree_tendsto.eventually
    positiveLocalizedOffspringCoefficients_zero_eventually_half,
    P.slack_pos, eventually_gt_atTop (0 : ℕ)] with d hp hC hε hd
  dsimp only [WitnessCalibration] at hp
  rcases hp with ⟨_, _, _, _, _, hplus, hfactor, hfactor2, _⟩
  change P.aspectPlus d ∈ Set.Ioc (1 / 2 : ℝ) (3 / 4) at hplus
  have hA : 1 ≤ P.mass d := by
    change 1 ≤ activationMass (fun x => (positiveLocalizedActivation (P.degree d)).eval x)
    linarith [positiveLocalizedActivation_gap_nonneg (P.degree d)]
  have hcal := calibratedSampleSize_subcritical (show 0 ≤ P.mass d by linarith) hd
  change 0 ≤ P.aspectMinus d ∧ P.aspectMinus d * P.mass d ≤ 1 - P.aspectMinus d at hcal
  have hminus : P.aspectMinus d ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_left hA hcal.1
    linarith [hcal.2]
  have hρ : 0 < dualRatio (P.aspectPlus d) :=
    dualRatio_pos (by linarith [hplus.1]) (by linarith [hplus.2])
  have hρ1 : dualRatio (P.aspectPlus d) ≤ 1 := by
    unfold dualRatio
    apply (div_le_iff₀ (show 0 < P.aspectPlus d by linarith [hplus.1])).mpr
    linarith [hplus.1]
  change 1 / 2 ≤ P.constant d at hC
  change dualRatio (P.aspectPlus d) * (1 + slack d / 400) ≤
    cR (dualRatio (P.aspectPlus d)) (P.constant d) (P.mass d) at hfactor
  change cR (dualRatio (P.aspectPlus d)) (P.constant d) (P.mass d) ≤ 2 at hfactor2
  have hcrit : dualRatio (P.aspectPlus d) * P.mass d ≤ 1 :=
    subcritical_of_cR_ge (C := P.constant d) (A := P.mass d) hρ (by linarith) (by nlinarith [mul_pos hρ hε])
  have hcoeff (j : ℕ) : |P.dualCoefficients d j| ≤ 5 := by
    apply dualActivationCoefficients_abs_le _ _ hρ.le
    · simpa only [positiveLocalizedOffspringCoefficients_mass, mass, polynomial] using hcrit
    · change P.constant d ≠ 0
      linarith
  exact ⟨hcal.1, hminus, hplus, hρ, hρ1, hcrit, hC, hcoeff, hfactor, hfactor2⟩

theorem primal_mass_eq (d : ℕ) :
    (∑ j : Fin (P.arity d + 1), P.primalCoefficients d j.val ^ 2) = P.mass d :=
  primalActivationCoefficients_mass (P.degree d)

theorem eventually_primal_coefficients : ∀ᶠ d in atTop,
    P.primalCoefficients d 1 = 0 ∧ ∀ j, |P.primalCoefficients d j| ≤ 5 :=
  Eventually.of_forall (fun d =>
    ⟨primalActivationCoefficients_one (P.degree d), primalActivationCoefficients_abs_le (P.degree d)⟩)

theorem eventually_dual_coefficients : ∀ᶠ d in atTop,
    P.dualCoefficients d 1 = 0 ∧ ∀ j, |P.dualCoefficients d j| ≤ 5 := by
  filter_upwards [P.eventually_scalar_parameters] with d hd
  rcases hd with ⟨_, _, _, _, _, _, _, hb, _, _⟩
  exact ⟨dualActivationCoefficients_one _ _, hb⟩

/-- Flooring the primal sample count gives the required subcritical inequality
for the actual signed offspring coefficients. -/
theorem eventually_primal_mass : ∀ᶠ d in atTop,
    0 < ∑ j : Fin (P.arity d + 1), P.primalCoefficients d j.val ^ 2 ∧
    P.aspectMinus d * (∑ j : Fin (P.arity d + 1), P.primalCoefficients d j.val ^ 2) ≤
      1 - P.aspectMinus d := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  have hmass := primalActivationCoefficients_mass_pos (P.degree d)
  change 0 < ∑ j : Fin (P.arity d + 1), P.primalCoefficients d j.val ^ 2 at hmass
  refine ⟨hmass, ?_⟩
  rw [P.primal_mass_eq]
  have hA : 0 ≤ P.mass d := by rw [← P.primal_mass_eq]; exact hmass.le
  exact (calibratedSampleSize_subcritical hA hd).2

/-- The actual dual constant adjustment gives exact critical mass. -/
theorem eventually_dual_mass_eq : ∀ᶠ d in atTop,
    (∑ j : Fin (P.arity d + 1), P.dualCoefficients d j.val ^ 2) =
      dualRatio (P.aspectPlus d) := by
  filter_upwards [P.eventually_scalar_parameters] with d hd
  rcases hd with ⟨_, _, _, hρ, _, hcrit, hC, _, _, _⟩
  have hA : dualRatio (P.aspectPlus d) *
      (∑ j, positiveLocalizedOffspringCoefficients (P.degree d) j ^ 2) ≤ 1 := by
    simpa only [positiveLocalizedOffspringCoefficients_mass, mass, polynomial] using hcrit
  have hC0 : positiveLocalizedOffspringCoefficients (P.degree d) 0 ≠ 0 := by
    change P.constant d ≠ 0
    linarith
  exact dualActivationCoefficients_mass _ _ hρ.le hA hC0

theorem eventually_dual_mass : ∀ᶠ d in atTop,
    0 < ∑ j : Fin (P.arity d + 1), P.dualCoefficients d j.val ^ 2 ∧
    P.aspectPlus d * (∑ j : Fin (P.arity d + 1), P.dualCoefficients d j.val ^ 2) ≤
      1 - P.aspectPlus d := by
  filter_upwards [P.eventually_dual_mass_eq, P.eventually_scalar_parameters] with d hm hd
  rcases hd with ⟨_, _, hγ, hρ, _, _, _, _, _, _⟩
  rw [hm]
  refine ⟨hρ, ?_⟩
  have hγ0 : P.aspectPlus d ≠ 0 := by linarith [hγ.1]
  rw [dualRatio, mul_div_cancel₀ _ hγ0]

theorem eventually_primal_variance : ∀ᶠ d in atTop,
    1 - P.defect d ≤ leadingVariance (P.aspectMinus d) (P.primalExpansion d) ∧
    leadingVariance (P.aspectMinus d) (P.primalExpansion d) ≤ 1 := by
  filter_upwards [P.parameters, eventually_gt_atTop (0 : ℕ)] with d hd hd0
  dsimp only [WitnessCalibration] at hd
  have hminus := hd.1.primalMass d hd0 hd.2.1
  change 1 - 3 * (P.degree d : ℝ) ^ (-16 : ℝ) -
      witnessRoundingLoss P.cutoff (P.degree d) d ≤
        leadingVariance (P.aspectMinus d) (P.primalExpansion d) ∧
    leadingVariance (P.aspectMinus d) (P.primalExpansion d) ≤ 1 at hminus
  unfold defect witnessDefect
  exact ⟨by linarith [hminus.1], hminus.2⟩

theorem eventually_dual_variance : ∀ᶠ d in atTop,
    1 - P.defect d ≤ leadingVariance (P.aspectPlus d) (P.dualExpansion d) ∧
    leadingVariance (P.aspectPlus d) (P.dualExpansion d) ≤ 1 := by
  filter_upwards [P.parameters, P.eventually_scalar_parameters] with d hd hs
  rcases hs with ⟨_, _, hγ, _, _, hcrit, _, _, _, _⟩
  have hplus := hd.1.dualMass (P.aspectPlus d) (by linarith [hγ.1]) hγ.2 hcrit
  change 1 - 3 * (P.degree d : ℝ) ^ (-16 : ℝ) ≤
      leadingVariance (P.aspectPlus d) (P.dualExpansion d) ∧
    leadingVariance (P.aspectPlus d) (P.dualExpansion d) ≤ 1 at hplus
  have hr := roundingLoss_nonneg P.cutoff (P.degree d) d
  unfold defect witnessDefect
  exact ⟨by linarith [hplus.1], hplus.2⟩

/-- Variance bound for the actual first-exit matrix at any certified truncation exponent. -/
theorem primal_certificate_of_truncation {M : ℝ}
    (ht : ∀ᶠ d in atTop, SharpenedTruncation (P.degree d) P.cutoff M) : ∀ᶠ d in atTop,
    leadingVariance (P.aspectMinus d)
      (residual (P.primalCoefficients d) (P.degree d) (P.arity d) (P.size d)) ≤
        (P.degree d : ℝ) ^ (-M) := by
  filter_upwards [ht, P.eventually_primal_mass, P.eventually_scalar_parameters]
    with d hp hm hs
  have hcrit : P.aspectMinus d * P.mass d ≤ 1 - P.aspectMinus d := by
    rw [← P.primal_mass_eq]
    exact hm.2
  exact hp.primal (P.aspectMinus d) hs.1 (by linarith [hs.2.1]) hcrit (P.degree d)

/-- The same common cutoff works for the actual dual offspring law. -/
theorem dual_certificate_of_truncation {M : ℝ}
    (ht : ∀ᶠ d in atTop, SharpenedTruncation (P.degree d) P.cutoff M) : ∀ᶠ d in atTop,
    leadingVariance (P.aspectPlus d)
      (residual (P.dualCoefficients d) (P.degree d) (P.arity d) (P.size d)) ≤
        (P.degree d : ℝ) ^ (-M) := by
  filter_upwards [ht, P.eventually_scalar_parameters] with d hp hs
  rcases hs with ⟨_, _, hγ, _, _, hcrit, _, _, _, _⟩
  exact hp.dual (P.aspectPlus d) (by linarith [hγ.1]) hγ.2 hcrit (P.degree d)



theorem dualCoefficients_zero (d : ℕ) :
    P.dualCoefficients d 0 = P.constant d * P.dualFactor d := by
  simp only [dualCoefficients, dualActivationCoefficients, ite_true,
    dualOffspringCoefficients_zero, positiveLocalizedOffspringCoefficients_mass]
  exact mul_comm _ _

theorem dualCoefficients_positive_arity (d j : ℕ) (hj : 2 ≤ j) :
    P.dualCoefficients d j = dualRatio (P.aspectPlus d) * P.coefficients d j := by
  simp only [dualCoefficients, dualActivationCoefficients, ite_eq_right (by omega : j ≠ 0)]
  rfl

theorem eventually_dual_step_parameters : ∀ᶠ d in atTop,
    P.aspectPlus d ≠ 0 ∧ P.aspectPlus d ≠ 1 ∧ P.dualCoefficients d 1 = 0 ∧
    P.dualCoefficients d 0 = P.constant d * P.dualFactor d ∧
    ∀ j, 2 ≤ j → P.dualCoefficients d j = dualRatio (P.aspectPlus d) * P.coefficients d j := by
  filter_upwards [P.eventually_scalar_parameters] with d hd
  refine ⟨by linarith [hd.2.2.1.1], by linarith [hd.2.2.1.2], ?_,
    P.dualCoefficients_zero d, P.dualCoefficients_positive_arity d⟩
  exact dualActivationCoefficients_one _ _

theorem eventually_constant_abs : ∀ᶠ d in atTop, |P.constant d| ≤ 5 :=
  Eventually.of_forall (fun d => activationCoefficients_abs_le (P.degree d) 0)

theorem eventually_dual_constant_abs : ∀ᶠ d in atTop,
    |P.constant d * P.dualFactor d| ≤ 5 := by
  filter_upwards [P.eventually_scalar_parameters] with d hd
  rw [← P.dualCoefficients_zero]
  exact hd.2.2.2.2.2.2.2.1 0

theorem eventually_dualRatio_abs : ∀ᶠ d in atTop, |dualRatio (P.aspectPlus d)| ≤ 1 := by
  filter_upwards [P.eventually_scalar_parameters] with d hd
  rw [abs_of_pos hd.2.2.2.1]
  exact hd.2.2.2.2.1


end WitnessGeometry
end EllipsoidFitting.Quantitative
