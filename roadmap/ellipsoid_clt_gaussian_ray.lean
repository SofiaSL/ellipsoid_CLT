import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Gaussian section integral on a ray

The Gaussian positive-part expectation equals the normal density minus the threshold
times the survival function. Differentiating the survival function times the Gaussian
weight evaluates the whole ray integral, including its endpoint term.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology NNReal
namespace EllipsoidFitting.CriticalCLT

private abbrev rayPDF := gaussianPDFReal 0 1
private def rayTail (t : ℝ) := ∫ z in Ioi t, rayPDF z
private def rayExcess (t : ℝ) := ∫ z, max (z - t) 0 ∂gaussianReal 0 1

private lemma rayPDF_eq (z : ℝ) :
    rayPDF z = (√(2*π))⁻¹ * exp (-(1/2) * z^2) := by
  simp only [rayPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

private lemma exp_sq_decay {c : ℝ} (hc : 0 < c) :
    Tendsto (fun z : ℝ => exp (-c * z^2)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop (α := ℝ) (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop hc)

private lemma exp_sq_deriv (c z : ℝ) :
    HasDerivAt (fun x => exp (-c * x^2)) (-2*c*z * exp (-c * z^2)) z := by
  convert (((hasDerivAt_id' z).pow 2).const_mul (-c)).exp using 1
  simp
  ring

private lemma deriv_rayPDF (z : ℝ) : HasDerivAt rayPDF (-(z * rayPDF z)) z := by
  rw [show rayPDF = _ from funext rayPDF_eq]
  convert (exp_sq_deriv (1/2) z).const_mul ((√(2*π))⁻¹) using 1
  ring

private lemma integrable_ray_moment : Integrable (fun z => z * rayPDF z) := by
  refine ((integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul
    ((√(2*π))⁻¹)).congr (.of_forall fun z => ?_)
  dsimp only
  rw [rayPDF_eq]
  ring

private lemma rayPDF_moment (t : ℝ) :
    (∫ z in Ioi t, z * rayPDF z) = rayPDF t := by
  have hl : Tendsto rayPDF atTop (𝓝 0) := by
    rw [show rayPDF = _ from funext rayPDF_eq]
    simpa only [mul_zero] using
      (exp_sq_decay (by norm_num : (0:ℝ) < 1/2)).const_mul ((√(2*π))⁻¹)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t)
    (fun z _ => deriv_rayPDF z) integrable_ray_moment.neg.integrableOn hl
  simpa only [integral_neg, zero_sub, neg_inj] using h

private lemma deriv_rayTail (t : ℝ) : HasDerivAt rayTail (-rayPDF t) t := by
  have h : rayTail = fun x => rayTail 0 - ∫ z in (0:ℝ)..x, rayPDF z := by
    funext x
    unfold rayTail
    exact eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi
      (integrable_gaussianPDFReal _ _).integrableOn (integrable_gaussianPDFReal _ _).integrableOn)
  rw [h]
  have hc : Continuous rayPDF := continuous_iff_continuousAt.mpr
    (fun x => (deriv_rayPDF x).continuousAt)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub _

private lemma rayTail_bounds (t : ℝ) : 0 ≤ rayTail t ∧ rayTail t ≤ 1 := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun _ _ => gaussianPDFReal_nonneg _ _ _), ?_⟩
  rw [← integral_gaussianPDFReal_eq_one (0:ℝ) (by norm_num : (1 : ℝ≥0) ≠ 0)]
  exact setIntegral_le_integral (integrable_gaussianPDFReal _ _)
    (.of_forall fun z => gaussianPDFReal_nonneg _ _ z)

private lemma rayExcess_eq (t : ℝ) : rayExcess t = rayPDF t - t * rayTail t := by
  rw [rayExcess, integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  have h : (fun z => rayPDF z • max (z - t) 0) =
      (Ioi t).indicator (fun z => z * rayPDF z - t * rayPDF z) := by
    funext z
    by_cases hz : t < z
    · rw [indicator_of_mem hz, max_eq_left (sub_nonneg.mpr hz.le), smul_eq_mul]
      ring
    · rw [indicator_of_notMem hz, max_eq_right (sub_nonpos.mpr (not_lt.mp hz)), smul_zero]
  rw [h, integral_indicator measurableSet_Ioi, integral_sub integrable_ray_moment.integrableOn
    ((integrable_gaussianPDFReal _ _).const_mul t).integrableOn, integral_const_mul, rayPDF_moment]
  rfl

private lemma rayExcess_bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rayExcess t ∧ rayExcess t ≤ rayPDF t := by
  refine ⟨integral_nonneg (fun _ => le_max_right _ _), ?_⟩
  rw [rayExcess_eq]
  exact sub_le_self _ (mul_nonneg ht (rayTail_bounds t).1)

private lemma continuous_rayExcess : Continuous rayExcess := by
  rw [show rayExcess = _ from funext rayExcess_eq]
  exact continuous_iff_continuousAt.mpr fun t => (deriv_rayPDF t).continuousAt.sub
    (continuousAt_id.mul (deriv_rayTail t).continuousAt)

private lemma ray_weighted_mass {s c : ℝ} (hs : 0 < s) (hc : c = (s⁻¹^2-1)/2) :
    (∫ z in Ioi (0:ℝ), exp (-c * z^2) * rayPDF z) = s/2 := by
  have he (z : ℝ) : exp (-c * z^2) * rayPDF z =
      (√(2*π))⁻¹ * exp (-(s⁻¹^2/2)*z^2) := by
    rw [rayPDF_eq, mul_left_comm, ← exp_add, hc]
    congr 2
    ring
  simp_rw [he, integral_const_mul, integral_gaussian_Ioi]
  rw [show π / (s⁻¹^2/2) = (2*π)*s^2 by field_simp, Real.sqrt_mul (by positivity : 0 ≤ 2*π),
    Real.sqrt_sq hs.le]
  field_simp

private lemma rayTail_zero : rayTail 0 = 1/2 := by
  simpa only [rayTail, neg_zero, zero_mul, exp_zero, one_mul] using
    ray_weighted_mass (s := 1) (c := 0) (by norm_num) (by norm_num)

private lemma weighted_excess_integrable {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun z => exp (-c * z^2) * rayExcess z) (Ioi 0) := by
  have hm : Continuous (fun z : ℝ => exp (-c * z^2) * rayExcess z) :=
    (show Continuous (fun z : ℝ => exp (-c * z^2)) by fun_prop).mul continuous_rayExcess
  refine (integrable_gaussianPDFReal 0 1).integrableOn.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  obtain ⟨h1,h2⟩ := rayExcess_bounds (show 0 ≤ z from le_of_lt hz)
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le h1)]
  exact (mul_le_of_le_one_left h1 (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _)))).trans h2

private lemma weighted_excess_formula {s c : ℝ} (hs : 0 < s)
    (hc : c = (s⁻¹^2-1)/2) (hpos : 0 < c) :
    4*c * (∫ z in Ioi (0:ℝ), exp (-c * z^2) * rayExcess z) = s⁻¹-1 := by
  let G (z : ℝ) := exp (-c * z^2)
  have hG : Continuous G := by unfold G; fun_prop
  have hG1 (z : ℝ) : G z ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) (sq_nonneg _))
  have hi : Integrable (fun z => G z * rayPDF z) := by
    refine (integrable_gaussianPDFReal 0 1).bdd_mul hG.aestronglyMeasurable
      (c := 1) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact hG1 z
  have hd (z : ℝ) : HasDerivAt (fun x => G x * rayTail x)
      (2*c * (G z * rayExcess z) - (1+2*c) * (G z * rayPDF z)) z := by
    rw [rayExcess_eq]
    convert (exp_sq_deriv c z).mul (deriv_rayTail z) using 1
    unfold G
    ring
  have hl : Tendsto (fun z => G z * rayTail z) atTop (𝓝 0) := by
    exact squeeze_zero (fun z => mul_nonneg (exp_pos _).le (rayTail_bounds z).1)
      (fun z => mul_le_of_le_one_right (exp_pos _).le (rayTail_bounds z).2) (exp_sq_decay hpos)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun z _ => hd z)
    (((weighted_excess_integrable hpos.le).const_mul (2*c)).sub
      (hi.integrableOn.const_mul (1+2*c))) hl
  rw [integral_sub ((weighted_excess_integrable hpos.le).const_mul (2*c))
    (hi.integrableOn.const_mul (1+2*c)), integral_const_mul, integral_const_mul,
    rayTail_zero] at he
  unfold G at he
  rw [ray_weighted_mass hs hc] at he
  norm_num only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    exp_zero, one_mul] at he
  have heq : (1+2*c)*s = s⁻¹ := by rw [hc]; field_simp; ring
  linarith

/-- Gaussian decay of the positive excess makes the ray integral finite even at c=0. -/
theorem gaussian_ray_integrable {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c) :
    IntegrableOn (fun t => Real.exp (-c*((1+t^2)*x)) * Real.sqrt x *
      (∫ z, max (z - t*Real.sqrt x) 0 ∂gaussianReal 0 1)) (Ioi 0) := by
  let F (t : ℝ) := exp (-c*((1+t^2)*x)) * √x * rayExcess (t*√x)
  have hF : Continuous F := by
    unfold F
    have ha : Continuous (fun t : ℝ => exp (-c*((1+t^2)*x)) * √x) := by fun_prop
    exact ha.mul (continuous_rayExcess.comp (show Continuous (fun t : ℝ => t*√x) by fun_prop))
  change IntegrableOn F (Ioi 0)
  have hi := (integrable_exp_neg_mul_sq (show 0 < x/2 by positivity)).const_mul
    (√x * (√(2*π))⁻¹)
  refine hi.integrableOn.mono' hF.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  obtain ⟨h1,h2⟩ := rayExcess_bounds (mul_nonneg (le_of_lt ht) (sqrt_nonneg x))
  have he : exp (-c*((1+t^2)*x)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (by positivity))
  unfold F
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul (mul_le_of_le_one_left (sqrt_nonneg _) he) h2 h1 (sqrt_nonneg _)).trans_eq ?_
  rw [rayPDF_eq, mul_pow, sq_sqrt hx.le, ← mul_assoc]
  congr 2
  ring

/-- The integral of the excess above a moving threshold in a standard Gaussian ray. -/
theorem gaussian_ray_integral {x s c : ℝ} (hx : 0 < x) (hs : 0 < s) (hs' : s ≤ 1)
    (hc : c = (s⁻¹^2-1)/2) :
    4*c * (∫ t in Ioi (0:ℝ), Real.exp (-c*((1+t^2)*x)) * Real.sqrt x *
      (∫ z, max (z - t*Real.sqrt x) 0 ∂gaussianReal 0 1)) = (s⁻¹-1) * Real.exp (-c*x) := by
  rcases hs'.eq_or_lt with h|h
  · subst s
    simp [hc]
  have hpos : 0 < c := by
    rw [hc]
    have hu : 1 < s⁻¹ := (one_lt_inv₀ hs).mpr h
    have hv : 1 < s⁻¹^2 := one_lt_pow₀ hu (by norm_num)
    positivity
  let g (z : ℝ) := exp (-c * z^2) * rayExcess z
  have hlin (t : ℝ) : exp (-c*((1+t^2)*x)) * √x *
      (∫ z, max (z - t*√x) 0 ∂gaussianReal 0 1) =
      exp (-c*x) * (√x * g (t * √x)) := by
    rw [show -c*((1+t^2)*x) = -c*x + -c * (t * √x)^2 by
      rw [mul_pow, sq_sqrt hx.le]; ring, exp_add]
    change _ * _ * rayExcess _ = _
    unfold g
    ring
  have hsub := integral_comp_mul_right_Ioi' g 0 (sqrt_pos.mpr hx)
  rw [smul_eq_mul, zero_mul] at hsub
  simp_rw [hlin, integral_const_mul]
  rw [hsub, mul_left_comm, mul_comm (exp _), weighted_excess_formula hs hc hpos]

end EllipsoidFitting.CriticalCLT
