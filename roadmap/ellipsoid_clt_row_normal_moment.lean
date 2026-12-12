import roadmap.ellipsoid_clt_row_even

/-!
# The second moment of the Gaussian positive-part profile

The variance correction multiplies the leading integrand by the
square of the ray coordinate. Integrating over the triangle first
reduces its value to the fourth moment of a half Gaussian.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace EllipsoidFitting.CriticalCLT.RowVariation
open private RowVariation.normalPart_shift from roadmap.ellipsoid_clt_row_fourier

private theorem weighted_triangle (y : ℝ) :
    IntegrableOn (fun s => s^2*max (y - s) 0) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), s^2*max (y - s) 0) = (max y 0)^4/12 := by
  let r := max y 0
  have hr : 0 ≤ r := le_max_right _ _
  have he : (Ioi (0:ℝ)).indicator (fun s => s^2*max (y - s) 0) =
      (Ioc 0 r).indicator (fun s => r*s^2 - s^3) := by
    funext s
    by_cases h : 0 < s
    · rw [indicator_of_mem (mem_Ioi.mpr h)]
      by_cases h' : s ≤ r
      · have hy : 0 ≤ y := by unfold r at h'; grind
        rw [indicator_of_mem (show s ∈ Ioc 0 r from ⟨h,h'⟩)]
        rw [show r = y from max_eq_left hy] at h' ⊢
        rw [max_eq_left (sub_nonneg.mpr h')]
        ring
      · rw [indicator_of_notMem (show s ∉ Ioc 0 r from fun k => h' k.2),
          max_eq_right (sub_nonpos.mpr ((le_max_left y 0).trans (le_of_not_ge h'))),mul_zero]
    · simp [h]
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi,he,integrable_indicator_iff measurableSet_Ioc]
    exact (show Continuous (fun s : ℝ => r*s^2-s^3) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · rw [← integral_indicator measurableSet_Ioi,he,integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hr, intervalIntegral.integral_sub
        (show IntervalIntegrable (fun s => r*s^2) volume 0 r from
          (show Continuous (fun s : ℝ => r*s^2) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun x : ℝ => x^3) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,integral_pow,integral_pow]
    norm_num [r]
    ring

private theorem half_fourth_int : Integrable (fun y => (max y 0)^4) (gaussianReal 0 1) := by
  have h : Integrable (fun s : ℝ => s^4) (gaussianReal 0 1) := by
    simpa [norm_pow,(by decide : Even 4).pow_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow'
  refine h.mono' (by fun_prop) (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  rcases le_total 0 y with e|e
  · rw [max_eq_left e]
  · rw [max_eq_right e]
    simp
    positivity

private theorem half_fourth_mean :
    (∫ y, (max y 0)^4 ∂gaussianReal 0 1) = 3/2 := by
  let μ := gaussianReal 0 1
  have hn : Measure.map (fun y : ℝ => -y) μ = μ := by simp [μ, gaussianReal_map_neg]
  have hi : Integrable (fun y => (max (-y) 0)^4) μ :=
    (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun y : ℝ => (max y 0)^4)
      (Measure.map (fun y : ℝ => -y) μ)) (by fun_prop)).mp (by rw [hn]; exact half_fourth_int)
  have he : (∫ y, (max (-y) 0)^4 ∂μ) = ∫ y, (max y 0)^4 ∂μ := by
    rw [← integral_map (φ := fun y : ℝ => -y) (f := fun y : ℝ => (max y 0)^4)
      (by fun_prop) (by fun_prop), hn]
  have hv : (∫ y : ℝ, y^4 ∂μ) = 3 := by
    have h := integral_gaussian_pow_add_two 1 2
    rw [show (∫ s : ℝ, s^2 ∂μ) = 1 by simpa [μ] using integral_gaussian_pow_add_two 1 0] at h
    norm_num [μ] at h
    exact h
  have hs (y : ℝ) : y^4 = (max y 0)^4 + (max (-y) 0)^4 := by
    cases le_total 0 y with
    | inl h => simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    | inr h => simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)];ring
  conv_lhs at hv => arg 2; ext y; rw [hs]
  rw [integral_add half_fourth_int hi, he] at hv
  change (∫ y, (max y 0)^4 ∂μ) = 3/2
  linarith

private theorem weighted_triangle_int :
    Integrable (fun p : ℝ × ℝ => p.2^2*max (p.1-p.2) 0)
      ((gaussianReal 0 1).prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff (by fun_prop)).mpr
    ⟨.of_forall fun y => (weighted_triangle y).1, ?_⟩
  have hn (s y : ℝ) : 0 ≤ s^2 * max (y-s) 0 := mul_nonneg (sq_nonneg _) (le_max_right _ _)
  simp_rw [Real.norm_of_nonneg (hn _ _), fun y => (weighted_triangle y).2]
  exact half_fourth_int.div_const _

theorem normalPart_weighted : IntegrableOn (fun s => s^2*normalPart (-s)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), s^2*normalPart (-s)) = 1/8 := by
  simp_rw [RowVariation.normalPart_shift,← integral_const_mul]
  refine ⟨weighted_triangle_int.integral_prod_right,?_⟩
  rw [← integral_integral_swap (f := fun y s => s^2*max (y-s) 0) weighted_triangle_int]
  simp_rw [fun y => (weighted_triangle y).2]
  rw [integral_div,half_fourth_mean]
  norm_num

/-! ## Integrated leading term with a fixed quadratic correction -/

def normalProfile (w s : ℝ) : ℂ := (2 + w*(s:ℂ)^2)*normalPart (-s)

theorem normalProfile_integral (w : ℝ) : IntegrableOn (normalProfile w) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), normalProfile w s) = 1/2+(w:ℂ)/8 := by
  have he (s : ℝ) : normalProfile w s =
      2*(normalPart (-s):ℂ) + (w:ℂ)*((s^2*normalPart (-s):ℝ):ℂ) := by
    rw [normalProfile,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  rw [show normalProfile w = _ from funext he]
  have hi : IntegrableOn (fun s => (normalPart (-s):ℂ)) (Ioi 0) := normalPart_int.ofReal
  have hj : IntegrableOn (fun s => ((s^2*normalPart (-s):ℝ):ℂ)) (Ioi 0) := normalPart_weighted.1.ofReal
  have hu := hi.const_mul (2:ℂ)
  have hv := hj.const_mul (w:ℂ)
  refine ⟨hu.fun_add hv,?_⟩
  refine (integral_add hu hv).trans ?_
  rw [integral_const_mul,integral_const_mul,integral_complex_ofReal,
    integral_complex_ofReal,normalPart_mean,normalPart_weighted.2]
  push_cast
  ring

theorem normalProfile_tail {w : ℝ} (hw : |w| ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖normalProfile w s‖ ≤ 3*Real.exp 32*Real.exp (-7*s) := by
  have hn : 0 ≤ normalPart (-s) := integral_nonneg fun _ => le_max_right _ _
  have ht : s^2 ≤ 2*Real.exp s := by
    have hh := Real.pow_div_factorial_le_exp s hs 2
    norm_num [Nat.factorial] at hh
    linarith
  rw [normalProfile,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]
  refine (mul_le_mul (norm_add_le _ _) (normalPart_upper s (by norm_num : (0:ℝ) < 8)) hn
    (by positivity)).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,
    Complex.norm_ofNat]
  have he : 2+|w| *s^2 ≤ 4*Real.exp s := by
    linarith only [ht,mul_le_mul_of_nonneg_right hw (sq_nonneg s),Real.one_le_exp_iff.mpr hs]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ Real.exp (8^2/2)/8*Real.exp (-8*s))).trans ?_
  rw [show (8:ℝ)^2/2 = 32 by norm_num,
    show 4*Real.exp s * (Real.exp 32 / 8 * Real.exp (-8*s)) =
      (1/2)*Real.exp 32*(Real.exp s * Real.exp (-8*s)) by ring,← Real.exp_add,
    show s + -8*s = -7*s by ring]
  gcongr
  norm_num

end EllipsoidFitting.CriticalCLT.RowVariation
