import Ellipsoid.CLT.covariance_statistics
import Ellipsoid.CLT.spectral_moment

/-! # Sixth moments of the normalized fresh-row statistics

Conditioning on the probe turns the test into a shifted Gaussian quadratic
form. Its sixth moment is bounded by a constant times the sixth power of
the normalized projection length. Comparing this length with the whole
Gaussian norm gives a uniform estimate whenever the radius stays positive.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow Graph.GaussianQuadratic
open private bias bias_le stat_eq integrate_row from Ellipsoid.CLT.covariance_statistics

variable {d : ℕ} {r a : ℝ} {K : SectionCone (MatE d)}
  {U : Probe d → MatE d}

/-! ## Conditioning on the probe -/

private lemma sixth_shift {x m v : ℝ} (hm : |m| ≤ v) :
    |x / √2 + m| ^ 6 ≤ 64 * (x ^ 6 + v ^ 6) := by
  have hv := (abs_nonneg _).trans hm
  have ht : |x / √2 + m| ≤ 2 * max |x| v := by
    rw [two_mul]
    refine (abs_add_le _ _).trans (add_le_add (le_trans ?_ (le_max_left _ _))
      (hm.trans (le_max_right _ _)))
    rw [abs_div, abs_of_pos (by positivity : 0 < √2)]
    exact div_le_self (abs_nonneg _) (one_le_sqrt.mpr (by norm_num))
  refine (pow_le_pow_left₀ (abs_nonneg _) ht 6).trans ?_
  rw [mul_pow, show (2:ℝ)^6 = 64 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rcases le_total |x| v with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h, Even.pow_abs (by decide : Even 6)]
  exact le_add_of_nonneg_right (by positivity)

lemma quadratic_sixth (P : MatE d) (m : ℝ) (hs : (toMat P).IsHermitian) (hm : |m| ≤ ‖P‖) :
    (∫ g, |quadratic P m g| ^ 6 ∂standardPointLaw d) ≤ 200000000 * ‖P‖^6 := by
  have hi : Integrable (fun g => |quadratic P m g| ^ 6) (standardPointLaw d) := by
    simpa only [Even.pow_abs (by decide : Even 6)] using quadratic_pow_integrable P m 6
  have hj : Integrable (fun g => centeredQuadratic (toMat P) g ^ 6) (standardPointLaw d) :=
    integrable_centeredQuadratic_pow _ _
  have ht : (∫ g, centeredQuadratic (toMat P) g ^ 6 ∂standardPointLaw d) ≤
      12^6 * ‖P‖^6 := by
    have h := integral_abs_centeredQuadratic_pow_even_le (toMat P)
      (Matrix.isHermitian_iff_isSymm.mp hs) 3
    rw [← norm_sq_ofMat, ofMat_toMat, ← pow_mul] at h
    simp only [pow_abs_two_mul, Nat.cast_ofNat, show (4:ℝ) * 3 = 12 by norm_num] at h
    exact h
  refine (integral_mono hi ((hj.fun_add (integrable_const (‖P‖^6))).const_mul 64)
    (fun g => sixth_shift hm)).trans ?_
  rw [integral_const_mul, integral_add hj (integrable_const _), integral_const,
    probReal_univ, one_smul]
  linarith only [ht, show 0 ≤ ‖P‖^6 by positivity]

private lemma conditional_sixth (hd : 0 < d) (hr : r ≤ 1) (h : Regular r a K)
    (x : MatE d) :
    (∫ g, |quadratic (unitProj K x) (bias a K x) g|^6 ∂standardPointLaw d) ≤
      200000000 * (√K.dimension)⁻¹ ^ 6 * ‖x‖^6 := by
  have hm := (bias_le hd h x).trans (mul_le_of_le_one_left (norm_nonneg _) hr)
  refine (quadratic_sixth _ _ (h.sym _ (unit_mem K x)) hm).trans ?_
  rw [unitProj, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (√K.dimension)⁻¹),
    mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (K.proj_norm_le x) _) (by positivity)) (by norm_num)

/-! ## Uniform estimate on the interior -/

/-- A single statistic at either probe has uniformly bounded sixth moment
when the radius is bounded below.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem stat_sixth (hd : 0 < d) (hr : r ≤ 1) (h : Regular r a K)
    (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    (∫ z, |statistic a K U z| ^ 6 ∂jointLaw d) ≤ 3000000000 / (radius K)^6 := by
  have hi : Integrable (fun z => ‖U z‖^6) (probes d) :=
    hu.integrable_comp_of_integrable
      ((IsGaussian.memLp_id (stdGaussian (MatE d)) 6 (by norm_num)).integrable_norm_pow
        (p := 6) (by decide))
  have hf (z : Probe d) : Integrable (fun g => |statistic a K U (g,z)|^6)
      (standardPointLaw d) := by
    simp only [stat_eq hd, Even.pow_abs (by decide : Even 6)]
    exact quadratic_pow_integrable _ _ _
  let C := 200000000 * (√K.dimension)⁻¹ ^ 6
  have hb (z : Probe d) : |(∫ g, |statistic a K U (g,z)|^6 ∂standardPointLaw d) - 0| ≤
      C * ‖U z‖^6 := by
    rw [sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)]
    simp only [stat_eq hd]
    exact conditional_sixth hd hr h (U z)
  have he := (integrate_row ((statistic_meas a K hu.measurable).abs.pow_const 6)
    (fun _ => by positivity) hf (integrable_const 0) (hi.const_mul C) hb).2
  rw [integral_zero, sub_zero, integral_const_mul] at he
  have h₆ : (∫ z, ‖U z‖^6 ∂probes d) ≤ 15*(d:ℝ)^6 := by
    have ht := Spectral.sixth_moment d
    rw [← hu.map_eq, integral_map hu.measurable.aemeasurable (by fun_prop)] at ht
    exact ht
  refine (le_of_abs_le he).trans ((mul_le_mul_of_nonneg_left h₆
    (by unfold C; positivity : 0 ≤ C)).trans_eq ?_)
  unfold C radius
  rw [div_pow, div_div_eq_mul_div, inv_pow]
  ring

theorem stat_sixth_uniform (hd : 0 < d) (hr : r ≤ 1) (h : Regular r a K)
    (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) {p₀ : ℝ}
    (hp : 0 < p₀) (hK : p₀ ≤ radius K) :
    (∫ z, |statistic a K U z| ^ 6 ∂jointLaw d) ≤ 3000000000 / p₀^6 :=
  (stat_sixth hd hr h hu).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ hp.le hK _))

end EllipsoidFitting.CriticalCLT.CovarianceCut
