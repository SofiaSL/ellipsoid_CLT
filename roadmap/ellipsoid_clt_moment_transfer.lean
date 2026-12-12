import roadmap.ellipsoid_clt_models
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Transfer of means and variances under a mean-square approximation

An error tending to zero in mean square controls both its mean and the change in
standard deviation. The probability spaces may depend on the dimension.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

private theorem sqrt_integral_sq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Real.sqrt (∫ z, X z ^ 2 ∂μ) = ‖hX.toLp X‖ := by
  have he : (∫ z, X z ^ 2 ∂μ) = ‖hX.toLp X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hX.coeFn_toLp] with z hz
    rw [hz, Real.inner_apply, sq]
  rw [he, Real.sqrt_sq (norm_nonneg _)]

private theorem moment_error_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (a c : ℝ) :
    let r := Real.sqrt (∫ z, ((Y z - X z) / a - c) ^ 2 ∂μ)
    |((∫ z, Y z ∂μ) - ∫ z, X z ∂μ) / a - c| ≤ r ∧
    |Real.sqrt ((∫ z, (Y z - ∫ w, Y w ∂μ) ^ 2 ∂μ) / a ^ 2) -
      Real.sqrt ((∫ z, (X z - ∫ w, X w ∂μ) ^ 2 ∂μ) / a ^ 2)| ≤ r := by
  let R := fun z => (Y z - X z) / a - c
  let C := fun (f : Ω → ℝ) z => (f z - ∫ w, f w ∂μ) / a
  have hdiv {f : Ω → ℝ} (hf : MemLp f 2 μ) : MemLp (fun z => f z / a) 2 μ := by
    simpa only [div_eq_mul_inv] using hf.mul_const a⁻¹
  have hR : MemLp R 2 μ := (hdiv (hY.sub hX)).sub (memLp_const c)
  have hmean : (∫ z, R z ∂μ) = ((∫ z, Y z ∂μ) - ∫ z, X z ∂μ) / a - c := by
    have hi : Integrable (fun z => (Y z - X z) / a) μ :=
      (hdiv (hY.sub hX)).integrable one_le_two
    unfold R
    rw [integral_sub hi (integrable_const _), integral_div,
      integral_sub (hY.integrable one_le_two) (hX.integrable one_le_two)]
    simp
  constructor
  · have hn := variance_nonneg R μ
    rw [variance_eq_sub hR, hmean] at hn
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sub_nonneg.mp hn)
  · have hC {f : Ω → ℝ} (hf : MemLp f 2 μ) : MemLp (C f) 2 μ :=
      hdiv (hf.sub (memLp_const _))
    have hnorm (f : Ω → ℝ) (hf : MemLp f 2 μ) :
        Real.sqrt ((∫ z, (f z - ∫ w, f w ∂μ) ^ 2 ∂μ) / a ^ 2) = ‖(hC hf).toLp (C f)‖ := by
      rw [← sqrt_integral_sq (hC hf)]
      simp only [C, div_pow, integral_div]
    rw [hnorm Y hY, hnorm X hX]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← MemLp.toLp_sub, ← sqrt_integral_sq]
    apply Real.sqrt_le_sqrt
    refine le_trans (le_of_eq ?_) (variance_le_expectation_sq hR.aestronglyMeasurable)
    rw [variance_eq_integral hR.aemeasurable, hmean]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    simp only [Pi.sub_apply, C, R]
    ring

/-- If the normalized change converges in mean square to a constant, the means
shift by this constant and the limiting normalized variance stays the same. -/
theorem mean_variance_transfer {Ω : ℕ → Type} [∀ d, MeasurableSpace (Ω d)]
    (μ : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (μ d)]
    (X Y : ∀ d, Ω d → ℝ) (hX : ∀ d, MemLp (X d) 2 (μ d)) (hY : ∀ d, MemLp (Y d) 2 (μ d))
    {c s : ℝ}
    (h : Tendsto (fun d => ∫ z, ((Y d z - X d z) / (d : ℝ) - c) ^ 2 ∂μ d) atTop (𝓝 0))
    (hv : Tendsto (fun d => (∫ z, (X d z - ∫ w, X d w ∂μ d) ^ 2 ∂μ d) / (d : ℝ) ^ 2)
      atTop (𝓝 s)) :
    Tendsto (fun d => ((∫ z, Y d z ∂μ d) - ∫ z, X d z ∂μ d) / (d : ℝ)) atTop (𝓝 c) ∧
    Tendsto (fun d => (∫ z, (Y d z - ∫ w, Y d w ∂μ d) ^ 2 ∂μ d) / (d : ℝ) ^ 2)
      atTop (𝓝 s) := by
  have hbound (d : ℕ) := moment_error_le (hX d) (hY d) d c
  have hr := h.sqrt
  rw [Real.sqrt_zero] at hr
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun d => (hbound d).1) hr
  · have hs : 0 ≤ s := ge_of_tendsto' hv fun d =>
      div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    have hstd : Tendsto (fun d => Real.sqrt
        ((∫ z, (Y d z - ∫ w, Y d w ∂μ d) ^ 2 ∂μ d) / (d : ℝ) ^ 2))
        atTop (𝓝 (Real.sqrt s)) := by
      have hlow := hv.sqrt.sub hr
      have hupp := hv.sqrt.add hr
      rw [sub_zero] at hlow
      rw [add_zero] at hupp
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp
        (fun d => by linarith [(abs_le.mp (hbound d).2).1])
        (fun d => by linarith [(abs_le.mp (hbound d).2).2])
    have ht := hstd.pow 2
    rw [Real.sq_sqrt hs] at ht
    exact Tendsto.congr (fun d => Real.sq_sqrt
      (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))) ht

end EllipsoidFitting.CriticalCLT
