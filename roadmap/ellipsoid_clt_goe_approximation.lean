import roadmap.ellipsoid_clt_goe_gradient
import roadmap.ellipsoid_clt_goe_semicircle

/-!
# Mean-square polynomial approximation to the positive part

A polynomial of the normalized probe is diagonal in the same basis as
the positive part. The squared Frobenius approximation error therefore
reduces to a continuous spectral statistic of polynomial growth. A
polynomial majorant controls the tails outside the approximation interval.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Topology

namespace EllipsoidFitting.CriticalCLT.GOE
open TighterWindow
open Graph.MPInsertion.GaussianIBP Graph.GaussianLinearHilbertMoment
open Graph.OriginalEstimatesProof

variable {d : ℕ}

/-! ## Spectral reduction -/

theorem aeval_specMat {A : Mat d} (h : A.IsHermitian) (f : Fin d → ℝ) (p : ℝ[X]) :
    aeval (specMat h f) p = specMat h (fun i => p.eval (f i)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, eval_C, Algebra.algebraMap_eq_smul_one]
    simpa [specMat] using (specMat_add_const h (fun _ => 0) a).symm
  | add p q hp hq =>
    simp only [map_add, eval_add, hp, hq]
    unfold specMat
    rw [← diagonal_add, Matrix.mul_add, Matrix.add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, ih, aeval_X]
    simp only [eval_mul, eval_X]
    unfold specMat
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (eigU h)ᵀ,
      ← Matrix.mul_assoc (eigU h)ᵀ, eigU_transpose_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc (eigU h * _) _ _, Matrix.mul_assoc (eigU h), diagonal_mul_diagonal]

theorem normalized_spectral (g : MatE d) :
    normalized g = specMat (symPart_isHermitian (toMat g))
      (fun i => Real.sqrt 2 / Real.sqrt d *
        (symPart_isHermitian (toMat g)).eigenvalues i) := by
  rw [specMat_smul, ← eq_specMat_eigenvalues]
  rfl

theorem positive_error_eq (p : ℝ[X]) (g : MatE d) :
    ‖(Real.sqrt 2 / Real.sqrt d) • goePositive d g - ofMat (aeval (normalized g) p)‖^2 / d =
      average (fun x => (max x 0 - p.eval x)^2) g := by
  let c := Real.sqrt 2 / Real.sqrt d
  let h := symPart_isHermitian (toMat g)
  have hpos : c • goePositive d g =
      ofMat (specMat h (fun i => max (c * h.eigenvalues i) 0)) := by
    have e (i : Fin d) : max (c * h.eigenvalues i) 0 = c * max (h.eigenvalues i) 0 := by
      rw [mul_max_of_nonneg _ _ (by unfold c; positivity), mul_zero]
    simp_rw [e]
    rw [specMat_smul]
    rfl
  have hsub (A B : Mat d) : ofMat A - ofMat B = ofMat (A-B) := rfl
  rw [hpos, normalized_spectral, aeval_specMat, hsub, ← specMat_sub, norm_sq_ofMat,
    frobInner_specMat, div_eq_inv_mul, average]
  simp only [sq]
  rfl

private theorem error_meas (p : ℝ[X]) :
    Measurable (average (d := d) (fun x => (max x 0 - p.eval x)^2)) := by
  have h : Continuous (normalized (d := d)) := by
    unfold normalized symPart
    have hc := continuous_toMat (d := d)
    fun_prop
  have h1 := (Polynomial.continuous_aeval p).comp h
  have h2 := (goePositive_lipschitz d).continuous
  have h3 : Continuous (ofMat (d := d)) := by unfold ofMat; fun_prop
  have h4 := h3.comp h1
  simp only [Function.comp_def] at h4
  rw [show average (d := d) (fun x => (max x 0 - p.eval x)^2) = _ from
    (funext (positive_error_eq p)).symm]
  exact ((((continuous_const (y := Real.sqrt 2 / Real.sqrt d)).smul h2).sub h4).norm.pow 2).measurable.div_const (d : ℝ)

/-! ## A continuous test with polynomial growth -/

private theorem polynomial_sandwich (f : ℝ → ℝ) (hf : Continuous f)
    (a : ℝ[X]) (ha : ∀ x, |f x| ≤ a.eval x) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : ℝ[X], (∀ x, |p.eval x - f x| ≤ q.eval x) ∧ semicircleMean q ≤ 2*ε := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-3) 3 f hf.continuousOn ε hε
  let B := p^2 + 1 + a
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun x => B.eval x) (s := Set.Icc (-2:ℝ) 2) (by fun_prop)
  have hB (x : ℝ) : |p.eval x - f x| ≤ B.eval x := by
    rw [show B = p^2 + 1 + a from rfl, eval_add, eval_add, eval_pow, eval_one]
    exact (abs_sub _ _).trans (add_le_add (by
      nlinarith [sq_abs (p.eval x), sq_nonneg (|p.eval x|-1)]) (ha _))
  have hBn (x : ℝ) : 0 ≤ B.eval x := (abs_nonneg _).trans (hB x)
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/9)
    (by norm_num)).const_mul M
  rw [mul_zero] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  let q := C ε + B * (C (1/9) * X^2)^n
  have hq (x : ℝ) : q.eval x = ε + B.eval x * (1/9 * x^2)^n := by
    simp only [q,eval_add,eval_C,eval_mul,eval_pow,eval_X]
  refine ⟨p,q,fun x => ?_,?_⟩
  · rw [hq]
    by_cases hx : x ∈ Set.Icc (-3:ℝ) 3
    · exact (hp x hx).le.trans (le_add_of_nonneg_right (mul_nonneg (hBn _) (by positivity)))
    have h : 1 ≤ 1/9 * x^2 := by
      simp only [Set.mem_Icc,not_and_or,not_le] at hx
      rcases hx with h | h <;> nlinarith
    exact (hB x).trans ((le_mul_of_one_le_right (hBn _) (one_le_pow₀ h)).trans
      (le_add_of_nonneg_left hε.le))
  · apply Quantitative.integral_mul_semicircleDensity_le_of_le (by fun_prop)
    intro x hx
    rw [hq]
    have hx2 : x^2 ≤ 4 := by nlinarith [hx.1,hx.2]
    have hm : B.eval x ≤ M := (le_abs_self _).trans (hM x hx)
    have hh := mul_le_mul hm
      (pow_le_pow_left₀ (by positivity) (show 1/9*x^2 ≤ 4/9 by linarith) n)
      (by positivity) ((hBn _).trans hm)
    linarith

private theorem avg_raw_bound (f : ℝ → ℝ) (a : ℝ[X]) (ha : ∀ x, |f x| ≤ a.eval x)
    (z : Idx d → ℝ) :
    |average f (WithLp.toLp 2 z)| ≤ MvPolynomial.eval z (test a d) := by
  rw [test_eval, average, average, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => ha _)) (by positivity)

private theorem average_integrable (f : ℝ → ℝ) (a : ℝ[X]) (ha : ∀ x, |f x| ≤ a.eval x)
    (hm : Measurable (average (d := d) f)) :
    Integrable (average f) (stdGaussian (MatE d)) := by
  let μ := iidGaussian (Idx d) 1
  have hs : MeasurePreserving (WithLp.toLp 2) μ (stdGaussian (MatE d)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  apply (hs.integrable_comp hm.aestronglyMeasurable).mp
  exact (integrable_iid_polynomial_eval 1 (test a d)).mono'
    (hm.comp hs.measurable).aestronglyMeasurable (.of_forall (avg_raw_bound f a ha))

private theorem average_comparison (f : ℝ → ℝ) (p q : ℝ[X])
    (h : ∀ x, |p.eval x - f x| ≤ q.eval x)
    (hi : Integrable (average f) (stdGaussian (MatE d))) :
    |expect d (test p d) - ∫ g, average f g ∂stdGaussian (MatE d)| ≤ expect d (test q d) := by
  let μ := iidGaussian (Idx d) 1
  have hs : MeasurePreserving (WithLp.toLp 2) μ (stdGaussian (MatE d)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hj : Integrable (fun z : Idx d → ℝ => average f (WithLp.toLp 2 z)) μ :=
    (hs.integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [← hs.map_eq, integral_map hs.measurable.aemeasurable
    (by rw [hs.map_eq]; exact hi.aestronglyMeasurable)]
  change |(∫ z, MvPolynomial.eval z (test p d) ∂μ) - _| ≤
    ∫ z, MvPolynomial.eval z (test q d) ∂μ
  rw [← integral_sub (integrable_iid_polynomial_eval 1 (test p d)) hj,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_iid_polynomial_eval 1 (test q d))
    (.of_forall fun z => ?_)
  rw [test_eval, average, average, ← mul_sub, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
  exact avg_raw_bound (fun x => p.eval x - f x) q h z

/-- Extension of the expected moment limit to polynomially bounded
continuous functions whose empirical average is measurable. -/
theorem average_limit (f : ℝ → ℝ) (hf : Continuous f)
    (a : ℝ[X]) (ha : ∀ x, |f x| ≤ a.eval x)
    (hm : ∀ d, Measurable (average (d := d) f)) :
    Tendsto (fun d => ∫ g, average f g ∂stdGaussian (MatE d)) atTop
      (𝓝 (∫ x, f x * semicircleDensity x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 8 := by positivity
  obtain ⟨p,q,hpq,hq⟩ := polynomial_sandwich f hf a ha hδ
  have hp : |semicircleMean p - ∫ x, f x * semicircleDensity x| ≤ semicircleMean q := by
    rw [semicircleMean, ← integral_sub (integrable_mul_semicircleDensity (by fun_prop))
      (integrable_mul_semicircleDensity hf), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (integrable_mul_semicircleDensity (by fun_prop))
      (.of_forall fun x => ?_)
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (semicircleDensity_nonneg x)]
    exact mul_le_mul_of_nonneg_right (hpq x) (semicircleDensity_nonneg x)
  filter_upwards [Metric.tendsto_nhds.mp (test_limit p) _ hδ,
    Metric.tendsto_nhds.mp (test_limit q) _ hδ] with d hp' hq'
  simp only [Real.dist_eq] at hp' hq' ⊢
  have hu := average_comparison f p q hpq (average_integrable f a ha (hm d))
  rw [abs_sub_comm] at hu
  refine (abs_sub_le _ (expect d (test p d)) _).trans_lt ?_
  have hb := abs_sub_le (expect d (test p d)) (semicircleMean p)
    (∫ x, f x * semicircleDensity x)
  linarith [(abs_lt.mp hq').2]

/-! ## Approximation in mean square -/

private theorem positive_error_growth (p : ℝ[X]) (x : ℝ) :
    |(max x 0 - p.eval x)^2| ≤ (C 2 * (X^2 + p^2)).eval x := by
  rw [abs_of_nonneg (sq_nonneg _), eval_mul, eval_C, eval_add, eval_pow, eval_pow, eval_X]
  rcases le_total 0 x with hx|hx
  · rw [max_eq_left hx]
    nlinarith [sq_nonneg (x + p.eval x)]
  · rw [max_eq_right hx]
    nlinarith [sq_nonneg x, sq_nonneg (p.eval x)]

theorem positive_approximation_integrable (p : ℝ[X]) (d : ℕ) :
    Integrable (fun g : MatE d =>
      ‖(Real.sqrt 2 / Real.sqrt d) • goePositive d g - ofMat (aeval (normalized g) p)‖^2 / d)
      (stdGaussian (MatE d)) := by
  simp_rw [positive_error_eq]
  exact average_integrable _ _ (positive_error_growth p) (error_meas p)

/-- Mean squared approximation error per eigenvalue for every fixed polynomial. -/
theorem positive_approximation (p : ℝ[X]) :
    Tendsto (fun d => ∫ g : MatE d,
      ‖(Real.sqrt 2 / Real.sqrt d) • goePositive d g - ofMat (aeval (normalized g) p)‖^2 / d
        ∂stdGaussian (MatE d)) atTop (𝓝 (∫ x, (max x 0 - p.eval x)^2 * semicircleDensity x)) := by
  simp_rw [positive_error_eq]
  exact average_limit _ (by fun_prop) _ (positive_error_growth p) (fun _ => error_meas p)

end EllipsoidFitting.CriticalCLT.GOE
