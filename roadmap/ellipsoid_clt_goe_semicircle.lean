import roadmap.ellipsoid_clt_goe_moments
import roadmap.ellipsoid_clt_slope_concentration
import quantitative.activation

/-!
# The positive first moment and slope of the Gaussian orthogonal ensemble

Apply the finite-order moment limit to polynomial tests of the eigenvalues.
A global polynomial error bound extends this to twice the positive part,
which yields the positive trace and the mean-square limit of the slope.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Topology

namespace EllipsoidFitting.CriticalCLT
open TighterWindow
namespace GOE
open Graph.MPInsertion.GaussianIBP Graph.GaussianLinearHilbertMoment
open Graph.OriginalEstimatesProof

variable {d : ℕ}

/-- The normalized GOE matrix with limiting support [-2,2]. -/
def normalized (g : MatE d) : Mat d :=
  (Real.sqrt 2 / Real.sqrt d) • symPart (toMat g)

theorem eval_H (z : Idx d → ℝ) :
    evalPolyMatrix z (H d) = normalized (WithLp.toLp 2 z) := by
  ext i j
  simp only [evalPolyMatrix_apply, H, of_apply, map_mul, MvPolynomial.eval_C, map_add,
    MvPolynomial.eval_X, normalized, symPart, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, transpose_apply,
    coeff, toMat]
  ring

def average (f : ℝ → ℝ) (g : MatE d) :=
  (d:ℝ)⁻¹ * ∑ i, f (Real.sqrt 2 / Real.sqrt d *
    (symPart_isHermitian (toMat g)).eigenvalues i)

lemma eval_T (z : Idx d → ℝ) (n : ℕ) :
    MvPolynomial.eval z (T d n) = average (fun x => x ^ n) (WithLp.toLp 2 z) := by
  rw [T, map_mul, MvPolynomial.eval_C]
  have he : MvPolynomial.eval z (H d ^ n).trace = (normalized (WithLp.toLp 2 z) ^ n).trace := by
    rw [← eval_H, ← map_pow]
    simp only [Matrix.trace, Matrix.diag_apply, map_sum, evalPolyMatrix_apply]
  rw [he, normalized, _root_.smul_pow, Matrix.trace_smul, smul_eq_mul,
    trace_pow_eq_sum_eigenvalues (symPart_isHermitian _), average, Finset.mul_sum]
  simp only [mul_pow, Finset.mul_sum]

def test (p : ℝ[X]) (d : ℕ) : Poly d :=
  ∑ k ∈ Finset.range (p.natDegree + 1), MvPolynomial.C (p.coeff k) * T d k

theorem test_eval (p : ℝ[X]) (z : Idx d → ℝ) :
    MvPolynomial.eval z (test p d) = average (fun x => p.eval x) (WithLp.toLp 2 z) := by
  simp only [test, map_sum, map_mul, MvPolynomial.eval_C, eval_T, average, eval_eq_sum_range,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

def semicircleMean (p : ℝ[X]) := ∫ x, p.eval x * semicircleDensity x

theorem test_limit (p : ℝ[X]) :
    Tendsto (fun d => expect d (test p d)) atTop (𝓝 (semicircleMean p)) := by
  have he (x : ℝ) : p.eval x * semicircleDensity x =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (x ^ k * semicircleDensity x) := by
    rw [eval_eq_sum_range, Finset.sum_mul]
    simp only [mul_assoc]
  simp only [test,map_sum,expect_C_mul,semicircleMean,he]
  rw [integral_finsetSum _ (fun k _ => (integrable_mul_semicircleDensity
    (g := fun x : ℝ => x ^ k) (by fun_prop)).const_mul _)]
  simp only [integral_const_mul]
  exact tendsto_finsetSum _ fun k _ => (moment k).const_mul _

lemma average_outerF (g : MatE d) :
    average outerF g = 2 * Real.sqrt 2 * (traceSupport g / d) := by
  rw [average,traceSupport,positiveTrace_eq_eigenvalues (symPart_isHermitian _)]
  simp only [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (x : ℝ) : outerF (Real.sqrt 2 / Real.sqrt d * x) =
      (2 * (Real.sqrt 2 / Real.sqrt d)) * max x 0 := by
    rw [outerF, mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_assoc]
  rw [he]
  ring


/-! ## Extending the moment calculation to twice the positive part -/

lemma outerF_error (x y : ℝ) : |y - outerF x| ≤ y^2 + x^2 + 2 := by
  unfold outerF
  rw [abs_le]
  rcases le_total (2*x) 0 with h | h
  · rw [max_eq_right h]
    constructor <;> nlinarith [sq_nonneg (y+1),sq_nonneg (y-1),sq_nonneg x]
  · rw [max_eq_left h]
    constructor <;> nlinarith [sq_nonneg (y+1),sq_nonneg (y-1),
      sq_nonneg (x+1),sq_nonneg (x-1)]

/-- Multiply a polynomial growth bound by (x²/9)^N. This factor is at least
one outside the approximation interval, and small on the limiting support. -/
theorem outerF_polynomials {ε : ℝ} (he : 0 < ε) :
    ∃ p q : ℝ[X], (∀ x, |p.eval x - outerF x| ≤ q.eval x) ∧
      semicircleMean q ≤ 2 * ε := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-3) 3 outerF
    continuous_outerF.continuousOn ε he
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/9)
    (by norm_num)).const_mul ((4+ε)^2+6)
  rw [mul_zero] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds he)).exists
  let q := C ε + (p^2 + X^2 + C 2) * (C (1/9) * X^2)^n
  have hq (x : ℝ) : q.eval x = ε + ((p.eval x)^2 + x^2 + 2) * (1/9 * x^2)^n := by
    simp only [q,eval_add,eval_C,eval_mul,eval_pow,eval_X]
  refine ⟨p,q,fun x => ?_,?_⟩
  · rw [hq]
    by_cases hx : x ∈ Set.Icc (-3:ℝ) 3
    · exact (hp x hx).le.trans (le_add_of_nonneg_right (by positivity))
    have h : 1 ≤ 1/9 * x^2 := by
      simp only [Set.mem_Icc,not_and_or,not_le] at hx
      rcases hx with h | h <;> nlinarith
    exact (outerF_error _ _).trans ((le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ h)).trans (le_add_of_nonneg_left he.le))
  · apply Quantitative.integral_mul_semicircleDensity_le_of_le (by fun_prop)
    intro x hx
    rw [hq]
    have hp' := abs_lt.mp (hp x ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    have hf : outerF x ≤ 4 := max_le (by linarith [hx.2]) (by norm_num)
    have hl' : 0 ≤ outerF x := le_max_right _ _
    have ht : |p.eval x| ≤ 4+ε := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx2 : x^2 ≤ 4 := by nlinarith [hx.1,hx.2]
    have hs : (p.eval x)^2 + x^2 + 2 ≤ (4+ε)^2 + 6 := by
      nlinarith [sq_abs (p.eval x),pow_le_pow_left₀ (abs_nonneg _) ht 2]
    have hh := mul_le_mul hs
      (pow_le_pow_left₀ (by positivity) (show 1/9*x^2 ≤ 4/9 by linarith) n)
      (by positivity) (by positivity)
    linarith

lemma approximation_mean (p q : ℝ[X]) (h : ∀ x, |p.eval x - outerF x| ≤ q.eval x) :
    |semicircleMean p - 8/(3*Real.pi)| ≤ semicircleMean q := by
  rw [← integral_outerF,semicircleMean,← integral_sub
    (integrable_mul_semicircleDensity (by fun_prop))
    (integrable_mul_semicircleDensity continuous_outerF), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_mul_semicircleDensity (by fun_prop))
    (.of_forall fun x => ?_)
  rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (semicircleDensity_nonneg x)]
  exact mul_le_mul_of_nonneg_right (h x) (semicircleDensity_nonneg x)


lemma approximation_sample (p q : ℝ[X]) (h : ∀ x, |p.eval x - outerF x| ≤ q.eval x)
    (hd : 0 < d) :
    |expect d (test p d) - 2 * Real.sqrt 2 * meanPositiveTrace d| ≤ expect d (test q d) := by
  let μ := iidGaussian (Idx d) 1
  have hi := integrable_of_lipschitz (traceSupport_lipschitz hd)
  have hs : MeasurePreserving (WithLp.toLp 2) μ (stdGaussian (MatE d)) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have ht : Integrable (fun z : Idx d → ℝ => traceSupport (WithLp.toLp 2 z)) μ :=
    (hs.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hv : Integrable (fun z : Idx d → ℝ => average outerF (WithLp.toLp 2 z)) μ := by
    simp only [average_outerF]
    exact (ht.div_const d).const_mul _
  have hm : 2 * Real.sqrt 2 * meanPositiveTrace d =
      ∫ z : Idx d → ℝ, average outerF (WithLp.toLp 2 z) ∂μ := by
    simp only [meanPositiveTrace,average_outerF,integral_const_mul,integral_div]
    rw [← hs.map_eq,integral_map hs.measurable.aemeasurable
      (by rw [hs.map_eq]; exact hi.aestronglyMeasurable)]
  rw [hm]
  change |(∫ z, MvPolynomial.eval z (test p d) ∂μ) - _| ≤
    ∫ z, MvPolynomial.eval z (test q d) ∂μ
  rw [← integral_sub (integrable_iid_polynomial_eval 1 (test p d)) hv,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_iid_polynomial_eval 1 (test q d))
    (.of_forall fun z => ?_)
  rw [test_eval,test_eval,average,average,average,← mul_sub,← Finset.sum_sub_distrib,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => h _)) (by positivity)

/-- Convergence of the expected empirical mean of twice the positive part. -/
theorem outerF_limit :
    Tendsto (fun d => 2 * Real.sqrt 2 * meanPositiveTrace d) atTop (𝓝 (8/(3*Real.pi))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 8 := by positivity
  obtain ⟨p,q,hpq,hq⟩ := outerF_polynomials hδ
  have hp := approximation_mean p q hpq
  filter_upwards [eventually_gt_atTop (0:ℕ),Metric.tendsto_nhds.mp (test_limit p) _ hδ,
    Metric.tendsto_nhds.mp (test_limit q) _ hδ] with d hd hp' hq'
  simp only [Real.dist_eq] at hp' hq' ⊢
  have hu := approximation_sample p q hpq hd
  rw [abs_sub_comm] at hu
  refine (abs_sub_le _ (expect d (test p d)) _).trans_lt ?_
  have hb := abs_sub_le (expect d (test p d)) (semicircleMean p) (8/(3*Real.pi))
  linarith [(abs_lt.mp hq').2]

end GOE

/-- Expected positive trace of the unnormalized GOE at the d√d scale. -/
theorem meanPositiveTrace_tendsto :
    Tendsto meanPositiveTrace atTop (𝓝 (2 * Real.sqrt 2 / (3 * Real.pi))) := by
  have h := GOE.outerF_limit.div_const (2 * Real.sqrt 2)
  have he : 8 / (3 * Real.pi) / (2 * Real.sqrt 2) = 2 * Real.sqrt 2 / (3 * Real.pi) := by
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  simpa only [he, mul_div_cancel_left₀ _ (by positivity : 2 * Real.sqrt 2 ≠ 0)] using h

/-- The GOE projection slope converges in mean square to −κ. -/
theorem semicircle_projectionSlope_proved :
    Tendsto (fun d : ℕ => ∫ z : RowNoise d,
      (projectionSlope (haarMatrix z)/(d:ℝ)^2 + kappa)^2 ∂rowNoiseLaw d) atTop (𝓝 0) :=
  semicircle_projectionSlope_of_mean meanPositiveTrace_tendsto

end EllipsoidFitting.CriticalCLT
