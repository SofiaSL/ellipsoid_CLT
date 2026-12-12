import roadmap.ellipsoid_clt_support_alignment
import graph.gaussian.centered_quadratic_moment
import tighter.features_regularity
import tighter.quadratic_form_matrix

/-!
# The signed third moment of the final block residual

The centered quadratic measurement in an independent row has unit variance.
Only diagonal contributions survive in its third moment. The operator norm cap
therefore makes this signed moment small even though absolute moments stay large.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Matrix
namespace EllipsoidFitting.CriticalCLT.SupportAlignment
open TighterWindow Graph.GaussianQuadratic

variable {d : ℕ}

private lemma cube_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    (h : IndepFun X Y μ) (hx : Measurable X) (hy : Measurable Y)
    (hi : ∀ j ≤ 4, Integrable (fun w => X w ^ j) μ)
    (hj : ∀ j ≤ 4, Integrable (fun w => Y w ^ j) μ)
    (hx0 : ∫ w, X w ∂μ = 0) (hy0 : ∫ w, Y w ∂μ = 0) :
    (∫ w, (X w + Y w)^3 ∂μ) = (∫ w, X w^3 ∂μ) + ∫ w, Y w^3 ∂μ := by
  have iX : Integrable X μ := by simpa using hi 1 (by decide)
  have iY : Integrable Y μ := by simpa using hj 1 (by decide)
  have h1 : IndepFun (fun w => X w^2) Y μ := h.comp (measurable_id.pow_const 2) measurable_id
  have h2 : IndepFun X (fun w => Y w^2) μ := h.comp measurable_id (measurable_id.pow_const 2)
  have i1 : Integrable (fun w => X w^2 * Y w) μ := h1.integrable_mul (hi 2 (by decide)) iY
  have i2 : Integrable (fun w => X w * Y w^2) μ := h2.integrable_mul iX (hj 2 (by decide))
  have he (x y : ℝ) : (x+y)^3 = (x^3+y^3) + 3 * (x^2*y + x*y^2) := by ring
  simp_rw [he]
  rw [integral_add ((hi 3 (by decide)).fun_add (hj 3 (by decide)))
      ((i1.fun_add i2).const_mul 3),
    integral_add (hi 3 (by decide)) (hj 3 (by decide)), integral_const_mul,
    integral_add i1 i2,
    h1.integral_fun_mul_eq_mul_integral (hx.pow_const _).aestronglyMeasurable hy.aestronglyMeasurable,
    h2.integral_fun_mul_eq_mul_integral hx.aestronglyMeasurable (hy.pow_const _).aestronglyMeasurable,
    hx0, hy0]
  ring

private lemma cube_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (h : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hi : ∀ i, ∀ j ≤ 4, Integrable (fun w => X i w ^ j) μ)
    (hz : ∀ i, ∫ w, X i w ∂μ = 0) (s : Finset ι) :
    (∀ j ≤ 4, Integrable (fun w => (∑ i ∈ s, X i w)^j) μ) ∧
    (∫ w, (∑ i ∈ s, X i w)^3 ∂μ) = ∑ i ∈ s, ∫ w, X i w ^ 3 ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hni ih =>
    have ht : IndepFun (X i) (fun w => ∑ j ∈ s, X j w) μ := by
      convert (h.indepFun_finsetSum_of_notMem hm hni).symm using 1
      funext w; simp [Finset.sum_apply]
    have hs : ∫ w, ∑ j ∈ s, X j w ∂μ = 0 := by
      rw [integral_finsetSum _ (fun j _ => by simpa using hi j 1 (by decide))]
      simp [hz]
    simp only [sum_insert hni]
    refine ⟨fun j hj => integrable_pow_add_of_indep ht (hi i) ih.1 hj, ?_⟩
    rw [cube_add ht (hm i) (Finset.measurable_sum _ (fun j _ => hm j)) (hi i) ih.1 (hz i) hs, ih.2]

private lemma weighted_cube (lam : Fin d → ℝ) :
    (∫ g, (∑ i, lam i * (g i ^ 2 - 1))^3 ∂stdGaussianPi d) = 8 * ∑ i, lam i^3 := by
  let X := fun i (g : Fin d → ℝ) => lam i * (g i ^ 2 - 1)
  have hi : iIndepFun X (stdGaussianPi d) := iIndepFun_pi
    (μ := fun _ : Fin d => gaussianReal 0 1)
    (X := fun i (t : ℝ) => lam i * (t ^ 2 - 1)) (by intros; fun_prop)
  have hp (i : Fin d) : MeasurePreserving (Function.eval i) (stdGaussianPi d) (gaussianReal 0 1) :=
    measurePreserving_eval _ i
  have hj (i : Fin d) (j : ℕ) : Integrable (fun g => (X i g)^j) (stdGaussianPi d) := by
    simp_rw [X, mul_pow]
    exact ((hp i).integrable_comp_of_integrable (integrable_sqsub_pow j)).const_mul _
  have hm (i : Fin d) (j : ℕ) : (∫ g, X i g ^ j ∂stdGaussianPi d) =
      lam i^j * ∫ t, (t^2-1)^j ∂gaussianReal 0 1 := by
    simp_rw [X, mul_pow]
    rw [integral_const_mul, ← (hp i).map_eq, integral_map (hp i).measurable.aemeasurable (by fun_prop)]
  have hz (i : Fin d) : ∫ g, X i g ∂stdGaussianPi d = 0 := by
    simpa [integral_sqsub_one] using hm i 1
  have h3 : (∫ t, (t ^ 2 - 1)^3 ∂gaussianReal 0 1) = 8 := by
    rw [integral_sqsub_pow]
    simp [sum_range_succ, prod_range_succ, Nat.choose]
    norm_num
  refine (cube_sum hi (fun i => by unfold X; fun_prop) (fun i j _ => hj i j) hz univ).2.trans ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [hm, h3, mul_comm]

theorem quadratic_cube {A : Mat d} (hA : A.IsHermitian) :
    (∫ g, (g ⬝ᵥ (A *ᵥ g) - A.trace)^3 ∂standardPointLaw d) =
      8 * ∑ i, hA.eigenvalues i ^ 3 := by
  let O := (eigU hA)ᵀ
  have hO : Oᵀ * O = 1 := by rw [show O = _ from rfl, transpose_transpose]; exact eigU_mul_transpose hA
  have he (g : Fin d → ℝ) : g ⬝ᵥ (A *ᵥ g) - A.trace =
      ∑ i, hA.eigenvalues i * ((O *ᵥ g) i ^ 2 - 1) := by
    conv_lhs => rw [eq_specMat_eigenvalues hA]
    rw [quadForm_specMat, trace_specMat, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold O; ring
  have hm : Measurable fun g : Fin d → ℝ => O *ᵥ g :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have h := weighted_cube hA.eigenvalues
  rw [← stdGaussianPi_map_mulVec O hO, integral_map hm.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)] at h
  simp_rw [he]
  exact h

/-- The reference test matrix in the cap has unit Frobenius norm. -/
structure UnitCap (A : Mat d) : Prop where
  psd : A.PosSemidef
  cap : (((10:ℝ) * A.trace) • (1 : Mat d) - (d:ℝ) • A).PosSemidef
  unit : frobInner A A = 1

def residual (A : Mat d) (g : Fin d → ℝ) := (g ⬝ᵥ (A *ᵥ g) - A.trace) / √2

variable {A : Mat d}

theorem UnitCap.trace (h : UnitCap A) : |A.trace| ≤ √d := by
  have ht := trace_sq_le_frob A
  rw [h.unit, mul_one] at ht
  exact Real.le_sqrt_of_sq_le (by rwa [sq_abs])

theorem UnitCap.spectrum (h : UnitCap A) (hd : 0 < d) (i : Fin d) :
    |h.psd.1.eigenvalues i| ≤ 10 / √d := by
  let v : Fin d → ℝ := ⇑(h.psd.1.eigenvectorBasis i)
  have hv : v ⬝ᵥ v = 1 := by simp [v, eigenvectorBasis_dot]
  have hv' := h.cap.dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hv, mul_one] at hv'
  rw [qf_eigenvalue_eq_quad h.psd.1 i, abs_of_nonneg
    (by simpa [v] using h.psd.dotProduct_mulVec_nonneg v)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < d)
  calc
    _ ≤ 10 * A.trace := sub_nonneg.mp hv'
    _ ≤ 10 * √d := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h.trace) (by norm_num)
    _ = _ := by field_simp; rw [sq_sqrt (by positivity)]

theorem residual_int (A : Mat d) (j : ℕ) :
    Integrable (fun g => residual A g ^ j) (standardPointLaw d) := by
  simp_rw [residual, div_pow]
  exact (integrable_centeredQuadratic_pow A j).div_const _

theorem UnitCap.variance (h : UnitCap A) :
    (∫ g, residual A g ^ 2 ∂standardPointLaw d) = 1 := by
  simp_rw [residual, div_pow]
  have h₁ : ∑ i, ∑ j, A i j ^ 2 = 1 := by
    simpa only [frobInner_eq_sum, sq] using h.unit
  change (∫ g, (g ⬝ᵥ (A *ᵥ g) - A.trace)^2 / √2 ^ 2 ∂stdGaussianPi d) = 1
  rw [integral_div, (quadForm_centered_moments h.psd.1).2, h₁, sq_sqrt (by norm_num)]
  norm_num

/-- A signed third moment, with an explicit dimension gain.
Paper: Completing a narrow pilot cone, Section 5, before equation (10). -/
theorem UnitCap.third (h : UnitCap A) (hd : 0 < d) :
    |∫ g, residual A g ^ 3 ∂standardPointLaw d| ≤ 80 / √d := by
  have hs : ∑ i, h.psd.1.eigenvalues i ^ 2 = 1 :=
    (frobInner_self_eq_sum_eigenvalues_sq h.psd.1).symm.trans h.unit
  have hu : |∑ i, h.psd.1.eigenvalues i ^ 3| ≤ 10/√d := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i, h.psd.1.eigenvalues i ^ 2 * (10/√d) := by
        refine sum_le_sum fun i _ => ?_
        rw [pow_succ, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (h.spectrum hd i) (sq_nonneg _)
      _ = _ := by rw [← sum_mul,hs,one_mul]
  simp_rw [residual, div_pow]
  rw [integral_div, quadratic_cube h.psd.1, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)< 8)]
  rw [abs_of_pos (by positivity : (0:ℝ) < √2 ^ 3)]
  apply le_trans (div_le_self (by positivity) (one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num))))
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 8)).trans (by rw [← mul_div_assoc]; norm_num)

theorem UnitCap.even (h : UnitCap A) (q : ℕ) :
    (∫ g, residual A g ^ (2*q) ∂standardPointLaw d) ≤ (4*(q:ℝ))^(2*q) := by
  have hS : A.IsSymm := by
    have ha := h.psd.1
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at ha
  have hb := integral_abs_centeredQuadratic_pow_even_le A hS q
  simp only [h.unit, one_pow, mul_one, pow_abs_two_mul] at hb
  simp_rw [residual, div_pow]
  rw [integral_div]
  exact (div_le_self (integral_nonneg (fun g => Even.pow_nonneg (even_two_mul q) _))
    (one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num)))).trans hb

theorem UnitCap.tail (h : UnitCap A) (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t)
    (hu : 20*t ≤ √d) :
    (standardPointLaw d).real {g | 3*t ≤ |residual A g|} ≤ 2 * exp (-(t^2)) := by
  have hf : ∑ i, h.psd.1.eigenvalues i ^ 2 ≤ (1:ℝ)^2 := by
    rw [← frobInner_self_eq_sum_eigenvalues_sq, h.unit, one_pow]
  have hb := quadForm_two_sided h.psd.1 zero_lt_one (by positivity : (0:ℝ) < 10/√d)
    hf (h.spectrum hd) (sq_nonneg t)
  refine le_trans (measureReal_mono ?_) hb
  intro g hg
  simp only [Set.mem_ofPred_eq, residual, abs_div, abs_of_pos (show (0:ℝ) < √2 by positivity)] at hg
  simp only [Set.mem_ofPred_eq, Real.sqrt_sq ht]
  have he : 2 * (10 / √d) * t ^ 2 ≤ t := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hu ht]
  apply le_trans _ (hg.trans (div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))))
  linarith

end EllipsoidFitting.CriticalCLT.SupportAlignment
