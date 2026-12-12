import roadmap.ellipsoid_clt_score_field

/-!
# Smooth tests for the Gaussian interpolation

Convolution by a compactly supported probability density approximates
a Lipschitz test uniformly and preserves the Lipschitz constant.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Function
open scoped RealInnerProductSpace Topology NNReal
namespace EllipsoidFitting.CriticalCLT.Offset.Score
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Y : E → F} {φ : F → ℝ} {L : ℝ≥0}

theorem smooth (hφ : LipschitzWith L φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : F → ℝ, ContDiff ℝ 1 ψ ∧ LipschitzWith L ψ ∧
      ∀ y, dist (ψ y) (φ y) ≤ L*ε := by
  borelize F
  let μ : Measure F := Measure.addHaar
  let ρ : ContDiffBump (0 : F) := ⟨ε/2,ε,half_pos hε,half_lt_self hε⟩
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hi : LocallyIntegrable φ μ := hφ.continuous.locallyIntegrable
  refine ⟨convolution (ρ.normed μ) φ B μ,
    ρ.hasCompactSupport_normed.contDiff_convolution_left B ρ.contDiff_normed hi,
    LipschitzWith.of_dist_le_mul fun x y => ?_,fun y => ?_⟩
  · have he := (ρ.hasCompactSupport_normed (μ:=μ)).convolutionExists_left B ρ.continuous_normed hi
    rw [dist_eq_norm,convolution,convolution,← integral_sub (he x) (he y)]
    refine (norm_integral_le_of_norm_le ((ρ.integrable_normed (μ:=μ)).mul_const
      ((L:ℝ)*dist x y)) (.of_forall fun z => ?_)).trans_eq ?_
    · simp only [B,ContinuousLinearMap.lsmul_apply,smul_eq_mul,← mul_sub,norm_mul,
        Real.norm_of_nonneg (ρ.nonneg_normed z),← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left ((hφ.dist_le_mul _ _).trans_eq
        (by rw [dist_sub_right])) (ρ.nonneg_normed z)
    · rw [integral_mul_const,ρ.integral_normed,one_mul]
  · exact ρ.dist_normed_convolution_le hφ.continuous.aestronglyMeasurable
      fun x hx => (hφ.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left
        (Metric.mem_ball.mp hx).le L.coe_nonneg)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
theorem growth_bound (hY : HasTemperateGrowth Y) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖Y x‖ ≤ C*(1+‖x‖)^k ∧
      ‖fderiv ℝ Y x‖ ≤ C*(1+‖x‖)^k := by
  obtain ⟨k,C,hc,h⟩ := hY.norm_iteratedFDeriv_le_uniform 1
  exact ⟨k,C,hc,fun x => ⟨by simpa only [norm_iteratedFDeriv_zero] using h 0 (by decide) x,
    by simpa only [norm_iteratedFDeriv_one] using h 1 le_rfl x⟩⟩

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
theorem norm_growth (hφ : LipschitzWith L φ) (y : F) : ‖φ y‖ ≤ ‖φ 0‖ + L*‖y‖ := by
  have h := hφ.dist_le_mul y 0
  rw [dist_eq_norm,dist_zero_right] at h
  exact (norm_le_norm_sub_add _ _).trans (by linarith only [h])

omit [FiniteDimensional ℝ F] in
theorem integrable_growth (hY : HasTemperateGrowth Y) :
    Integrable Y (stdGaussian E) := by
  obtain ⟨k,C,_,h⟩ := growth_bound hY
  exact ((radius_int k).const_mul C).mono' hY.1.continuous.aestronglyMeasurable
    (.of_forall fun x => (h x).1)

omit [FiniteDimensional ℝ F] in
theorem lip_int (hφ : LipschitzWith L φ) (hY : HasTemperateGrowth Y) :
    Integrable (fun x => φ (Y x)) (stdGaussian E) :=
  ((integrable_const ‖φ 0‖).add ((integrable_growth hY).norm.const_mul (L:ℝ))).mono'
    (hφ.continuous.comp hY.1.continuous).aestronglyMeasurable (.of_forall fun x => norm_growth hφ (Y x))

omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ F] in
theorem compose_test (hφ : LipschitzWith L φ) (hc : ContDiff ℝ 1 φ) (hY : HasTemperateGrowth Y) :
    ∃ n C, Test (fun x => φ (Y x)) (fun x =>
      (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ φ (Y x)).comp (fderiv ℝ Y x))) n C := by
  obtain ⟨k,C,hC,h⟩ := growth_bound hY
  have hy := hY.1.continuous_fderiv (by simp)
  have hd := hc.continuous_fderiv (by simp)
  have hx := hY.1.continuous
  refine ⟨k,‖φ 0‖+L*C,hφ.continuous.comp hx,by fun_prop,by positivity,
    fun x => ?_,fun x => ?_,fun {γ w s} hγ => ?_⟩
  · refine (norm_growth hφ _).trans ?_
    rw [add_mul,mul_assoc]
    exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by simp)))
      (mul_le_mul_of_nonneg_left (h x).1 L.coe_nonneg)
  · rw [LinearIsometryEquiv.norm_map]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [add_mul,mul_assoc]
    exact (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hφ) (h x).2 (norm_nonneg _)
      L.coe_nonneg).trans (le_add_of_nonneg_left (by positivity))
  · rw [InnerProductSpace.toDual_symm_apply]
    exact ((hc.differentiable (by simp) _).hasFDerivAt.comp _
      (hY.1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s hγ

end EllipsoidFitting.CriticalCLT.Offset.Score
