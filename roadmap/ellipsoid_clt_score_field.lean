import roadmap.ellipsoid_clt_score_stein

/-!
# Cancellation of a quadratic Gaussian vector field

Apply linear and quadratic integration by parts to the same observable
times a quadratic and a linear factor respectively. Their left hand
sides agree pointwise, while the derivatives of the extra factors vanish
by orthogonality of the two coordinate blocks.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Function
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open GaussianPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f g : E → ℝ} {D G : E → E} {n m : ℕ} {C B : ℝ}

theorem Test.mul (hf : Test f D n C) (hg : Test g G m B) :
    Test (fun x => f x * g x) (fun x => f x • G x + g x • D x) (n+m) (2*C*B) := by
  have hc := hf.nonneg
  have hb := hg.nonneg
  refine ⟨hf.cont.mul hg.cont,(hf.cont.smul hg.grad).add (hg.cont.smul hf.grad),
    by positivity,fun x => ?_,fun x => ?_,fun {γ w s} h => ?_⟩
  · rw [norm_mul]
    refine (mul_le_mul (hf.bounded x) (hg.bounded x) (norm_nonneg _) (by positivity)).trans ?_
    rw [pow_add]
    linarith only [show 0 ≤ C*B*(1+‖x‖)^n*(1+‖x‖)^m by positivity]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    exact (add_le_add (mul_le_mul (hf.bounded x) (hg.growth x) (norm_nonneg _) (by positivity))
      (mul_le_mul (hg.bounded x) (hf.growth x) (norm_nonneg _) (by positivity))).trans_eq (by ring)
  · rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    convert (hf.chain h).mul (hg.chain h) using 1
    ring

theorem test_linear (b : E) : Test (fun x => ⟪b,x⟫) (fun _ => b) 1 ‖b‖ := by
  refine ⟨by fun_prop,by fun_prop,norm_nonneg _,fun x => ?_,fun x => ?_,fun {γ w s} h => ?_⟩
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [pow_one]; linarith) (norm_nonneg _))
  · rw [pow_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (by simp)
  · simpa using HasDerivAt.inner ℝ (hasDerivAt_const s b) h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {A : E →L[ℝ] E} {b : E}

omit [BorelSpace E] in
theorem test_quadratic (hA : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) :
    Test (fun x => ⟪A x,x⟫-quadMean A) (fun x => (2:ℝ) • A x) 2
      (2*‖A‖ + ‖quadMean A‖) := by
  refine ⟨by fun_prop,by fun_prop,by positivity,fun x => ?_,fun x => ?_,fun {γ w s} h => ?_⟩
  · refine (norm_sub_le _ _).trans ((add_le_add_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _))) _).trans ?_)
    have h1 : ‖A‖*‖x‖^2 ≤ ‖A‖*(1+‖x‖)^2 := by gcongr; linarith
    have h2 : ‖quadMean A‖ ≤ ‖quadMean A‖*(1+‖x‖)^2 :=
      le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by simp))
    linarith only [h1,h2,show 0 ≤ ‖A‖*(1+‖x‖)^2 by positivity]
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    refine (mul_le_mul_of_nonneg_left (A.le_opNorm x) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
      (by nlinarith [norm_nonneg x]) (norm_nonneg _) (by positivity)
  · have hd := (HasDerivAt.inner ℝ (clm_path A h) h).sub_const (quadMean A)
    rw [hA w,real_inner_comm (A (γ s)),← two_mul,← real_inner_smul_left] at hd
    exact hd

/-- A divergence-free vector field relative to standard Gaussian measure. -/
def field (A : E →L[ℝ] E) (b : E) (x : E) :=
  ⟪b,x⟫ • A x - (⟪A x,x⟫-quadMean A) • b

omit [BorelSpace E] in
theorem field_growth (A : E →L[ℝ] E) (b : E) : HasTemperateGrowth (field A b) := by
  have hq : HasTemperateGrowth (fun x => ⟪A x,x⟫) :=
    (innerSL ℝ).bilinear_hasTemperateGrowth A.hasTemperateGrowth HasTemperateGrowth.id'
  exact ((hasTemperateGrowth_inner_right b).smul A.hasTemperateGrowth).sub
    ((hq.sub (.const _)).smul (.const b))

theorem Test.contract {V : E → E} (hf : Test f D n C) (hV : HasTemperateGrowth V) :
    Integrable (fun x => ⟪D x,V x⟫) (stdGaussian E) := by
  obtain ⟨k,B,hB,hb⟩ := hV.norm_iteratedFDeriv_le_uniform 0
  have hc := hf.nonneg
  refine ((radius_int (n+k)).const_mul (C*B)).mono'
    (hf.grad.inner hV.1.continuous).aestronglyMeasurable (.of_forall fun x => ?_)
  have h := hb 0 le_rfl x
  rw [norm_iteratedFDeriv_zero] at h
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hf.growth x) h
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem Test.cancel (hf : Test f D n C) (hA : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (hb : A b = 0) : (∫ x, ⟪D x,field A b x⟫ ∂stdGaussian E) = 0 := by
  have he (x) : ⟪b,A x⟫ = 0 := by rw [← hA,hb,inner_zero_left]
  have he' (x) : ⟪A x,b⟫ = 0 := by rw [hA,hb,inner_zero_right]
  have h1 := quadratic_stein A (hf.mul (test_linear b))
  have h2 := linear_stein b (hf.mul (test_quadratic hA))
  simp only [inner_add_left,real_inner_smul_left,he,he',mul_zero,zero_add] at h1 h2
  have hq : HasTemperateGrowth (fun x => ⟪A x,x⟫) :=
    (innerSL ℝ).bilinear_hasTemperateGrowth A.hasTemperateGrowth HasTemperateGrowth.id'
  have hi := hf.contract ((hasTemperateGrowth_inner_right b).smul A.hasTemperateGrowth)
  have hj := hf.contract ((hq.sub (.const (quadMean A))).smul (.const b))
  change (∫ x, ⟪D x,⟪b,x⟫ • A x - (⟪A x,x⟫-quadMean A) • b⟫ ∂stdGaussian E) = 0
  simp only [inner_sub_right]
  change Integrable (fun x => ⟪D x,⟪b,x⟫ • A x⟫) (stdGaussian E) at hi
  change Integrable (fun x => ⟪D x,(⟪A x,x⟫-quadMean A) • b⟫) (stdGaussian E) at hj
  rw [integral_sub hi hj]
  simp only [real_inner_smul_right]
  rw [← h1,← h2,sub_eq_zero]
  exact integral_congr_ae (.of_forall fun x => by ring)
end EllipsoidFitting.CriticalCLT.Offset.Score
