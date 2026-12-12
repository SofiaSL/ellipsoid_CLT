import roadmap.ellipsoid_clt_goe_resolvent

/-!
# Gaussian contraction of the GOE resolvent

Integration by parts on the independent coordinates of the unsymmetrized
Gaussian probe gives a scalar equation for the trace of its resolvent.
The diagonal correction is retained exactly.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.GOE.Resolvent
open TighterWindow

variable {d : ℕ} {t : ℝ}

private def E (i j : Fin d) : Mat d := Matrix.single i j 1

private lemma coord (A : Mat d) (i j : Fin d) : frobInner (E i j) A = A i j := by
  simp [frobInner,E,Matrix.trace_single_mul]

private lemma elem (A : Mat d) (i j k l : Fin d) :
    (A * E i j * A) k l = A k i * A j l := by
  simp [Matrix.mul_apply,E,Matrix.single,ite_and]

private lemma coordinate_score (A : Mat d) (i j : Fin d) :
    frobInner (E i j) (A * normalized (ofMat (E i j)) * A) =
      scale d/2 * (A i i * A j j + (A i j)^2) := by
  have he : (E i j)ᵀ = E j i := by simp [E]
  rw [coord,normalized,toMat_ofMat,symPart,he]
  simp only [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,Matrix.smul_apply,Matrix.add_apply,
    smul_eq_mul,elem,scale]
  ring

private def P (t : ℝ) (A : Mat d) (g : MatE d) := frobInner A (V t g) * ⟪ofMat A,g⟫
private def Q (t : ℝ) (A : Mat d) (g : MatE d) := ⟪grad t A g,ofMat A⟫

private lemma P_sum (ht : 0 < t) (g : MatE d) :
    scale d * (∑ i, ∑ j, P t (E i j) g) = d - t*(U t g).trace := by
  have hi (i j : Fin d) : ⟪ofMat (E i j),g⟫ = toMat g i j := by
    rw [real_inner_comm,inner_ofMat,frobInner_comm,coord]
  simp only [P,coord,hi]
  rw [← frobInner_eq_sum,frobInner_comm,← frobInner_symPart _ (show (V t g).IsSymm from V_sym g t),
    ← frobInner_smul_left]
  change frobInner (normalized g) (V t g) = _
  rw [frobInner,normalized_sym,HV g ht,trace_sub,trace_smul,smul_eq_mul,
    Matrix.trace_one,Fintype.card_fin]

private lemma matrix_sum (A : Mat d) :
    (∑ i, ∑ j, (A i i*A j j + (A i j)^2)) = A.trace^2 + ‖ofMat A‖^2 := by
  rw [norm_sq_ofMat,frobInner_eq_sum,Matrix.trace,sq,Finset.sum_mul]
  simp only [Finset.sum_add_distrib,Finset.mul_sum,Matrix.diag_apply,sq]

private lemma Q_sum (g : MatE d) :
    (∑ i, ∑ j, Q t (E i j) g) =
      scale d/2 * (((U t g).trace^2 + ‖ofMat (U t g)‖^2) -
        ((V t g).trace^2 + ‖ofMat (V t g)‖^2)) := by
  simp only [Q,grad_inner,variation,frobInner_sub_right,coordinate_score,
    Finset.sum_sub_distrib,← Finset.mul_sum,matrix_sum,mul_sub]

private lemma stein_data (ht : 0 < t) (A : Mat d) :
    Integrable (P t A) (stdGaussian (MatE d)) ∧
    Integrable (Q t A) (stdGaussian (MatE d)) ∧
    (∫ g, P t A g ∂stdGaussian (MatE d)) = ∫ g, Q t A g ∂stdGaussian (MatE d) := by
  obtain ⟨C,h⟩ := grad_test ht A
  have hc := h.cont
  have hg := h.grad
  have hi := (IsGaussian.memLp_id (stdGaussian (MatE d)) 1 (by norm_num)).integrable
    (by norm_num)
  have hr : Integrable (fun g : MatE d => 1+‖g‖) (stdGaussian (MatE d)) :=
    (integrable_const _).add hi.norm
  refine ⟨?_,?_,Offset.linear_stein _ h⟩
  · refine (hi.norm.const_mul ‖ofMat A‖ |>.const_mul C).mono' (by unfold P; fun_prop) ?_
    exact .of_forall fun g => by
      rw [P,norm_mul,Real.norm_eq_abs (⟪ofMat A,g⟫)]
      exact mul_le_mul (h.bounded g) (abs_real_inner_le_norm _ _) (abs_nonneg _) h.nonneg
  · refine ((hr.const_mul C).mul_const ‖ofMat A‖).mono' (by unfold Q; fun_prop) ?_
    exact .of_forall fun g => by
      rw [Q,Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (h.growth g) (norm_nonneg _))

private theorem summed_stein (ht : 0 < t) (hd : 0 < d) :
    (∫ g : MatE d, (d:ℝ) - t*(U t g).trace ∂stdGaussian (MatE d)) =
      (d:ℝ)⁻¹ * ∫ g : MatE d, ((U t g).trace^2 + ‖ofMat (U t g)‖^2) -
        ((V t g).trace^2 + ‖ofMat (V t g)‖^2) ∂stdGaussian (MatE d) := by
  let μ := stdGaussian (MatE d)
  have h : (∫ g, ∑ i, ∑ j, P t (E i j) g ∂μ) =
      ∫ g, ∑ i, ∑ j, Q t (E i j) g ∂μ := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      (stein_data ht (E i j)).1)),integral_finsetSum _ (fun i _ =>
        integrable_finsetSum _ (fun j _ => (stein_data ht (E i j)).2.1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => (stein_data ht (E i j)).1),
      integral_finsetSum _ (fun j _ => (stein_data ht (E i j)).2.1)]
    exact Finset.sum_congr rfl fun j _ => (stein_data ht _).2.2
  have hs : scale d * (scale d / 2) = (d:ℝ)⁻¹ := by
    unfold scale
    field_simp
    rw [Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
    ring
  simp_rw [← P_sum ht]
  rw [integral_const_mul,h]
  simp_rw [Q_sum]
  rw [integral_const_mul,← mul_assoc,hs]

/-! ## Integrability of trace terms -/

theorem trace_bound {A : Mat d} (_ht : 0 < t) (h : ‖ofMat A‖ ≤ √d/t) :
    |A.trace| ≤ (d:ℝ)/t := by
  have he : A.trace = ⟪ofMat 1,ofMat A⟫ := by
    rw [inner_ofMat,toMat_ofMat,frobInner_one_left]
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [Spectral.identity_norm]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [← mul_div_assoc,Real.mul_self_sqrt (by positivity)]

theorem trace_data {A : MatE d → Mat d} (ht : 0 < t)
    (hc : Continuous A) (hb : ∀ g, ‖ofMat (A g)‖ ≤ √d/t) :
    Integrable (fun g => (A g).trace) (stdGaussian (MatE d)) ∧
    Integrable (fun g => (A g).trace^2) (stdGaussian (MatE d)) ∧
    Integrable (fun g => ‖ofMat (A g)‖^2) (stdGaussian (MatE d)) := by
  refine ⟨Integrable.of_bound (by apply Continuous.aestronglyMeasurable; unfold Matrix.trace; fun_prop) (d/t) (.of_forall fun g => ?_),
    Integrable.of_bound (by apply Continuous.aestronglyMeasurable; unfold Matrix.trace; fun_prop) ((d/t)^2) (.of_forall fun g => ?_),
    Integrable.of_bound (by apply Continuous.aestronglyMeasurable; unfold ofMat; fun_prop) ((√d/t)^2) (.of_forall fun g => ?_)⟩
  · rw [Real.norm_eq_abs]
    exact trace_bound ht (hb g)
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((trace_bound ht (hb g)).trans (le_abs_self _))
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb g) 2

def traceMean (d : ℕ) (t : ℝ) := (∫ g : MatE d, (U t g).trace ∂stdGaussian (MatE d)) / d

theorem traceMean_nonneg (d : ℕ) (ht : 0 < t) : 0 ≤ traceMean d t := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  refine integral_nonneg fun g => ?_
  rw [U,trace_specMat]
  exact Finset.sum_nonneg fun i _ => by simp only [Function.comp_apply,u]; positivity

theorem trace_V_mean (d : ℕ) (ht : 0 < t) :
    (∫ g : MatE d, (V t g).trace ∂stdGaussian (MatE d)) = 0 := by
  have hn : MeasurePreserving (fun g : MatE d => -g) (stdGaussian (MatE d))
      (stdGaussian (MatE d)) := ⟨measurable_neg,stdGaussian_map_neg⟩
  have h := integral_map hn.measurable.aemeasurable (f := fun g : MatE d => (V t g).trace)
    (by rw [hn.map_eq]; exact (trace_data ht (V_cont ht) (fun g => V_bound g ht)).1.aestronglyMeasurable)
  rw [hn.map_eq] at h
  simp only [V_neg ht,Matrix.trace_neg,integral_neg] at h
  linarith

/-! ## Variance bound by Gaussian concentration -/

private lemma lip_tail {f : MatE d → ℝ} (hf : LipschitzWith 1 f) {r : ℝ} (hr : 0 < r) :
    (stdGaussian (MatE d)).real {g | r ≤ (f g - ∫ x, f x ∂stdGaussian (MatE d))^2} ≤
      2 * exp (-(1/5)*r) := by
  have h := concentration_matE hf (Real.sqrt_nonneg r)
  have he : stdGaussian (MatE d) {g | √r ≤ |f g - ∫ x, f x ∂stdGaussian (MatE d)|} ≤
      ENNReal.ofReal (2 * exp (-(1/5)*r)) := by
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    rw [Real.exp_le_exp,one_pow,mul_one,Real.sq_sqrt hr.le,← neg_div,
      div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left pi_sq_lt_ten.le hr.le]
  refine (measureReal_mono (s₂ := {g | √r ≤ |f g - ∫ x, f x ∂stdGaussian (MatE d)|})
    ?_ (measure_ne_top _ _)).trans ?_
  · intro g hg
    simpa only [Real.sqrt_sq_eq_abs,Set.mem_ofPred_eq] using Real.sqrt_le_sqrt
      (show r ≤ (f g - ∫ x, f x ∂stdGaussian (MatE d))^2 from hg)
  · simpa only [Measure.real,ENNReal.toReal_ofReal
      (by positivity : 0 ≤ 2 * exp (-(1/5)*r))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top he

private lemma lip_variance {f : MatE d → ℝ} (hf : LipschitzWith 1 f)
    (hi : Integrable (fun g => (f g - ∫ x, f x ∂stdGaussian (MatE d))^2)
      (stdGaussian (MatE d))) :
    (∫ g, (f g - ∫ x, f x ∂stdGaussian (MatE d))^2 ∂stdGaussian (MatE d)) ≤ 10 := by
  let F (r : ℝ) := (stdGaussian (MatE d)).real {g | r ≤ (f g - ∫ x, f x ∂stdGaussian (MatE d))^2}
  have hm : Measurable F := Antitone.measurable fun _ _ h =>
    measureReal_mono (fun _ hx => h.trans hx) (measure_ne_top _ _)
  have he : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), F r ≤ 2 * exp (-(1/5)*r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using lip_tail hf hr
  have hg := (integrableOn_exp_mul_Ioi (by norm_num : -(1/5:ℝ) < 0) 0).const_mul (2:ℝ)
  have hF := hg.mono_nonneg hm.aestronglyMeasurable (.of_forall fun _ => measureReal_nonneg) he
  rw [hi.integral_eq_integral_meas_le (.of_forall fun _ => sq_nonneg _)]
  refine (integral_mono_ae hF hg he).trans_eq ?_
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : -(1/5:ℝ) < 0)]
  norm_num

theorem variance {f : MatE d → ℝ} {C : ℝ} (hC : 0 < C)
    (h : ∀ g k, |f g - f k| ≤ C*‖g-k‖)
    (hi : Integrable f (stdGaussian (MatE d)))
    (h2 : Integrable (fun g => f g ^ 2) (stdGaussian (MatE d))) :
    |(∫ g, f g ^ 2 ∂stdGaussian (MatE d)) - (∫ g, f g ∂stdGaussian (MatE d))^2| ≤ 10*C^2 := by
  let μ := stdGaussian (MatE d)
  let F (g : MatE d) := f g / C
  let a := ∫ g, f g ∂μ
  have hF : LipschitzWith 1 F := by
    refine LipschitzWith.of_dist_le_mul fun g k => ?_
    unfold F
    rw [Real.dist_eq,dist_eq_norm,← sub_div,abs_div,abs_of_pos hC,
      NNReal.coe_one,one_mul,div_le_iff₀ hC,mul_comm]
    exact h g k
  have he (g) : (F g - ∫ x, F x ∂μ)^2 = ((f g)^2 - (2*a)*f g + a^2) / C^2 := by
    unfold F
    rw [integral_div,← sub_div,div_pow]
    congr 1
    unfold a; ring
  have hJ : Integrable (fun g => (F g - ∫ x, F x ∂μ)^2) μ := by
    simp_rw [he]
    exact ((h2.sub (hi.const_mul _)).add (integrable_const _)).div_const _
  have hp : 0 ≤ ∫ g, (F g - ∫ x, F x ∂μ)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hu : |∫ g, (F g - ∫ x, F x ∂μ)^2 ∂μ| ≤ 10 := by
    rw [abs_of_nonneg hp]
    exact lip_variance hF hJ
  simp_rw [he] at hu
  have hii : Integrable (fun g => (f g)^2 - (2*a)*f g) μ := h2.sub (hi.const_mul _) 
  rw [integral_div,integral_add hii (integrable_const _),
    integral_sub h2 (hi.const_mul _),integral_const_mul,integral_const,probReal_univ,
    one_smul,abs_div,abs_of_nonneg (sq_nonneg C),div_le_iff₀ (by positivity)] at hu
  change |(∫ g, f g ^ 2 ∂μ) - a^2| ≤ _
  rw [show (∫ g, f g ^ 2 ∂μ) - a^2 = (∫ g, f g ^ 2 ∂μ) - 2*a*a + a^2 by ring]
  exact hu

private theorem trace_fluctuation (hd : 0 < d) (ht : 0 < t)
    {A : MatE d → Mat d} (hc : Continuous A) (hb : ∀ g, ‖ofMat (A g)‖ ≤ √d/t)
    (hl : ∀ g h, |(A g).trace-(A h).trace| ≤ frobConst d t * ‖g-h‖) :
    |(∫ g, (A g).trace^2 + ‖ofMat (A g)‖^2 ∂stdGaussian (MatE d)) -
      (∫ g, (A g).trace ∂stdGaussian (MatE d))^2| ≤ (d:ℝ)*(1/t^2+80/t^4) := by
  obtain ⟨hi,h2,h3⟩ := trace_data ht hc hb
  have hpos : 0 < frobConst d t := by unfold frobConst scale; positivity
  have hv := variance hpos hl hi h2
  have hsq : (frobConst d t)^2 = 8*d/t^4 := by
    unfold frobConst scale
    field_simp
    rw [Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
    ring
  rw [hsq] at hv
  have hu : (∫ g, ‖ofMat (A g)‖^2 ∂stdGaussian (MatE d)) ≤ d/t^2 := by
    refine (integral_mono h3 (integrable_const ((√d/t)^2)) (fun g =>
      pow_le_pow_left₀ (norm_nonneg _) (hb g) 2)).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul,div_pow,Real.sq_sqrt (by positivity)]
  have hn : 0 ≤ (∫ g, ‖ofMat (A g)‖^2 ∂stdGaussian (MatE d)) :=
    integral_nonneg fun _ => sq_nonneg _
  rw [integral_add h2 h3,abs_le]
  rw [abs_le] at hv
  simp only [div_eq_mul_inv] at hv hu ⊢
  have hp : 0 ≤ (d:ℝ) * (t^2)⁻¹ := by positivity
  constructor <;> linarith only [hv,hn,hu,hp]

private lemma quadratic_error {x a b n e : ℝ} (hn : 0 < n)
    (h : n-t*x = n⁻¹*(a-b)) (ha : |a-x^2| ≤ n*e) (hb : |b| ≤ n*e) :
    |(x/n)^2+t*(x/n)-1| ≤ 2*e/n := by
  have he : n*(n-t*x) = a-b := by rw [h,← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]
  have heq : (x/n)^2+t*(x/n)-1 = (b-(a-x^2))/n^2 := by
    field_simp
    linarith only [he]
  rw [heq,abs_div,abs_of_nonneg (sq_nonneg n)]
  refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hb ha))
    (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

theorem trace_residual (hd : 0 < d) (ht : 0 < t) :
    |(traceMean d t)^2 + t*traceMean d t - 1| ≤ 2*(1/t^2+80/t^4)/d := by
  have hu := trace_fluctuation hd ht (U_cont ht) (fun g => U_bound g ht) (U_trace_distance ht)
  have hv := trace_fluctuation hd ht (V_cont ht) (fun g => V_bound g ht) (V_trace_distance ht)
  rw [trace_V_mean d ht,zero_pow (by decide),sub_zero] at hv
  have h := summed_stein ht hd
  obtain ⟨h1,h2,h3⟩ := trace_data (d := d) ht (U_cont ht) (fun g => U_bound g ht)
  obtain ⟨_,h4,h5⟩ := trace_data (d := d) ht (V_cont ht) (fun g => V_bound g ht)
  have hi : Integrable (fun g : MatE d => (U t g).trace^2 + ‖ofMat (U t g)‖^2)
      (stdGaussian (MatE d)) := h2.add h3
  have hi' : Integrable (fun g : MatE d => (V t g).trace^2 + ‖ofMat (V t g)‖^2)
      (stdGaussian (MatE d)) := h4.add h5
  rw [integral_sub (integrable_const _) (h1.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_sub hi hi'] at h
  exact quadratic_error (by positivity : (0:ℝ) < d) h hu hv

def profile (t : ℝ) := (√(t^2+4)-t)/2

theorem profile_nonneg (_ht : 0 < t) : 0 ≤ profile t := by
  unfold profile
  exact div_nonneg (sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by linarith))) (by norm_num)

theorem profile_eq (t : ℝ) : (profile t)^2 + t*profile t = 1 := by
  unfold profile
  linarith only [Real.sq_sqrt (show 0 ≤ t^2+4 by positivity)]

/-- A finite-dimensional bound for the imaginary-axis resolvent. -/
theorem trace_estimate (hd : 0 < d) (ht : 0 < t) :
    |traceMean d t - profile t| ≤ 2*(1/t^2+80/t^4)/d := by
  have hp := profile_nonneg ht
  have he := profile_eq t
  have hh : 1 ≤ profile t + t := by nlinarith
  have hx : 1 ≤ traceMean d t + profile t + t := by linarith [traceMean_nonneg d ht]
  have e : (traceMean d t)^2 + t*traceMean d t - 1 =
      (traceMean d t - profile t)*(traceMean d t + profile t + t) := by
    linarith only [he]
  refine le_trans ?_ (trace_residual hd ht)
  rw [e,abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (hx.trans (le_abs_self _))

end EllipsoidFitting.CriticalCLT.GOE.Resolvent
