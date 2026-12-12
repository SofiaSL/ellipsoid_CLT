import roadmap.ellipsoid_clt_offset_quadratic

/-!
# Quantitative comparison of linear and quadratic Gaussian measurements

An integrable common envelope for the triple contractions suffices. The
constant depends only on the summed third derivatives of the scalar test.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Ensemble

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {I : Type*} [Fintype I] {F : (I → ℝ) → ℝ} {C : ℝ}
  (P : Ensemble I E) {H : Prop} (J : Derivatives F C H)

private lemma quad_integrable (A : E →L[ℝ] E) :
    Integrable (fun x => ⟪A x,x⟫) (stdGaussian E) := by
  have hi : Integrable (fun x : E => ‖x‖^2) (stdGaussian E) :=
    IsGaussian.memLp_two_id.norm.integrable_sq
  refine (hi.const_mul ‖A‖).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [sq,← mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _))

omit [Fintype I] in
theorem Q_integrable (i : I) : Integrable (fun x => P.Q x i) (stdGaussian E) :=
  ((quad_integrable _).sub (integrable_const _)).div_const _

omit [Fintype I] in
theorem L_integrable (i : I) : Integrable (fun x => P.L x i) (stdGaussian E) := by
  have hi : Integrable (fun x : E => ‖x‖) (stdGaussian E) := IsGaussian.integrable_id.norm
  exact (hi.const_mul ‖P.b i‖).mono' (by unfold L; fun_prop)
    (.of_forall fun x => norm_inner_le_norm _ _)

private def dTerm (t : ℝ) (i : I) (x : E) :=
  J.D1 (P.mix t x) i * P.velocity t x i

private lemma dTerm_bound (t : ℝ) (i : I) (x : E) :
    ‖P.dTerm J t i x‖ ≤ C * (‖P.Q x i‖ + ‖P.L x i‖) := by
  unfold dTerm
  rw [norm_mul]
  refine mul_le_mul (by rw [Real.norm_eq_abs]; exact J.bound1 _ _) ?_ (norm_nonneg _) J.nonneg
  unfold velocity
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_neg,Real.norm_eq_abs (sin t),Real.norm_eq_abs (cos t)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _))
    (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _))

private lemma dTerm_cont (t : ℝ) (i : I) : Continuous (P.dTerm J t i) :=
  ((J.cont1 i).comp (P.cont_mix t)).mul (by unfold velocity L Q; fun_prop)

private lemma dTerm_integrable (t : ℝ) (i : I) :
    Integrable (P.dTerm J t i) (stdGaussian E) :=
  (((P.Q_integrable i).norm.add (P.L_integrable i).norm).const_mul C).mono'
    (P.dTerm_cont J t i).aestronglyMeasurable (.of_forall (P.dTerm_bound J t i))

def mean (F : (I → ℝ) → ℝ) (t : ℝ) :=
  ∫ x, F (P.mix t x) ∂stdGaussian E

private def slope (t : ℝ) := ∫ x, ∑ i, P.dTerm J t i x ∂stdGaussian E

private lemma mean_deriv_of_integrable (t : ℝ)
    (hi : Integrable (fun x => F (P.mix t x)) (stdGaussian E)) :
    HasDerivAt (P.mean F) (P.slope J t) t := by
  let B (i : I) (x : E) := C * (‖P.Q x i‖ + ‖P.L x i‖)
  have hb : Integrable (fun x => ∑ i, B i x) (stdGaussian E) :=
    integrable_finsetSum _ fun i _ =>
      ((P.Q_integrable i).norm.add (P.L_integrable i).norm).const_mul C
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => F (P.mix t x))
    (F' := fun t x => ∑ i, P.dTerm J t i x) (x₀ := t) (μ := stdGaussian E)
    (s := Set.univ) univ_mem
    (.of_forall fun t => (J.cont.comp (P.cont_mix t)).aestronglyMeasurable) hi
    (Continuous.aestronglyMeasurable (continuous_finsetSum _ fun i _ => P.dTerm_cont J t i))
    (.of_forall fun x s _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => P.dTerm_bound J s i x))
    hb (.of_forall fun x s _ => J.chain (P.mix_deriv s x))).2

private lemma mean_deriv (J : Jets F C) (t : ℝ) : HasDerivAt (P.mean F) (P.slope J t) t := by
  obtain ⟨M,hM⟩ := J.bounded
  have hi : Integrable (fun x => F (P.mix t x)) (stdGaussian E) := by
    exact Integrable.of_bound (J.cont.comp (P.cont_mix t)).aestronglyMeasurable M
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM _)
  exact P.mean_deriv_of_integrable J t hi

private def cTerm (t : ℝ) (i j k : I) (x : E) :=
  J.D3 (P.mix t x) i j k * P.triple x i j k

private lemma pair_integrable (t : ℝ) (i j : I) :
    Integrable (fun x => J.D2 (P.mix t x) i j * P.pairDiff x i j) (stdGaussian E) := by
  have h : Integrable (fun x => P.pairDiff x i j) (stdGaussian E) :=
    (quad_integrable _).sub (integrable_const _)
  exact h.bdd_mul ((J.cont2 i j).comp (P.cont_mix t)).aestronglyMeasurable
    (c := C) (.of_forall fun x => by rw [Real.norm_eq_abs]; exact J.bound2 _ _ _)

private lemma cTerm_integrable (t : ℝ) (i j k : I) :
    Integrable (P.cTerm J t i j k) (stdGaussian E) := by
  have h : Integrable (fun x => P.triple x i j k) (stdGaussian E) := by
    have he : (fun x => P.triple x i j k) =
        fun x => ⟪((P.A k).comp ((P.A j).comp (P.A i))) x,x⟫ := by
      ext x
      rw [triple,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
        P.symm,real_inner_comm]
    rw [he]
    exact quad_integrable _
  exact h.bdd_mul ((J.cont3 i j k).comp (P.cont_mix t)).aestronglyMeasurable
    (c := C) (.of_forall fun x => by rw [Real.norm_eq_abs]; exact bound3 J _ _ _ _)


/-! ## Quantitative comparison -/

private def contraction (t : ℝ) (x : E) :=
  ∑ i, ∑ j, ∑ k, P.cTerm J t i j k x

private lemma slope_eq (t : ℝ) :
    P.slope J t = (-sin t*cos t) * (cos t*√2) *
      ∫ x, P.contraction J t x ∂stdGaussian E := by
  have h (i j : I) : Integrable (fun x => ∑ k, P.cTerm J t i j k x) (stdGaussian E) :=
    integrable_finsetSum _ fun k _ => P.cTerm_integrable J t i j k
  have h' (i : I) : Integrable (fun x => ∑ j, ∑ k, P.cTerm J t i j k x) (stdGaussian E) :=
    integrable_finsetSum _ fun j _ => h i j
  unfold slope contraction
  rw [integral_finsetSum _ (fun i _ => P.dTerm_integrable J t i),
    integral_finsetSum _ (fun i _ => h' i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold dTerm
  rw [P.first_ibp J t i,integral_finsetSum _ (fun j _ => P.pair_integrable J t i j),
    integral_finsetSum _ (fun j _ => h i j),mul_assoc]
  simp_rw [P.second_ibp J t,Finset.mul_sum]
  simp only [mul_assoc,cTerm]

private lemma contraction_bound (t : ℝ) (x : E) {r : ℝ}
    (h : ∀ i j k, |P.triple x i j k| ≤ r) :
    ‖P.contraction J t x‖ ≤ J.mass (P.mix t x) * r := by
  rw [Real.norm_eq_abs,Derivatives.mass]
  simp only [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [cTerm,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j k) (abs_nonneg _)

private lemma slope_bound (t : ℝ) {R : E → ℝ} (hR : Integrable R (stdGaussian E))
    (h0 : ∀ x, 0 ≤ R x) (h : ∀ x i j k, |P.triple x i j k| ≤ R x) :
    ‖P.slope J t‖ ≤ 2 * (C * ∫ x, R x ∂stdGaussian E) := by
  have hi := norm_integral_le_of_norm_le (hR.const_mul C)
    (.of_forall fun x => (P.contraction_bound J t x (h x)).trans
      (mul_le_mul_of_nonneg_right (J.bound3 _) (h0 x)))
  rw [integral_const_mul] at hi
  rw [P.slope_eq J t,norm_mul]
  refine mul_le_mul ?_ hi (norm_nonneg _) zero_le_two
  rw [norm_mul,norm_mul,norm_mul,norm_neg,Real.norm_eq_abs (sin t),
    Real.norm_eq_abs (cos t),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hs := Real.abs_sin_le_one t
  have hc := Real.abs_cos_le_one t
  have h2 : √(2:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  nlinarith [mul_le_mul hs hc (abs_nonneg (cos t)) zero_le_one,
    mul_le_mul hc h2 (sqrt_nonneg _) zero_le_one,
    mul_le_mul (mul_le_mul hs hc (abs_nonneg (cos t)) zero_le_one)
      (mul_le_mul hc h2 (sqrt_nonneg _) zero_le_one) (by positivity) (by norm_num)]

/-- Smooth comparison along the circular path from quadratic measurements
to their matched Gaussian measurements.
Paper: Diameter estimate, equation (3). -/
theorem compare (J : Jets F C) {R : E → ℝ} (hR : Integrable R (stdGaussian E))
    (h0 : ∀ x, 0 ≤ R x) (h : ∀ x i j k, |P.triple x i j k| ≤ R x) :
    (∫ x, F (P.L x) ∂stdGaussian E) ≤
      (∫ x, F (P.Q x) ∂stdGaussian E) + 4*C*(∫ x, R x ∂stdGaussian E) := by
  have hp : 0 < π/2 := by positivity
  have hu := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := π/2) (f := P.mean F)
    (fun t _ => (P.mean_deriv J t).hasDerivWithinAt)
    (fun t _ => P.slope_bound J t hR h0 h) (π/2) ⟨hp.le,le_rfl⟩
  have hq : P.mix 0 = P.Q := by ext x i; simp [mix]
  have hl : P.mix (π/2) = P.L := by ext x i; simp [mix]
  rw [mean,mean,hq,hl,Real.norm_eq_abs,sub_zero] at hu
  have hv := mul_le_mul_of_nonneg_left (show π/2 ≤ 2 by linarith [Real.pi_le_four])
    (mul_nonneg zero_le_two (mul_nonneg J.nonneg (integral_nonneg (μ := stdGaussian E) h0)))
  linarith only [(le_abs_self _).trans hu,hv]



/-! ## Variable third-derivative bounds -/

theorem mix_integrable (t : ℝ) : Integrable (P.mix t) (stdGaussian E) := by
  refine integrable_pi_iff.mpr fun i => ?_
  exact ((P.Q_integrable i).const_mul (cos t)).add ((P.L_integrable i).const_mul (sin t))

private theorem growth_integrable (J : Derivatives F C (∃ K : ℝ, ∀ x, |F x| ≤ K*(1+‖x‖)))
    (t : ℝ) : Integrable (fun x => F (P.mix t x)) (stdGaussian E) := by
  obtain ⟨K,hK⟩ := J.bounded
  refine (((integrable_const (1:ℝ)).add (P.mix_integrable t).norm).const_mul K).mono'
    (J.cont.comp (P.cont_mix t)).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hK _

theorem differentiable_mean (J : Derivatives F C (∃ K : ℝ, ∀ x, |F x| ≤ K*(1+‖x‖))) :
    Differentiable ℝ (P.mean F) :=
  fun t => (P.mean_deriv_of_integrable J t (P.growth_integrable J t)).differentiableAt

theorem deriv_bound (J : Derivatives F C (∃ K : ℝ, ∀ x, |F x| ≤ K*(1+‖x‖)))
    (t : ℝ) {R : E → ℝ} (hR : Integrable R (stdGaussian E))
    (h : ∀ x i j k, |P.triple x i j k| ≤ R x) :
    ‖deriv (P.mean F) t‖ ≤ 2 * ∫ x, J.mass (P.mix t x) * R x ∂stdGaussian E := by
  have hj : Continuous (fun x => J.mass (P.mix t x)) := by
    unfold Derivatives.mass
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => ((J.cont3 i j k).comp (P.cont_mix t)).abs
  have hi : Integrable (fun x => J.mass (P.mix t x) * R x) (stdGaussian E) := by
    refine hR.bdd_mul hj.aestronglyMeasurable (c := C) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by unfold Derivatives.mass; positivity)]
    exact J.bound3 _
  have hu := norm_integral_le_of_norm_le hi
    (.of_forall fun x => P.contraction_bound J t x (h x))
  rw [(P.mean_deriv_of_integrable J t (P.growth_integrable J t)).deriv,P.slope_eq J t,norm_mul]
  refine mul_le_mul ?_ hu (norm_nonneg _) zero_le_two
  rw [norm_mul,norm_mul,norm_mul,norm_neg,Real.norm_eq_abs (sin t),
    Real.norm_eq_abs (cos t),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hs := Real.abs_sin_le_one t
  have hc := Real.abs_cos_le_one t
  have h2 : √(2:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  exact (mul_le_mul (mul_le_mul hs hc (abs_nonneg (cos t)) zero_le_one)
      (mul_le_mul hc h2 (sqrt_nonneg _) zero_le_one) (by positivity) (by norm_num)).trans_eq
    (by norm_num)

end EllipsoidFitting.CriticalCLT.Offset.Ensemble
