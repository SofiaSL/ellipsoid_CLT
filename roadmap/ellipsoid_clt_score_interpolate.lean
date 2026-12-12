import roadmap.ellipsoid_clt_score_axis

/-!
# Interpolation between the four signed polynomial probes

A small pair of correction coefficients lies in the convex hull of the
four signed one-coordinate probes. Convexity gives the upper bound, and
reflection through the unperturbed probe gives the matching lower bound.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral
variable {d : ℕ} {q p : ℝ}

private lemma blend {L q a : ℝ} (hL : 0 < L) (hq : 0 ≤ q) (hq' : q ≤ (L^980)⁻¹)
    (ha : 1/(16*L^80) ≤ a) : ∃ t, 0 ≤ t ∧ t ≤ 16/L^900 ∧ q = t*a := by
  have ha' := lt_of_lt_of_le (by positivity) ha
  refine ⟨q/a,by positivity,(div_le_iff₀ ha').mpr ?_,(div_mul_cancel₀ _ ha'.ne').symm⟩
  refine hq'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 16/L^900)))
  exact le_of_eq (by field_simp)

lemma choose_axis (i : Bool) (hL : 1 ≤ log d) (hq : |q| ≤ (log d^980)⁻¹) :
    ∃ (s : Bool) (t : ℝ), 0 ≤ t ∧ t ≤ 16/log d^900 ∧ q = t*axis d i s := by
  have h : 0 < log d := zero_lt_one.trans_le hL
  have hr : 1 ≤ √(2:ℝ) := one_le_sqrt.mpr (by norm_num)
  have hr' : √(2:ℝ) ≤ 2 := sqrt_le_iff.mpr (by norm_num)
  have hb : 1/2 ≤ half := one_div_le_one_div_of_le (by positivity) hr'
  have hv : (1:ℝ)/8 ≤ half^(degree i) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hb _)
    cases i <;> norm_num [degree]
  have hn : 1/(16*log d^80) ≤ axis d i true := by
    unfold axis Level.Free.weight sign
    simp only [ite_true]
    refine (show 1/(16*log d^80) = 1/log d^80 * ((1:ℝ)/8) / 2 by ring).le.trans ?_
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hr').trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity)
  obtain ⟨t,ht,ht',he⟩ := blend h (abs_nonneg q) hq hn
  rcases le_total 0 q with hq|hq
  · rw [abs_of_nonneg hq] at he
    exact ⟨true,t,ht,ht',he⟩
  rw [abs_of_nonpos hq] at he
  refine ⟨false,t,ht,ht',?_⟩
  rw [show axis d i false = -axis d i true by simp [axis,Level.Free.weight,sign,neg_div]]
  linarith only [he]

lemma poly_proj_int (K : SectionCone (MatE d)) (hd : 2 ≤ d) (hq : |q| ≤ 1) (hp : |p| ≤ 1) :
    Integrable (fun g => ‖K.proj (ofMat (polyGOE q p g))‖) (stdGaussian (MatE d)) := by
  apply proj_integrable
  have hm : Continuous (ofMat (d:=d)) := by unfold ofMat;fun_prop
  exact (poly_int hd hq hp).mono' (hm.measurable.comp (poly_meas q p)).aestronglyMeasurable
    (.of_forall fun _ => le_rfl)

private lemma linearize {K : SectionCone (MatE d)} (hk : ∀ v ∈ K, (toMat v).IsSymm)
    (g v : MatE d) (hv : v ∈ K) :
    ⟪ofMat (polyGOE q p g),v⟫ = ⟪g,v⟫ + q*⟪test false g,v⟫ + p*⟪test true g,v⟫ := by
  rw [poly_eq]
  change ⟪ofMat (rawGOE g) + q • test false g + p • test true g,v⟫ = _
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,rawGOE_pair _ _ (hk _ hv)]

variable {K : SectionCone (MatE d)} {s t : Bool} {a b : ℝ}

private lemma poly_interp (hk : ∀ v ∈ K, (toMat v).IsSymm) (g : MatE d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    (hqa : q = a * axis d false s) (hpb : p = b * axis d true t) :
    ‖K.proj (ofMat (polyGOE q p g))‖ ≤ (1-a-b)*‖K.proj g‖ +
      a*‖K.proj (point false s g)‖ + b*‖K.proj (point true t g)‖ := by
  let v := unitProj K (ofMat (polyGOE q p g))
  have hv : v ∈ coneDirections K := unit_mem K _
  rw [← support_attain K (ofMat _),linearize hk _ _ hv.1]
  have hx := support_pair K (point false s g) hv
  have hy := support_pair K (point true t g) hv
  rw [point,inner_add_left,real_inner_smul_left] at hx hy
  refine le_trans ?_ (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (support_pair K g hv) (by linarith only [hab] : 0 ≤ 1-a-b))
    (mul_le_mul_of_nonneg_left hx ha)) (mul_le_mul_of_nonneg_left hy hb))
  exact le_of_eq (by rw [hqa,hpb];ring)

lemma poly_upper (hk : ∀ v ∈ K, (toMat v).IsSymm) (hd : 2 ≤ d) (hl : 100 ≤ log d)
    {e : ℝ} (he : 0 ≤ e)
    (haxis : ∀ i s : Bool, (∫ g, ‖K.proj (point i s g)‖ ∂stdGaussian (MatE d)) ≤ √K.dimension + e)
    (hq : |q| ≤ (log d^980)⁻¹) (hp : |p| ≤ (log d^980)⁻¹) :
    (∫ g, ‖K.proj (ofMat (polyGOE q p g))‖ ∂stdGaussian (MatE d)) ≤
      √K.dimension + (32/log d^900)*e := by
  have hL : 1 ≤ log d := by linarith
  have hl' := inv_le_one_of_one_le₀ (one_le_pow₀ hL (n:=980))
  obtain ⟨s,a,ha,ha',hqa⟩ := choose_axis false hL hq
  obtain ⟨t,b,hb,hb',hpb⟩ := choose_axis true hL hp
  have hw : a+b ≤ 32/log d^900 := by rw [show (32:ℝ)=16+16 by norm_num,add_div];exact add_le_add ha' hb'
  have hL' : 0 < log d := by linarith
  have hab : a+b ≤ 1 := hw.trans (div_le_one_of_le₀
    (by linarith [le_self_pow₀ hL (by decide : (900:ℕ) ≠ 0)]) (by positivity))
  have hi := (Spectral.width_lower K).1
  have hj := (proj_integrable K (point_int hd false s)).const_mul a
  have hm := (proj_integrable K (point_int hd true t)).const_mul b
  have hh := integral_mono (poly_proj_int K hd (hq.trans hl') (hp.trans hl'))
    (((hi.const_mul (1-a-b)).fun_add hj).fun_add hm) (fun g => poly_interp hk g ha hb hab hqa hpb)
  rw [integral_add ((hi.const_mul _).fun_add hj) hm,integral_add (hi.const_mul _) hj,
    integral_const_mul,integral_const_mul,integral_const_mul] at hh
  have hu : (∫ g, ‖K.proj g‖ ∂stdGaussian (MatE d)) ≤ √K.dimension := by
    have hm : Integrable (fun g => ‖K.proj g‖^2) (stdGaussian (MatE d)) := by
      simp_rw [K.proj_norm_sq]
      exact Level.Free.base_int K
    have h := (convexOn_pow 2).map_integral_le (by fun_prop) isClosed_Ici
      (.of_forall fun _ => norm_nonneg _) hi hm
    simp only [K.proj_norm_sq] at h
    exact le_sqrt_of_sq_le h
  linarith only [hh,mul_le_mul_of_nonneg_right hw he,mul_le_mul_of_nonneg_left hu
    (by linarith only [hab] : 0 ≤ 1-a-b),mul_le_mul_of_nonneg_left (haxis false s) ha,
    mul_le_mul_of_nonneg_left (haxis true t) hb]

lemma poly_two_sided (hk : ∀ v ∈ K, (toMat v).IsSymm) (hd : 2 ≤ d) (hl : 100 ≤ log d)
    {e : ℝ} (he : 0 ≤ e)
    (haxis : ∀ i s : Bool, (∫ g, ‖K.proj (point i s g)‖ ∂stdGaussian (MatE d)) ≤ √K.dimension + e)
    (hq : |q| ≤ (log d^980)⁻¹) (hp : |p| ≤ (log d^980)⁻¹) :
    |(∫ g, ‖K.proj (ofMat (polyGOE q p g))‖ ∂stdGaussian (MatE d)) - √K.dimension| ≤
      (32/log d^900)*e + 4 := by
  have hnq : |-q| ≤ (log d^980)⁻¹ := by rw [abs_neg];exact hq
  have hnp : |-p| ≤ (log d^980)⁻¹ := by rw [abs_neg];exact hp
  have hl' := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : 1 ≤ log d) (n:=980))
  have hi := poly_proj_int K hd (hq.trans hl') (hp.trans hl')
  have hj := poly_proj_int K hd (hnq.trans hl') (hnp.trans hl')
  have h := integral_mono ((Spectral.width_lower K).1.const_mul (2:ℝ)) (hi.fun_add hj) (fun g => by
    have hv := unit_mem K g
    have ha := support_pair K (ofMat (polyGOE q p g)) hv
    have hb := support_pair K (ofMat (polyGOE (-q) (-p) g)) hv
    rw [linearize hk _ _ hv.1,support_attain] at ha hb
    linarith only [ha,hb])
  rw [integral_const_mul,integral_add hi hj] at h
  exact abs_le.mpr ⟨by linarith only [h,(Spectral.width_lower K).2,poly_upper hk hd hl he haxis hnq hnp],
    by linarith only [poly_upper hk hd hl he haxis hq hp]⟩

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
