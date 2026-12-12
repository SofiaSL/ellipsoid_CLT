import roadmap.ellipsoid_clt_level_velocity
import roadmap.ellipsoid_clt_level_exception
import roadmap.ellipsoid_clt_level_boundary
import roadmap.ellipsoid_clt_row_inversion

/-!
# Escape probability of the finite ray at a general level

At the endpoint the real precision of the tilted row is unchanged.
The previous normalizer bound therefore loses only the exponential
of the scalar change in the constant term.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow
open PilotWidth (ProbePair pairLaw endpointMatrix endpoint_norm endpoint_inner SampleData
  cutoffTime tilt_bound)
open RowVariation (tilt realPrecision gaussianTransform gaussianTransform_bound rowNormalizer
  CMat argument TraceBounds angularJ quarticLog radialShift precision imagPrecision
  argument_precision rowNormalizer_eq baseExponent gaussianTransform_traceSeries
  baseExponent_bound angularJ_real EndpointBounds)

variable {d : ℕ} (θ : ℝ)

/-! ## Two signs of escape -/

def exterior (K : SectionCone (MatE d)) (σ : ℝ) (D : Set (MatE d)) : Set (ProbePair d) :=
  {p | p.2 ∈ D ∧ 0 < σ * ⟪rowVector θ p.1,K.proj p.2⟫}

theorem exterior_measurable (K : SectionCone (MatE d)) (σ : ℝ)
    {D : Set (MatE d)} (hD : MeasurableSet D) : MeasurableSet (exterior θ K σ D) := by
  have h : Continuous (fun p : ProbePair d => σ * ⟪rowVector θ p.1,K.proj p.2⟫) := by
    have hu := K.continuous_proj
    have hv := continuous_rowVector (d := d) θ
    fun_prop
  exact (measurable_snd hD).inter (measurableSet_lt (show Measurable (fun _ : ProbePair d => (0:ℝ)) from measurable_const) h.measurable)

theorem real_tilt_int θ (X G : Mat d) {T : ℝ} (ht : T ≠ 0) (z : ℝ) :
    Integrable (fun g => Real.exp (z*rowPair θ X g + rowWeight θ G T g)) (standardPointLaw d) := by
  have he (g : Fin d → ℝ) : rowPair θ (z • X) g = z*rowPair θ X g := by
    rw [rowPair,rowPair,frobInner_comm,frobInner_smul_left,frobInner_comm]
  simp_rw [← he]
  exact row_exp_int θ _ _ ht

theorem real_tilt_eq (X G : Mat d) (T z : ℝ) :
    (∫ g, Real.exp (z*rowPair θ X g + rowWeight θ G T g) ∂standardPointLaw d) =
      ‖rowTilt θ X G T z‖ := by
  unfold rowTilt tilt
  have h (g : Fin d → ℝ) : Complex.exp ((z:ℂ)*rowPair θ X g + rowWeight θ G T g) =
      (Real.exp (z*rowPair θ X g + rowWeight θ G T g):ℂ) := by push_cast; rfl
  simp_rw [h,integral_complex_ofReal,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le))]

private theorem exterior_bound (K : SectionCone (MatE d)) {T : ℝ} (ht : T ≠ 0)
    (σ : ℝ) {D : Set (MatE d)} (x : MatE d)
    {a t : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ t) :
    (∫ g, (exterior θ K σ D).indicator (fun p => weight θ T p.1 p.2) (g,x)
      ∂standardPointLaw d) ≤
    ‖rowTilt θ (a • toMat (K.proj x)) (symPart (toMat x)) T (σ*t:ℝ)‖ := by
  rw [← real_tilt_eq]
  refine integral_mono_of_nonneg (.of_forall fun g =>
    Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
    (real_tilt_int θ _ _ ht _) (.of_forall fun g => ?_)
  dsimp only
  by_cases h : (g,x) ∈ exterior θ K σ D
  · rw [indicator_of_mem h,weight_eq,Real.exp_le_exp]
    apply le_add_of_nonneg_left
    have he : rowPair θ (a • toMat (K.proj x)) g = a*⟪rowVector θ g,K.proj x⟫ := by
      rw [rowPair,frobInner_comm,frobInner_smul_left,rowVector,real_inner_comm,inner_ofMat]
    rw [he,show σ*t*(a*⟪rowVector θ g,K.proj x⟫) = (σ*⟪rowVector θ g,K.proj x⟫)*(a*t) by ring]
    exact mul_nonneg h.2.le (mul_nonneg ha hp)
  rw [indicator_of_notMem h]
  exact (Real.exp_pos _).le

/-- A real tilt of either sign may be chosen separately at every good
probe. No measurable choice of the test parameters is needed. -/
def EndpointTest (K : SectionCone (MatE d)) (D : Set (MatE d)) (σ T ε : ℝ) : Prop :=
  ∀ x ∈ D, ∃ a t : ℝ, 0 ≤ a ∧ 0 ≤ t ∧
    ‖rowTilt θ (a • toMat (K.proj x)) (symPart (toMat x)) T (σ*t:ℝ)‖ ≤ ε

theorem exterior_probability (K : SectionCone (MatE d)) {T σ ε : ℝ}
    (ht : T ≠ 0) {D : Set (MatE d)} (hD : MeasurableSet D) (he : 0 ≤ ε)
    (hu : EndpointTest θ K D σ T ε) :
    (pairLaw d).real (shiftedPair θ T ⁻¹' exterior θ K σ D) ≤ ε := by
  have hm := exterior_measurable θ K σ hD
  have hi := ((weight_integrable θ T).indicator hm).integral_prod_right
  rw [probability_translate θ T _ hm]
  refine (integral_mono hi (integrable_const ε) (fun x => ?_)).trans_eq (by simp)
  by_cases hx : x ∈ D
  · obtain ⟨a,t,ha,hp,h⟩ := hu x hx
    exact (exterior_bound θ K ht σ x ha hp).trans h
  have hz (g : Fin d → ℝ) : (g,x) ∉ exterior θ K σ D := fun hh => hx hh.1
  simp only [indicator_of_notMem (hz _),integral_zero]
  exact he

private theorem signed_exterior (K : SectionCone (MatE d)) {T σ ε : ℝ}
    (ht : T ≠ 0) {D : Set (MatE d)} (hD : MeasurableSet D) (he : 0 ≤ ε)
    (hu : EndpointTest θ K D σ T ε) :
    (pairLaw d).real {p | 0 < σ * ⟪rowVector θ p.1,K.proj (shift θ T p)⟫} ≤
      shiftedException θ T D + ε := by
  let S := {p : ProbePair d | shift θ T p ∉ D}
  let E := shiftedPair θ T ⁻¹' exterior θ K σ D
  have h : {p : ProbePair d | 0 < σ * ⟪rowVector θ p.1,K.proj (shift θ T p)⟫} ⊆ S ∪ E := by
    intro p hp
    by_cases hx : shift θ T p ∈ D
    · exact Or.inr ⟨hx,hp⟩
    exact Or.inl hx
  exact (measureReal_mono h).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (exterior_probability θ K ht hD he hu)))

/-- The only cost of excluding bad translated probes is their actual
probability under the joint law of a fresh probe and a fresh row.
Paper: Successive sections, Section 4, cutoff event before (7). -/
theorem escapeProbability_bound (K : SectionCone (MatE d)) {T ε : ℝ}
    (ht : T ≠ 0) {D : Set (MatE d)} (hD : MeasurableSet D) (he : 0 ≤ ε)
    (hp : EndpointTest θ K D 1 T ε) (hn : EndpointTest θ K D (-1) (-T) ε) :
    escapeProbability θ K T ≤ shiftedException θ T D + shiftedException θ (-T) D + 2*ε := by
  have h1 := signed_exterior θ K ht hD he hp
  have h2 := signed_exterior θ K (neg_ne_zero.mpr ht) hD he hn
  let P := {p : ProbePair d | 0 < (1:ℝ) * ⟪rowVector θ p.1,K.proj (shift θ T p)⟫}
  let N := {p : ProbePair d | 0 < (-1:ℝ) * ⟪rowVector θ p.1,K.proj (shift θ (-T) p)⟫}
  have h : {p : ProbePair d | p.2 ∈ boundary θ K T p.1} ⊆ P ∪ N := by
    intro p
    simp only [P,N,boundary,SectionCone.escapes,Set.mem_ofPred_eq,Set.mem_union,one_mul,
      neg_mul,rowVector,shift,neg_smul,smul_neg,inner_neg_left]
    exact id
  exact (measureReal_mono h).trans ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq (by ring)))


/-! ## The real normalizer at either endpoint -/

theorem rowTilt_le_normalizer (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ)
    (hA : (realPrecision X G T z).PosDef) :
    ‖rowTilt θ X G T z‖ ≤ Real.exp (tiltConstant θ X G T z).re * ‖gaussianTransform (realPrecision X G T z) 0‖ := by
  rw [rowTilt_scalar θ hd X G T z hA,norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (norm_integral_le_of_norm_le_const (C := ‖gaussianTransform (realPrecision X G T z) 0‖) ?_).trans_eq (by simp)
  refine .of_forall fun s => ?_
  simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.I_re,
      neg_zero,zero_mul,Complex.ofReal_im,mul_zero,sub_zero,Real.exp_zero,one_mul]
  exact gaussianTransform_bound _ _

theorem real_tilt_le_trace (hd : 0 < d) (X G : Mat d) (T z : ℝ)
    (hA : (realPrecision X G T z).PosDef) {H Y : CMat d} {r a b : ℝ}
    (h : TraceBounds (argument X G T z) H Y T r a b) :
    rowNormalizer X G T (z:ℂ).re ≤ Real.exp ((angularJ (argument X G T z) T).re +
      (‖(quarticLog (argument X G T z) T - angularJ (argument X G T z) T) + radialShift d T‖ +
       (a+b+16*((d:ℝ)*r^3*‖Y‖^2))/2)) := by
  have hn : ‖1 - precision (realPrecision X G T z) (imagPrecision X z)‖ < 1/2 := by
    rw [argument_precision hd,h.argument_eq,add_sub_right_comm]
    exact h.total.trans_lt h.small
  have h0 : imagPrecision X z = 0 := by simp [imagPrecision]
  have he : rowNormalizer X G T (z:ℂ).re = Real.exp (baseExponent X G T z).re := by
    rw [rowNormalizer_eq,← Complex.norm_exp (baseExponent _ _ _ _),baseExponent,
      Complex.exp_add,norm_mul,Complex.norm_exp,← gaussianTransform_traceSeries hA
        (show (imagPrecision X z).IsHermitian by rw [h0]; exact Matrix.isHermitian_zero) hn,h0]
  rw [he,Real.exp_le_exp]
  let A := argument X G T z
  let E := (quarticLog A T - angularJ A T) + radialShift d T
  have hx := (Complex.re_le_norm _).trans (baseExponent_bound hd h)
  have hy := Complex.re_le_norm E
  unfold E A at hy
  simp only [Complex.add_re,Complex.sub_re] at hx hy
  linarith



theorem tilt_endpoint (hd : 0 < d) (X G : Mat d) (T z p : ℝ)
    (hX : X.IsSymm) (hG : G.IsSymm) (hx : ‖ofMat X‖ = d)
    (h : EndpointBounds X G T z p) (hc : ‖logCorrection θ X G T z‖ ≤ 1)
    (hr : |radialDiff θ d T| ≤ 1) :
    ‖rowTilt θ X G T z‖ ≤ Real.exp (2 + (z^2/2-z*T*frobInner X G/d^2 + p^2/8)) := by
  obtain ⟨hA,H,Y,r,a,b,ht,he⟩ := h
  have hu := real_tilt_le_trace hd X G T z hA ht
  rw [angularJ_real hd X G T z hX hG hx,Complex.ofReal_re,Complex.ofReal_re,add_assoc (z^2/2-z*T*frobInner X G/d^2)] at hu
  rw [angularJ_real hd X G T z hX hG hx] at he
  have hu' := hu.trans (Real.exp_le_exp.mpr (add_le_add le_rfl ((add_le_add
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) le_rfl).trans he)))
  rw [← Complex.ofReal_re z,rowNormalizer_eq] at hu'
  refine (rowTilt_le_normalizer θ hd _ _ _ _ hA).trans ?_
  rw [tiltConstant_eq θ hd,Complex.add_re,Complex.add_re,Complex.ofReal_re,Real.exp_add 2,
    add_right_comm,Real.exp_add _ (RowVariation.tiltConstant X G T z).re,mul_assoc]
  have hh := (Complex.re_le_norm _).trans hc
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [abs_le.mp hr,hh])) hu' (by positivity) (by positivity)

private theorem sample_endpoint {K : SectionCone (MatE d)} {x : MatE d} {σ : ℝ}
    (ha : |θ|+4 ≤ log d) (h : SampleData K x) (hσ : σ^2 = 1) :
    let T := cutoffTime K
    let p := log d
    ‖rowTilt θ (endpointMatrix K x) (symPart (toMat x)) (σ*T) (σ*(p/2):ℝ)‖ ≤
      Real.exp (2 + -p^2/8) := by
  intro T p
  obtain ⟨w,hw⟩ := h.test
  obtain ⟨hδ,hdp,hT,hn,hl,_⟩ := h.parameters
  have hp := hw.ppos
  have ht := tilt_bound hw.hd hσ hδ hT.le le_rfl
  have hz : |σ*(p/2)| ≤ 2*log d := by
    rw [abs_mul,(sq_eq_sq₀ (abs_nonneg σ) zero_le_one).mp
      (show |σ|^2 = 1^2 by rw [sq_abs,hσ,one_pow]),one_mul,abs_of_nonneg (by unfold p;positivity)]
    unfold p
    linarith
  have hc := logCorrection_bound hw ha ht (z:=((σ*(p/2):ℝ):ℂ))
    (by rw [Complex.norm_real,Real.norm_eq_abs];exact hz)
  have he := hw.toProbeScale.small_six.trans (by norm_num : (1:ℝ)/3 ≤ 1)
  have hr := (radial_estimate hw.toProbeScale ha hdp ht).1.trans
    (pow_le_one₀ (mul_nonneg (by positivity) hw.pos.le) he)
  have hg := isHermitian_iff_isSymm.mp (symPart_isHermitian (toMat x))
  refine (tilt_endpoint θ hw.hd (endpointMatrix K x) _ _ _ _ (h.symmetric.smul _) hg (endpoint_norm K x hn)
    (hw.endpoint ht hz) (hc.trans he) hr).trans (Real.exp_le_exp.mpr ?_)
  rw [endpoint_inner K x h.symmetric,mul_pow σ,hσ,
    show σ*(p/2)*(σ*cutoffTime K) = p*cutoffTime K/2 by rw [mul_mul_mul_comm,← sq,hσ];ring]
  unfold PilotWidth.probeRadius at hl
  have hD := hw.dim
  unfold p
  field_simp at hl ⊢
  linarith only [mul_le_mul_of_nonneg_left hl hp.le]

theorem escape_of_samples (K : SectionCone (MatE d)) (hd : 2 ≤ d)
    (ha : |θ|+4 ≤ log d) (hp : 64000 ≤ log d) (ht : 0 < cutoffTime K)
    {D : Set (MatE d)} (hD : MeasurableSet D)
    (hb : shiftedException θ (cutoffTime K) D + shiftedException θ (-(cutoffTime K)) D ≤
      1/(2*(d:ℝ)^16)) (h : ∀ x ∈ D, SampleData K x) :
    escapeProbability θ K (cutoffTime K) ≤ 1/(d:ℝ)^16 := by
  have hD' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (0:ℝ) < d := by linarith
  have hu : Real.exp (2 + -(log d)^2/8) ≤ 1/(d:ℝ)^18 := by
    rw [one_div,← Real.exp_log (by positivity : (0:ℝ)<d^18),← Real.exp_neg,
      Real.exp_le_exp,Real.log_pow]
    norm_num
    nlinarith only [hp]
  have hi (σ : ℝ) (hσ : σ^2=1) :
      EndpointTest θ K D σ (σ*cutoffTime K) (Real.exp (2 + -(log d)^2/8)) :=
    fun x hx => ⟨(d:ℝ)/‖K.proj x‖,log d/2,by positivity,
      by linarith, sample_endpoint θ ha (h x hx) hσ⟩
  have h1 := hi 1 (by norm_num)
  have h2 := hi (-1) (by norm_num)
  rw [one_mul] at h1
  rw [neg_one_mul] at h2
  refine (escapeProbability_bound θ K ht.ne' hD (Real.exp_pos _).le h1 h2).trans ?_
  refine (add_le_add hb (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  field_simp
  nlinarith only [hD']

end EllipsoidFitting.CriticalCLT.Level
