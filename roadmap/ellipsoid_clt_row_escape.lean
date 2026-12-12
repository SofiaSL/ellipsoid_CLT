import roadmap.ellipsoid_clt_row_tail
import roadmap.ellipsoid_clt_row_frequency

/-!
# Exponential test for escape of the truncated width search

Translate the Gaussian probe separately for each sign of the endpoint
test. On any prescribed good set of translated probes, a real tilt of
the incoming row bounds the escaping probability. The error outside
the good set is measured under the original joint law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT
open TighterWindow RowVariation

variable {d : ℕ}

namespace PilotWidth

/-! ## Translation on the full Gaussian probe space -/

abbrev ProbePair (d : ℕ) := (Fin d → ℝ) × MatE d
abbrev pairLaw (d : ℕ) := (standardPointLaw d).prod (stdGaussian (MatE d))

def rowVector (g : Fin d → ℝ) := ofMat (pilotRowDirection g)

theorem continuous_rowVector : Continuous (@rowVector d) := by
  unfold rowVector ofMat pilotRowDirection vecMulVec
  fun_prop

def shift (T : ℝ) (p : ProbePair d) := p.2 - T • rowVector p.1

theorem shift_continuous (T : ℝ) : Continuous (shift (d := d) T) := by
  unfold shift
  exact continuous_snd.sub ((continuous_const (y := T)).smul (continuous_rowVector.comp continuous_fst))

def weight (T : ℝ) (g : Fin d → ℝ) (x : MatE d) :=
  Real.exp (-(T*⟪rowVector g,x⟫) - T^2*‖rowVector g‖^2/2)

theorem weight_continuous (T : ℝ) : Continuous (fun p : ProbePair d => weight T p.1 p.2) := by
  have h := continuous_rowVector (d := d)
  unfold weight
  fun_prop

open private RowVariation.raw_shift RowVariation.raw_integral RowVariation.arr
  RowVariation.symm_sq from roadmap.ellipsoid_clt_row_gaussian

private theorem probe_map (d : ℕ) :
    MeasurePreserving (fun g : Fin d → Fin d → ℝ => ofMat (Matrix.of g))
      (matGauss d d) (stdGaussian (MatE d)) := by
  have he : Measurable (fun g : Fin d → Fin d → ℝ => ofMat (Matrix.of g)) := by
    unfold ofMat
    fun_prop
  have hmat : MeasurePreserving (fun z : RowNoise d => z.2.2) (rowNoiseLaw d) (matGauss d d) :=
    (measurePreserving_snd (μ := standardPointLaw d)).comp
      (measurePreserving_snd (μ := standardPointLaw d))
  refine ⟨he,?_⟩
  rw [← hmat.map_eq,Measure.map_map he hmat.measurable]
  exact (initialProbe_preserving d).map_eq

theorem weight_eq (T : ℝ) (g : Fin d → ℝ) (x : MatE d) :
    weight T g x = Real.exp (rowWeight (symPart (toMat x)) T g) := by
  unfold weight rowWeight rowPair rowVector
  rw [norm_sq_ofMat,real_inner_comm,inner_ofMat,frobInner_comm _ (symPart _)]
  exact congrArg (fun t => Real.exp (-(T*t)-_))
    (frobInner_symPart (toMat x) (pilotRowDirection_symm g)).symm

private def embed (y : Fin d → Fin d → ℝ) := ofMat (Matrix.of y)

private theorem shift_embed (T : ℝ) (g : Fin d → ℝ) (y : Fin d → Fin d → ℝ) :
    embed y - T • rowVector g = embed (y + RowVariation.arr ((-T) • pilotRowDirection g)) := by
  rw [sub_eq_add_neg,← neg_smul]
  rfl

private theorem weight_embed (T : ℝ) (g : Fin d → ℝ) (y : Fin d → Fin d → ℝ) :
    let A := (-T) • pilotRowDirection g
    Real.exp (mdot (RowVariation.arr A) y - msq (RowVariation.arr A)/2) =
      weight T g (embed y) := by
  intro A
  have h1 : mdot (RowVariation.arr A) y = frobInner A (Matrix.of y) := by
    rw [frobInner_eq_sum]; rfl
  have h2 : frobInner A A = T^2*frobInner (pilotRowDirection g) (pilotRowDirection g) := by
    unfold A
    rw [frobInner_smul_left,frobInner_comm,frobInner_smul_left]
    ring
  rw [RowVariation.symm_sq,h1,h2,weight,rowVector,norm_sq_ofMat,real_inner_comm,
    inner_ofMat,embed,toMat_ofMat]
  unfold A
  rw [frobInner_smul_left,neg_mul,frobInner_comm]

private theorem probe_integral {f : MatE d → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂stdGaussian (MatE d)) = ∫ y, f (embed y) ∂matGauss d d := by
  have h := probe_map d
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem probe_translate (T : ℝ) (g : Fin d → ℝ) {f : MatE d → ℝ} (hf : Measurable f) :
    (∫ x, f (x-T • rowVector g) ∂stdGaussian (MatE d)) =
      ∫ x, weight T g x * f x ∂stdGaussian (MatE d) := by
  have hw : Measurable (weight T g) := by unfold weight;fun_prop
  have hf' : Measurable (fun x => f (x-T • rowVector g)) :=
    hf.comp (by fun_prop : Measurable (fun x : MatE d => x-T • rowVector g))
  have he : Measurable (@embed d) := (probe_map d).measurable
  rw [probe_integral hf',probe_integral (f := fun x => weight T g x * f x) (hw.mul hf)]
  simp_rw [shift_embed]
  refine (RowVariation.raw_shift (RowVariation.arr ((-T) • pilotRowDirection g))
    (hf.comp he)).trans ?_
  simp only [Function.comp_apply,weight_embed,smul_eq_mul]

theorem weight_normalized (T : ℝ) (g : Fin d → ℝ) :
    (∫ x, weight T g x ∂stdGaussian (MatE d)) = 1 := by
  simpa using (probe_translate T g (f := fun _ => 1) measurable_const).symm

theorem weight_integrable (T : ℝ) :
    Integrable (fun p : ProbePair d => weight T p.1 p.2) (pairLaw d) := by
  refine (integrable_prod_iff (weight_continuous T).aestronglyMeasurable).mpr
    ⟨.of_forall fun g => Integrable.of_integral_ne_zero (by rw [weight_normalized];norm_num),?_⟩
  have hn (g : Fin d → ℝ) (x : MatE d) : 0 ≤ weight T g x := (Real.exp_pos _).le
  simp_rw [Real.norm_of_nonneg (hn _ _),weight_normalized]
  exact integrable_const _

def shiftedPair (T : ℝ) (p : ProbePair d) := (p.1,shift T p)

theorem probability_translate (T : ℝ) (S : Set (ProbePair d)) (hs : MeasurableSet S) :
    (pairLaw d).real (shiftedPair T ⁻¹' S) =
      ∫ x, ∫ g, S.indicator (fun p => weight T p.1 p.2) (g,x) ∂standardPointLaw d
        ∂stdGaussian (MatE d) := by
  have hm : Measurable (shiftedPair (d := d) T) :=
    measurable_fst.prodMk (shift_continuous T).measurable
  have hi : Integrable ((shiftedPair T ⁻¹' S).indicator (1 : ProbePair d → ℝ)) (pairLaw d) :=
    (integrable_const (1:ℝ)).indicator (hm hs)
  have hj := (weight_integrable T).indicator hs
  rw [← integral_indicator_one (hm hs),integral_prod _ hi,← integral_prod_symm _ hj,
    integral_prod _ hj]
  refine integral_congr_ae (.of_forall fun g => ?_)
  let B := Prod.mk g ⁻¹' S
  have hb : MeasurableSet B := measurable_prodMk_left hs
  have hu : Measurable (B.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hb
  refine (probe_translate T g hu).trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  by_cases hx : (g,x) ∈ S
  · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ B from hx),mul_one]
  · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ B from hx),mul_zero]

/-! ## Uniform endpoint tests on a good probe event -/

def exterior (K : SectionCone (MatE d)) (σ : ℝ) (D : Set (MatE d)) : Set (ProbePair d) :=
  {p | p.2 ∈ D ∧ 0 < σ * ⟪rowVector p.1,K.proj p.2⟫}

theorem exterior_measurable (K : SectionCone (MatE d)) (σ : ℝ)
    {D : Set (MatE d)} (hD : MeasurableSet D) : MeasurableSet (exterior K σ D) := by
  have h : Continuous (fun p : ProbePair d => σ * ⟪rowVector p.1,K.proj p.2⟫) := by
    have hu := K.continuous_proj
    have hv := continuous_rowVector (d := d)
    fun_prop
  exact (measurable_snd hD).inter (measurableSet_lt (show Measurable (fun _ : ProbePair d => (0:ℝ)) from measurable_const) h.measurable)

theorem real_tilt_int (X G : Mat d) {T : ℝ} (ht : T ≠ 0) (z : ℝ) :
    Integrable (fun g => Real.exp (z*rowPair X g + rowWeight G T g)) (standardPointLaw d) := by
  have he (g : Fin d → ℝ) : rowPair (z • X) g = z*rowPair X g := by
    rw [rowPair,rowPair,frobInner_comm,frobInner_smul_left,frobInner_comm]
  simp_rw [← he]
  exact row_exp_int _ _ ht

theorem real_tilt_eq (X G : Mat d) (T z : ℝ) :
    (∫ g, Real.exp (z*rowPair X g + rowWeight G T g) ∂standardPointLaw d) =
      ‖rowTilt X G T z‖ := by
  unfold rowTilt tilt
  have h (g : Fin d → ℝ) : Complex.exp ((z:ℂ)*rowPair X g + rowWeight G T g) =
      (Real.exp (z*rowPair X g + rowWeight G T g):ℂ) := by push_cast; rfl
  simp_rw [h,integral_complex_ofReal,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le))]

private theorem exterior_bound (K : SectionCone (MatE d)) {T : ℝ} (ht : T ≠ 0)
    (σ : ℝ) {D : Set (MatE d)} (x : MatE d)
    {a t : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ t) :
    (∫ g, (exterior K σ D).indicator (fun p => weight T p.1 p.2) (g,x)
      ∂standardPointLaw d) ≤
    ‖rowTilt (a • toMat (K.proj x)) (symPart (toMat x)) T (σ*t:ℝ)‖ := by
  rw [← real_tilt_eq]
  refine integral_mono_of_nonneg (.of_forall fun g =>
    Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
    (real_tilt_int _ _ ht _) (.of_forall fun g => ?_)
  dsimp only
  by_cases h : (g,x) ∈ exterior K σ D
  · rw [indicator_of_mem h,weight_eq,Real.exp_le_exp]
    apply le_add_of_nonneg_left
    have he : rowPair (a • toMat (K.proj x)) g = a*⟪rowVector g,K.proj x⟫ := by
      rw [rowPair,frobInner_comm,frobInner_smul_left,rowVector,real_inner_comm,inner_ofMat]
    rw [he,show σ*t*(a*⟪rowVector g,K.proj x⟫) = (σ*⟪rowVector g,K.proj x⟫)*(a*t) by ring]
    exact mul_nonneg h.2.le (mul_nonneg ha hp)
  rw [indicator_of_notMem h]
  exact (Real.exp_pos _).le

/-- A real tilt of either sign may be chosen separately at every good
probe. No measurable choice of the test parameters is needed. -/
def EndpointTest (K : SectionCone (MatE d)) (D : Set (MatE d)) (σ T ε : ℝ) : Prop :=
  ∀ x ∈ D, ∃ a t : ℝ, 0 ≤ a ∧ 0 ≤ t ∧
    ‖rowTilt (a • toMat (K.proj x)) (symPart (toMat x)) T (σ*t:ℝ)‖ ≤ ε

theorem exterior_probability (K : SectionCone (MatE d)) {T σ ε : ℝ}
    (ht : T ≠ 0) {D : Set (MatE d)} (hD : MeasurableSet D) (he : 0 ≤ ε)
    (hu : EndpointTest K D σ T ε) :
    (pairLaw d).real (shiftedPair T ⁻¹' exterior K σ D) ≤ ε := by
  have hm := exterior_measurable K σ hD
  have hi := ((weight_integrable T).indicator hm).integral_prod_right
  rw [probability_translate T _ hm]
  refine (integral_mono hi (integrable_const ε) (fun x => ?_)).trans_eq (by simp)
  by_cases hx : x ∈ D
  · obtain ⟨a,t,ha,hp,h⟩ := hu x hx
    exact (exterior_bound K ht σ x ha hp).trans h
  have hz (g : Fin d → ℝ) : (g,x) ∉ exterior K σ D := fun hh => hx hh.1
  simp only [indicator_of_notMem (hz _),integral_zero]
  exact he

def shiftedException (T : ℝ) (D : Set (MatE d)) :=
  (pairLaw d).real {p | shift T p ∉ D}

private theorem signed_exterior (K : SectionCone (MatE d)) {T σ ε : ℝ}
    (ht : T ≠ 0) {D : Set (MatE d)} (hD : MeasurableSet D) (he : 0 ≤ ε)
    (hu : EndpointTest K D σ T ε) :
    (pairLaw d).real {p | 0 < σ * ⟪rowVector p.1,K.proj (shift T p)⟫} ≤
      shiftedException T D + ε := by
  let S := {p : ProbePair d | shift T p ∉ D}
  let E := shiftedPair T ⁻¹' exterior K σ D
  have h : {p : ProbePair d | 0 < σ * ⟪rowVector p.1,K.proj (shift T p)⟫} ⊆ S ∪ E := by
    intro p hp
    by_cases hx : shift T p ∈ D
    · exact Or.inr ⟨hx,hp⟩
    exact Or.inl hx
  exact (measureReal_mono h).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (exterior_probability K ht hD he hu)))

/-- The only cost of excluding bad translated probes is their actual
probability under the joint law of a fresh probe and a fresh row.
Paper: Successive sections, Section 4, cutoff event before (7). -/
theorem escapeProbability_bound (K : SectionCone (MatE d)) {T ε : ℝ}
    (ht : T ≠ 0) {D : Set (MatE d)} (hD : MeasurableSet D) (he : 0 ≤ ε)
    (hp : EndpointTest K D 1 T ε) (hn : EndpointTest K D (-1) (-T) ε) :
    escapeProbability K T ≤ shiftedException T D + shiftedException (-T) D + 2*ε := by
  have h1 := signed_exterior K ht hD he hp
  have h2 := signed_exterior K (neg_ne_zero.mpr ht) hD he hn
  let P := {p : ProbePair d | 0 < (1:ℝ) * ⟪rowVector p.1,K.proj (shift T p)⟫}
  let N := {p : ProbePair d | 0 < (-1:ℝ) * ⟪rowVector p.1,K.proj (shift (-T) p)⟫}
  have h : {p : ProbePair d | p.2 ∈ boundary K T p.1} ⊆ P ∪ N := by
    intro p
    simp only [P,N,boundary,SectionCone.escapes,Set.mem_ofPred_eq,Set.mem_union,one_mul,
      neg_mul,rowVector,shift,neg_smul,smul_neg,inner_neg_left]
    exact id
  exact (measureReal_mono h).trans ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq (by ring)))

end PilotWidth

namespace RowVariation

/-! ## Real transform bound at an endpoint -/

open scoped Matrix.Norms.L2Operator

theorem rowTilt_le_normalizer (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ)
    (hA : (realPrecision X G T z).PosDef) :
    ‖rowTilt X G T z‖ ≤ rowNormalizer X G T z.re := by
  rw [rowTilt_scalar hd X G T z hA,rowNormalizer_eq,norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (norm_integral_le_of_norm_le_const (C := ‖gaussianTransform (realPrecision X G T z) 0‖) ?_).trans_eq (by simp)
  refine .of_forall fun s => ?_
  simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.I_re,
      neg_zero,zero_mul,Complex.ofReal_im,mul_zero,sub_zero,Real.exp_zero,one_mul]
  exact gaussianTransform_bound _ _

theorem real_tilt_le_trace (hd : 0 < d) (X G : Mat d) (T z : ℝ)
    (hA : (realPrecision X G T z).PosDef) {H Y : CMat d} {r a b : ℝ}
    (h : TraceBounds (argument X G T z) H Y T r a b) :
    ‖rowTilt X G T z‖ ≤ Real.exp ((angularJ (argument X G T z) T).re +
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
  refine (rowTilt_le_normalizer hd _ _ _ _ hA).trans ?_
  rw [he,Real.exp_le_exp]
  let A := argument X G T z
  let E := (quarticLog A T - angularJ A T) + radialShift d T
  have hx := (Complex.re_le_norm _).trans (baseExponent_bound hd h)
  have hy := Complex.re_le_norm E
  unfold E A at hy
  simp only [Complex.add_re,Complex.sub_re] at hx hy
  linarith

open private RowVariation.coe_trace from roadmap.ellipsoid_clt_row_expansion

theorem angularJ_real (hd : 0 < d) (X G : Mat d) (T z : ℝ)
    (hX : X.IsSymm) (hG : G.IsSymm) (hx : ‖ofMat X‖ = d) :
    angularJ (argument X G T z) T =
      ((z^2/2-z*T*frobInner X G/d^2 + T^2/2*(frobInner G G/d^2-((d:ℝ)+1)/(2*d)):ℝ):ℂ) := by
  have hs : (Real.sqrt d:ℂ)^2 = d := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)];norm_cast
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hu : (X*X).trace = (d:ℝ)^2 := by
    rw [← hx, norm_sq_ofMat, frobInner,hX.eq]
  simp only [angularJ,argument,tau,smul_pow,trace_smul,inv_pow,hs,smul_eq_mul]
  rw [sq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul,smul_eq_mul,
    ← map_mul,RowVariation.coe_trace,trace_mul_comm G X,hu,frobInner,hX.eq,hG.eq]
  push_cast
  field_simp
  ring

/-- Sufficient deterministic conditions at a real endpoint. The leading
linear decay is kept separate from the variance and higher trace terms. -/
def EndpointBounds (X G : Mat d) (T z p : ℝ) : Prop :=
  let A := argument X G T z
  (realPrecision X G T z).PosDef ∧
  ∃ (H Y : CMat d) (r a b : ℝ), TraceBounds A H Y T r a b ∧
    T^2/2 * |frobInner G G/d^2-((d:ℝ)+1)/(2*d)| +
      (‖(quarticLog A T - angularJ A T) + radialShift d T‖ +
       (a+b+16*((d:ℝ)*r^3*‖Y‖^2))/2) ≤ p^2/8

theorem real_tilt_endpoint (hd : 0 < d) (X G : Mat d) (T z p : ℝ)
    (hX : X.IsSymm) (hG : G.IsSymm) (hx : ‖ofMat X‖ = d)
    (h : EndpointBounds X G T z p) :
    ‖rowTilt X G T z‖ ≤ Real.exp (z^2/2-z*T*frobInner X G/d^2 + p^2/8) := by
  obtain ⟨hA,H,Y,r,a,b,ht,he⟩ := h
  refine (real_tilt_le_trace hd X G T z hA ht).trans (Real.exp_le_exp.mpr ?_)
  rw [angularJ_real hd X G T z hX hG hx,Complex.ofReal_re,add_assoc]
  rw [angularJ_real hd X G T z hX hG hx] at he
  exact add_le_add le_rfl ((add_le_add
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) le_rfl).trans he)

end RowVariation

namespace PilotWidth

/-- The normalized row test, of Frobenius norm d at nonzero projections. -/
def endpointMatrix (K : SectionCone (MatE d)) (x : MatE d) :=
  ((d:ℝ)/‖K.proj x‖) • toMat (K.proj x)

theorem endpoint_norm (K : SectionCone (MatE d)) (x : MatE d) (hn : 0 < ‖K.proj x‖) :
    ‖ofMat (endpointMatrix K x)‖ = d := by
  change ‖((d:ℝ)/‖K.proj x‖) • ofMat (toMat (K.proj x))‖ = d
  rw [ofMat_toMat,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hn.ne']

theorem endpoint_inner (K : SectionCone (MatE d)) (x : MatE d)
    (hs : (toMat (K.proj x)).IsSymm) :
    frobInner (endpointMatrix K x) (symPart (toMat x)) = d*‖K.proj x‖ := by
  rw [endpointMatrix,frobInner_smul_left,frobInner_comm,frobInner_symPart _ hs,
    ← inner_ofMat,ofMat_toMat,K.inner_proj]
  by_cases hn : ‖K.proj x‖ = 0
  · simp [hn]
  field_simp

def GoodEndpoint (K : SectionCone (MatE d)) (T p σ : ℝ) (x : MatE d) : Prop :=
  0 < ‖K.proj x‖ ∧ 3*p*d/4 ≤ T*‖K.proj x‖ ∧
    EndpointBounds (endpointMatrix K x) (symPart (toMat x)) (σ*T) (σ*(p/2)) p

private theorem endpointTest_of_good (hd : 0 < d) (K : SectionCone (MatE d))
    (hk : ∀ x ∈ K, (toMat x).IsSymm) {T p σ : ℝ} (hp : 0 ≤ p) (hσ : σ^2 = 1)
    {D : Set (MatE d)} (h : ∀ x ∈ D, GoodEndpoint K T p σ x) :
    EndpointTest K D σ (σ*T) (Real.exp (-p^2/8)) := by
  intro x hx
  obtain ⟨hn,hl,he⟩ := h x hx
  have hs := hk _ (K.proj_mem x)
  have hg := isHermitian_iff_isSymm.mp (symPart_isHermitian (toMat x))
  have h1 := real_tilt_endpoint hd (endpointMatrix K x) _ _ _ _ (hs.smul _) hg (endpoint_norm K x hn) he
  refine ⟨(d:ℝ)/‖K.proj x‖,p/2,by positivity,by positivity,h1.trans (Real.exp_le_exp.mpr ?_)⟩
  rw [endpoint_inner K x hs,mul_pow σ,hσ,
    show σ*(p/2)*(σ*T) = p*T/2 by rw [mul_mul_mul_comm,← sq,hσ];ring]
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  field_simp
  linarith [mul_le_mul_of_nonneg_left hl hp]

/-- The two endpoint tests give a polynomial escape bound for the real
cutoff in the pilot process once the shifted exceptions are small.
Paper: Successive sections, Section 4, control of the omitted tail. -/
theorem escape_of_good (hd : 2 ≤ d) (hp : 80 ≤ Real.log d)
    (K : SectionCone (MatE d)) (hk : ∀ x ∈ K, (toMat x).IsSymm)
    {T : ℝ} (ht : T ≠ 0) {D : Set (MatE d)} (hD : MeasurableSet D)
    (hb : shiftedException T D + shiftedException (-T) D ≤ 1/(2*(d:ℝ)^8))
    (h : ∀ x ∈ D, GoodEndpoint K T (Real.log d) 1 x ∧ GoodEndpoint K T (Real.log d) (-1) x) :
    escapeProbability K T ≤ 1/(d:ℝ)^8 := by
  have hd' : 0 < d := by omega
  have hD' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (0:ℝ) < d := by linarith
  have h1 := endpointTest_of_good hd' K hk (show 0 ≤ Real.log d by linarith)
    (by norm_num : (1:ℝ)^2 = 1) (D := D) (fun x hx => (h x hx).1)
  have h2 := endpointTest_of_good hd' K hk (show 0 ≤ Real.log d by linarith)
    (by norm_num : (-1:ℝ)^2 = 1) (D := D) (fun x hx => (h x hx).2)
  rw [one_mul] at h1
  rw [neg_one_mul] at h2
  refine (escapeProbability_bound K ht hD (Real.exp_pos _).le h1 h2).trans ?_
  have hu : Real.exp (-(Real.log d)^2/8) ≤ 1/(d:ℝ)^10 := by
    rw [one_div,← Real.exp_log (by positivity : (0:ℝ)<d^10),← Real.exp_neg,
      Real.exp_le_exp,Real.log_pow]
    norm_num
    nlinarith
  refine (add_le_add hb (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  field_simp
  nlinarith

end PilotWidth
end EllipsoidFitting.CriticalCLT
