import roadmap.ellipsoid_clt_level_pair

/-!
# Second moments and Gaussian translation at an arbitrary level

An explicit second moment for the shifted quadratic form controls
the truncated loss. The level changes only its linear coefficient.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow
open PilotWidth (ProbePair pairLaw)
variable {d : ℕ} (θ : ℝ)

/-! ## Pairing and truncated losses -/

open private RowVariation.centered_shift from roadmap.ellipsoid_clt_row_second

/-- Pairing used by the truncated one-row loss. -/
def pairing (x : MatE d) (g : Fin d → ℝ) := ⟪ofMat (row θ g),x⟫

theorem pairing_eq (x : MatE d) (g : Fin d → ℝ) :
    pairing θ x g = (Real.sqrt 2*d)⁻¹ * (g ⬝ᵥ (toMat x *ᵥ g) - (toMat x).trace +
      (θ/(d:ℝ))*(toMat x).trace) := by
  rw [pairing, real_inner_comm, inner_ofMat, frobInner_comm, row_inner]
  ring

/-- Exact level dependence in the second moment.
Paper: Coupling the pilot dimensions, Section 2. -/
theorem pairing_second (x : MatE d) (hx : (toMat x).IsHermitian) :
    Integrable (fun g => pairing θ x g ^ 2) (standardPointLaw d) ∧
    (∫ g, pairing θ x g ^ 2 ∂standardPointLaw d) =
      (‖x‖^2 + (θ^2/2)*((toMat x).trace / (d:ℝ))^2) / (d:ℝ)^2 := by
  let f := fun g => g ⬝ᵥ (toMat x *ᵥ g) - (toMat x).trace
  have hf : Integrable f (stdGaussianPi d) := by
    simpa only [pow_one] using integrable_quadForm_centered_pow hx (j := 1) (by norm_num)
  have hi := RowVariation.centered_shift hf (integrable_quadForm_centered_pow hx (j := 2) (by norm_num))
    (quadForm_centered_moments hx).1 (Real.sqrt 2*d)⁻¹ ((θ/(d:ℝ))*(toMat x).trace)
  have he : (∫ g, f g^2 ∂stdGaussianPi d) = 2*‖x‖^2 := by
    have h := (quadForm_centered_moments hx).2
    have hn : ‖x‖^2 = ∑ i, ∑ j, (toMat x i j)^2 := by
      have hh := norm_sq_ofMat (toMat x)
      rw [ofMat_toMat, frobInner_eq_sum] at hh
      simpa only [sq] using hh
    rw [hn]
    exact h
  simp_rw [pairing_eq]
  refine ⟨hi.1,hi.2.trans ?_⟩
  rw [he, inv_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_inv]
  ring

theorem pairing_second_bound (hd : 0 < d) (x : MatE d) (hx : (toMat x).IsHermitian) :
    (∫ g, pairing θ x g ^ 2 ∂standardPointLaw d) ≤
      (1+θ^2/(2*(d:ℝ))) * ‖x‖^2 / (d:ℝ)^2 := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht := trace_sq_le_frob (toMat x)
  rw [← norm_sq_ofMat, ofMat_toMat] at ht
  rw [(pairing_second θ x hx).2]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg θ)]

variable (K : SectionCone (MatE d))

/-- Pointwise truncated loss in response to the original Gaussian vector g. -/
def truncated (T : ℝ) (x : MatE d) (g : Fin d → ℝ) :=
  K.drop T x (ofMat (row θ g))

theorem truncated_measurable (T : ℝ) :
    Measurable (fun p : MatE d × (Fin d → ℝ) => truncated θ K T p.1 p.2) := by
  have ha : Measurable (fun g : Fin d → ℝ => ofMat (row θ g)) := by
    unfold ofMat row vecMulVec
    fun_prop
  have hb : Measurable (fun p : MatE d × (Fin d → ℝ) =>
      (p.1, ofMat (row θ p.2))) := measurable_fst.prodMk (ha.comp measurable_snd)
  simpa only [Function.comp_def, truncated] using (K.drop_continuous T).measurable.comp hb

theorem truncated_pointwise (hd : 0 < d) {T : ℝ} (hT : 0 ≤ T) (x : MatE d)
    (hx : (toMat (K.proj x)).IsHermitian) :
    Integrable (fun g => truncated θ K T x g ^ 2) (standardPointLaw d) ∧
    (∫ g, truncated θ K T x g ^ 2 ∂standardPointLaw d) ≤
      (T^2*(1+θ^2/(2*(d:ℝ)))/(d:ℝ)^2)*K.energy x := by
  have hi := ((pairing_second θ _ hx).1).const_mul (T^2)
  have he (g : Fin d → ℝ) : truncated θ K T x g ^ 2 ≤ T^2*pairing θ (K.proj x) g ^ 2 := by
    obtain ⟨ha,hb⟩ := K.drop_bounds hT x (ofMat (row θ g))
    simpa only [pairing, truncated, mul_pow, sq_abs] using pow_le_pow_left₀ ha hb 2
  have hm : Measurable (truncated θ K T x) := by
    simpa only [Function.comp_def] using (truncated_measurable θ K T).comp
      (show Measurable (fun g : Fin d → ℝ => (x,g)) from measurable_const.prodMk measurable_id)
  have h := hi.mono_nonneg (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) (.of_forall he)
  refine ⟨h, (integral_mono h hi he).trans ?_⟩
  rw [integral_const_mul, K.energy_eq]
  exact (mul_le_mul_of_nonneg_left (pairing_second_bound θ hd _ hx)
    (sq_nonneg T)).trans_eq (by ring)

/-- Averaging over the probe first retains the pointwise second-moment
bound. The law may also be that of a perturbed Gaussian objective.
Paper: Successive sections, Sections 4–5, truncated losses in (7) and (12). -/
theorem truncated_second (hd : 0 < d) {T : ℝ} (hT : 0 ≤ T)
    (hs : ∀ x ∈ K, (toMat x).IsHermitian)
    {μ : Measure (MatE d)} [IsProbabilityMeasure μ] (hi : Integrable K.energy μ) :
    let D := fun g => ∫ x, truncated θ K T x g ∂μ
    Integrable (fun g => D g ^ 2) (standardPointLaw d) ∧
    (∫ g, D g ^ 2 ∂standardPointLaw d) ≤
      (T^2*(1+θ^2/(2*(d:ℝ)))/(d:ℝ)^2)*(∫ x, K.energy x ∂μ) := by
  let C := T^2*(1+θ^2/(2*(d:ℝ)))/(d:ℝ)^2
  let F := fun p : MatE d × (Fin d → ℝ) => truncated θ K T p.1 p.2
  let ν := standardPointLaw d
  have hm : Measurable F := truncated_measurable θ _ _
  have hp (x : MatE d) := truncated_pointwise θ K hd hT x (hs _ (K.proj_mem x))
  have hm2 : Measurable (fun p => F p ^ 2) := hm.pow_const 2
  have hB : Integrable (fun x => ∫ g, F (x,g)^2 ∂ν) μ :=
    (hi.const_mul C).mono_nonneg
      (hm2.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable
      (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) (.of_forall fun x => (hp x).2)
  have h2 : Integrable (fun p => F p ^ 2) (μ.prod ν) := by
    refine (integrable_prod_iff hm2.aestronglyMeasurable).mpr
      ⟨.of_forall fun x => (hp x).1,?_⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact hB
  have h1 : Integrable F (μ.prod ν) :=
    ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr h2).integrable (by norm_num)
  have hj : ∀ᵐ g ∂ν, (∫ x, F (x,g) ∂μ)^2 ≤ ∫ x, F (x,g)^2 ∂μ := by
    filter_upwards [h1.prod_left_ae, h2.prod_left_ae] with g hg hg2
    exact (convexOn_pow 2).map_integral_le (by fun_prop) isClosed_Ici
      (.of_forall fun x => (K.drop_bounds hT x _).1) hg hg2
  have hD := h2.integral_prod_right.mono_nonneg
    ((h1.integral_prod_right.aestronglyMeasurable.aemeasurable.pow_const 2).aestronglyMeasurable)
    (.of_forall fun _ => sq_nonneg _) hj
  refine ⟨hD,(integral_mono_ae hD h2.integral_prod_right hj).trans ?_⟩
  rw [← integral_prod_symm _ h2, integral_prod _ h2, ← integral_const_mul]
  exact integral_mono hB (hi.const_mul C) (fun x => (hp x).2)


def loss (T : ℝ) (g : Fin d → ℝ) :=
  ∫ x, truncated θ K T x g ∂stdGaussian (MatE d)

/-! ## Translation on raw Gaussian coordinates -/

theorem row_symm (g : Fin d → ℝ) : (row θ g).IsSymm := by
  unfold row
  exact ((show (vecMulVec g g).IsSymm from transpose_vecMulVec g g).sub
    (isSymm_one.smul _)).smul _

def shift (T : ℝ) (p : ProbePair d) := p.2 - T • rowVector θ p.1

theorem shift_continuous (T : ℝ) : Continuous (shift (d := d) θ T) := by
  unfold shift
  exact continuous_snd.sub ((continuous_const (y := T)).smul ((continuous_rowVector θ).comp continuous_fst))

def weight (T : ℝ) (g : Fin d → ℝ) (x : MatE d) :=
  Real.exp (-(T*⟪rowVector θ g,x⟫) - T^2*‖rowVector θ g‖^2/2)

theorem weight_continuous (T : ℝ) : Continuous (fun p : ProbePair d => weight θ T p.1 p.2) := by
  have h := continuous_rowVector (d := d) θ
  unfold weight
  fun_prop

open private RowVariation.raw_shift RowVariation.raw_integral RowVariation.arr
  RowVariation.symm_sq from roadmap.ellipsoid_clt_row_gaussian

open private PilotWidth.probe_map from roadmap.ellipsoid_clt_row_escape

theorem weight_eq (T : ℝ) (g : Fin d → ℝ) (x : MatE d) :
    weight θ T g x = Real.exp (rowWeight θ (symPart (toMat x)) T g) := by
  unfold weight rowWeight rowPair rowVector
  rw [norm_sq_ofMat,real_inner_comm,inner_ofMat,frobInner_comm _ (symPart _)]
  exact congrArg (fun t => Real.exp (-(T*t)-_))
    (frobInner_symPart (toMat x) (row_symm θ g)).symm

private def embed (y : Fin d → Fin d → ℝ) := ofMat (Matrix.of y)

private theorem shift_embed (T : ℝ) (g : Fin d → ℝ) (y : Fin d → Fin d → ℝ) :
    embed y - T • rowVector θ g = embed (y + RowVariation.arr ((-T) • row θ g)) := by
  rw [sub_eq_add_neg,← neg_smul]
  rfl

private theorem weight_embed (T : ℝ) (g : Fin d → ℝ) (y : Fin d → Fin d → ℝ) :
    let A := (-T) • row θ g
    Real.exp (mdot (RowVariation.arr A) y - msq (RowVariation.arr A)/2) =
      weight θ T g (embed y) := by
  intro A
  have h1 : mdot (RowVariation.arr A) y = frobInner A (Matrix.of y) := by
    rw [frobInner_eq_sum]; rfl
  have h2 : frobInner A A = T^2*frobInner (row θ g) (row θ g) := by
    unfold A
    rw [frobInner_smul_left,frobInner_comm,frobInner_smul_left]
    ring
  rw [RowVariation.symm_sq,h1,h2,weight,rowVector,norm_sq_ofMat,real_inner_comm,
    inner_ofMat,embed,toMat_ofMat]
  unfold A
  rw [frobInner_smul_left,neg_mul,frobInner_comm]

private theorem probe_integral {f : MatE d → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂stdGaussian (MatE d)) = ∫ y, f (embed y) ∂matGauss d d := by
  have h := PilotWidth.probe_map d
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem probe_translate (T : ℝ) (g : Fin d → ℝ) {f : MatE d → ℝ} (hf : Measurable f) :
    (∫ x, f (x-T • rowVector θ g) ∂stdGaussian (MatE d)) =
      ∫ x, weight θ T g x * f x ∂stdGaussian (MatE d) := by
  have hw : Measurable (weight θ T g) := by unfold weight;fun_prop
  have hf' : Measurable (fun x => f (x-T • rowVector θ g)) :=
    hf.comp (by fun_prop : Measurable (fun x : MatE d => x-T • rowVector θ g))
  have he : Measurable (@embed d) := (PilotWidth.probe_map d).measurable
  rw [probe_integral hf',probe_integral (f := fun x => weight θ T g x * f x) (hw.mul hf)]
  simp_rw [shift_embed]
  refine (RowVariation.raw_shift (RowVariation.arr ((-T) • row θ g))
    (hf.comp he)).trans ?_
  simp only [Function.comp_apply,weight_embed,smul_eq_mul]

theorem weight_normalized (T : ℝ) (g : Fin d → ℝ) :
    (∫ x, weight θ T g x ∂stdGaussian (MatE d)) = 1 := by
  simpa using (probe_translate θ T g (f := fun _ => 1) measurable_const).symm

theorem weight_integrable (T : ℝ) :
    Integrable (fun p : ProbePair d => weight θ T p.1 p.2) (pairLaw d) := by
  refine (integrable_prod_iff (weight_continuous θ T).aestronglyMeasurable).mpr
    ⟨.of_forall fun g => Integrable.of_integral_ne_zero (by rw [weight_normalized];norm_num),?_⟩
  have hn (g : Fin d → ℝ) (x : MatE d) : 0 ≤ weight θ T g x := (Real.exp_pos _).le
  simp_rw [Real.norm_of_nonneg (hn _ _),weight_normalized]
  exact integrable_const _


end EllipsoidFitting.CriticalCLT.Level
