import roadmap.ellipsoid_clt_row_inversion

/-!
# Translating the truncated characteristic decrement

Test the finite ray formula with the complex exponential of the
energy. Its derivative has constant modulus, so the integrated
positive speeds from the width estimate supply all absolute
integrability statements for the characteristic calculation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open TighterWindow RowVariation

variable {d : ℕ}

open private RowVariation.raw_shift RowVariation.arr from roadmap.ellipsoid_clt_row_gaussian
open private RowVariation.integral_truncated from roadmap.ellipsoid_clt_row_variation
open private PilotWidth.probe_map PilotWidth.embed PilotWidth.weight_embed
  PilotWidth.shift_embed from roadmap.ellipsoid_clt_row_escape
open private PilotWidth.speed PilotWidth.speed_int PilotWidth.rise PilotWidth.rise_continuous
  PilotWidth.weight_L2 PilotWidth.rise_L2 PilotWidth.translatedSpeed PilotWidth.translatedSpeed_pair
  PilotWidth.translatedSpeed_full PilotWidth.translatedSpeed_nonneg PilotWidth.probeTime
  PilotWidth.pairedPart_ae from roadmap.ellipsoid_clt_row_average

/-! ## Complex change of Gaussian density -/

private theorem complex_probe {f : MatE d → ℂ} (hf : Measurable f) :
    (∫ x, f x ∂stdGaussian (MatE d)) = ∫ y, f (PilotWidth.embed y) ∂matGauss d d := by
  have h := PilotWidth.probe_map d
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem complex_translate (T : ℝ) (g : Fin d → ℝ) {f : MatE d → ℂ} (hf : Measurable f) :
    (∫ x, f (x-T • rowVector g) ∂stdGaussian (MatE d)) =
      ∫ x, (weight T g x:ℂ) * f x ∂stdGaussian (MatE d) := by
  have hw : Measurable (weight T g) := by unfold weight;fun_prop
  have hf' : Measurable (fun x => f (x-T • rowVector g)) :=
    hf.comp (by fun_prop : Measurable (fun x : MatE d => x-T • rowVector g))
  have he : Measurable (@PilotWidth.embed d) := (PilotWidth.probe_map d).measurable
  rw [complex_probe hf',complex_probe (f := fun x => (weight T g x:ℂ)*f x)
    ((Complex.measurable_ofReal.comp hw).mul hf)]
  simp_rw [PilotWidth.shift_embed]
  refine (RowVariation.raw_shift (RowVariation.arr ((-T) • pilotRowDirection g))
    (hf.comp he)).trans ?_
  simp only [Function.comp_apply,PilotWidth.weight_embed,Complex.real_smul]

theorem norm_phase (a x : ℝ) : ‖phase a x‖ = 1 := by simp [phase,Complex.norm_exp]

variable (K : SectionCone (MatE d))

def probePhase (u : ℝ) (x : MatE d) := phase (u/d) (K.energy x)

theorem probePhase_continuous (u : ℝ) : Continuous (probePhase K u) :=
  (phase_continuous _).comp K.continuous_energy

theorem probePhase_norm (u : ℝ) (x : MatE d) : ‖probePhase K u x‖ = 1 := norm_phase _ _

private theorem phase_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) {x : Ω → MatE d} (hx : Measurable x) (u : ℝ) :
    Integrable (fun p => probePhase K u (x p)*(f p:ℂ)) μ := by
  refine hf.norm.mono' ((((probePhase_continuous K u).measurable.comp hx).mul
    (Complex.measurable_ofReal.comp hf.aemeasurable.measurable_mk)).aestronglyMeasurable.congr ?_)
    (.of_forall fun p => by rw [norm_mul,probePhase_norm,one_mul,Complex.norm_real])
  filter_upwards [hf.aemeasurable.ae_eq_mk] with p hp
  simp [hp]

/-! ## Finite rays for the characteristic function -/

def phaseDrop (u T : ℝ) (g : Fin d → ℝ) (x : MatE d) :=
  probePhase K u x - phase (u/d) (K.energy x - 2*K.drop T x (rowVector g))

def phaseFactor (d : ℕ) (u : ℝ) : ℂ := 2*((u/d:ℝ):ℂ)*Complex.I

private def phaseRise (u : ℝ) (g : Fin d → ℝ) (σ : ℝ) (x : MatE d) :=
  probePhase K u x * (PilotWidth.rise K g σ x:ℂ)

private def phaseSpeed (u : ℝ) (g : Fin d → ℝ) (x : MatE d) (t : ℝ) :=
  phaseRise K u g 1 (x-t • rowVector g) + phaseRise K u g (-1) (x-(-t) • rowVector g)

private theorem phaseRise_continuous (u : ℝ) (g : Fin d → ℝ) (σ : ℝ) :
    Continuous (phaseRise K u g σ) :=
  (probePhase_continuous K u).mul (Complex.continuous_ofReal.comp (PilotWidth.rise_continuous K g σ))

private theorem phaseSpeed_continuous (u : ℝ) (g : Fin d → ℝ) :
    Continuous (fun p : MatE d × ℝ => phaseSpeed K u g p.1 p.2) := by
  have h := phaseRise_continuous K u g
  unfold phaseSpeed
  fun_prop

private theorem phaseDrop_ray (u : ℝ) (g : Fin d → ℝ) (x : MatE d) {T : ℝ} (ht : 0 ≤ T) :
    phaseDrop K u T g x = phaseFactor d u*(∫ t in Ioc 0 T, phaseSpeed K u g x t) := by
  let a := rowVector g
  let f := fun t : ℝ => K.energy (x+t • a)
  let D := fun t : ℝ => 2*⟪a,K.proj (x+t • a)⟫
  let F := phaseDeriv (u/d)
  have he := RowVariation.integral_truncated (K.energy_deriv x a) (K.energy_tangent x a)
    (phase_hasDerivAt (u/d)) (phaseDeriv_continuous _) ht
  have hh (q : ℝ) : max (2*q) 0 = 2*max q 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num),mul_zero]
  have h1 (t : ℝ) : descending f D F t =
      phaseFactor d u*phaseRise K u g (-1) (x-(-t) • rowVector g) := by
    simp only [descending,f,D,F,phaseFactor,phaseRise,probePhase,phaseDeriv,PilotWidth.rise,
      neg_smul,sub_neg_eq_add,neg_one_mul,← mul_neg,hh,a,Complex.real_smul,Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  have h2 (t : ℝ) : descending (fun s => f (-s)) (fun s => -D (-s)) F t =
      phaseFactor d u*phaseRise K u g 1 (x-t • rowVector g) := by
    simp only [descending,f,D,F,phaseFactor,phaseRise,probePhase,phaseDeriv,PilotWidth.rise,
      neg_neg,neg_smul,sub_eq_add_neg,one_mul,hh,a,Complex.real_smul,Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  have hi (σ z : ℝ) : IntegrableOn (fun t : ℝ => phaseRise K u g σ (x-(z*t) • a)) (Ioc 0 T) :=
    ((phaseRise_continuous K u g σ).comp
      (show Continuous (fun t : ℝ => x-(z*t) • a) by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi1 := (hi 1 1).const_mul (phaseFactor d u)
  have hi2 := (hi (-1) (-1)).const_mul (phaseFactor d u)
  simp only [one_mul,neg_one_mul,a] at hi1 hi2
  have hi' : K.energy x - 2*K.drop T x (rowVector g) = sInf (f '' Icc (-T) T) := by
    unfold SectionCone.drop f a
    ring
  rw [phaseDrop,probePhase,hi',← integral_const_mul]
  unfold phaseSpeed
  simp_rw [mul_add]
  rw [integral_add hi1 hi2,add_comm]
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht] at he
  simp only [zero_smul,add_zero] at he
  change (∫ t in Ioc 0 T, descending f D F t) +
    (∫ t in Ioc 0 T, descending (fun s => f (-s)) (fun s => -D (-s)) F t) = _ at he
  simp_rw [h1,h2] at he
  exact he.symm

/-! ## Integrability on the translated interval -/

private theorem phaseSpeed_int (u : ℝ) (g : Fin d → ℝ) {T : ℝ} (ht : 0 ≤ T) :
    Integrable (fun p : MatE d × ℝ => phaseSpeed K u g p.1 p.2) (PilotWidth.probeTime d T) := by
  refine (PilotWidth.speed_int K ht g).1.mono' (phaseSpeed_continuous K u g).aestronglyMeasurable
    (.of_forall fun p => ?_)
  refine (norm_add_le _ _).trans ?_
  simp only [phaseRise,norm_mul,probePhase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    PilotWidth.speed,SectionCone.ray,PilotWidth.rise]
  simp [show ∀ a : ℝ, |max a 0| = max a 0 from fun _ => abs_of_nonneg (le_max_right _ _)]

private theorem phaseSpeed_translate (u : ℝ) (g : Fin d → ℝ) (t : ℝ)
    (hi : Integrable (fun x => PilotWidth.speed K g x t) (stdGaussian (MatE d))) :
    (∫ x, phaseSpeed K u g x t ∂stdGaussian (MatE d)) =
      ∫ x, probePhase K u x*(PilotWidth.translatedSpeed K g x t:ℂ) ∂stdGaussian (MatE d) := by
  have hr (s σ : ℝ) (hle : ∀ x, PilotWidth.rise K g σ (x-s • rowVector g) ≤
      PilotWidth.speed K g x t) :
      Integrable (fun x => phaseRise K u g σ (x-s • rowVector g)) (stdGaussian (MatE d)) := by
    have hf := phaseRise_continuous K u g σ
    refine hi.mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [phaseRise,norm_mul,probePhase_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ PilotWidth.rise K g σ (x-s • rowVector g) from le_max_right _ _)]
    exact hle x
  have ht (s σ : ℝ) :
      Integrable (fun x => (weight s g x:ℂ)*phaseRise K u g σ x) (stdGaussian (MatE d)) := by
    have hh := phase_int K ((PilotWidth.weight_L2 g s).integrable_mul
      (PilotWidth.rise_L2 K g σ)) measurable_id u
    refine hh.congr (.of_forall fun x => ?_)
    simp only [Pi.mul_apply,id_eq,Complex.ofReal_mul,phaseRise]
    ring
  have h1 := hr t 1 (fun x => by
    simp only [PilotWidth.rise,PilotWidth.speed,SectionCone.ray,one_mul,neg_zero,zero_mul,
      Real.exp_zero]
    exact le_add_of_nonneg_right (le_max_right _ _))
  have h2 := hr (-t) (-1) (fun x => by
    simp only [PilotWidth.rise,PilotWidth.speed,SectionCone.ray,one_mul,neg_zero,zero_mul,
      Real.exp_zero,neg_one_mul,neg_smul,smul_neg,inner_neg_left]
    exact le_add_of_nonneg_left (le_max_right _ _))
  unfold phaseSpeed
  rw [integral_add h1 h2,complex_translate _ _ (phaseRise_continuous K u g 1).measurable,
    complex_translate _ _ (phaseRise_continuous K u g (-1)).measurable,
    ← integral_add (ht t 1) (ht (-t) (-1))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [PilotWidth.translatedSpeed,phaseRise,Complex.ofReal_mul,Complex.ofReal_add]
  ring

private theorem phaseDrop_mean (u : ℝ) (g : Fin d → ℝ) {T : ℝ} (ht : 0 ≤ T) :
    (∫ x, phaseDrop K u T g x ∂stdGaussian (MatE d)) = phaseFactor d u *
      ∫ p : MatE d × ℝ, probePhase K u p.1*(PilotWidth.translatedSpeed K g p.1 p.2:ℂ)
        ∂PilotWidth.probeTime d T := by
  have hi := phaseSpeed_int K u g ht
  have hj := phase_int K (PilotWidth.translatedSpeed_pair K ht g).1 measurable_fst u
  simp_rw [fun x => phaseDrop_ray K u g x ht]
  rw [integral_const_mul,← integral_prod _ hi,integral_prod_symm _ hi,integral_prod_symm _ hj]
  congr 1
  exact integral_congr_ae ((PilotWidth.speed_int K ht g).1.prod_left_ae.mono
    (fun t ht' => phaseSpeed_translate K u g t ht'))

/-! ## Integrating the fresh row -/

def pairedMean (T : ℝ) (x : MatE d) := ∫ t in Ioc 0 T, pairedPart K x t

theorem pairedMean_int {T : ℝ} (ht : 0 ≤ T) :
    Integrable (pairedMean K T) (stdGaussian (MatE d)) :=
  (pairedPart_integrable K ht).integral_prod_left

theorem pairedMean_nonneg (T : ℝ) (x : MatE d) : 0 ≤ pairedMean K T x := by
  apply integral_nonneg
  intro t
  have h (X G : Mat d) (s : ℝ) : 0 ≤ (rowPart X G s).re := by
    have he : rowPart X G s =
        ((∫ g, Real.exp (rowWeight G s g)*max (rowPair X g) 0 ∂standardPointLaw d : ℝ):ℂ) := by
      rw [rowPart,weightedPart,← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun _ => by simp only [Complex.ofReal_mul,Complex.ofReal_exp])
    rw [he,Complex.ofReal_re]
    exact integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  rw [pairedPart,Complex.add_re]
  exact add_nonneg (h _ _ _) (h _ _ _)

theorem averaged_phaseDrop (u : ℝ) {T : ℝ} (ht : 0 ≤ T) :
    (∫ g, (∫ x, phaseDrop K u T g x ∂stdGaussian (MatE d)) ∂standardPointLaw d) =
      phaseFactor d u * ∫ x, probePhase K u x*(pairedMean K T x:ℂ) ∂stdGaussian (MatE d) := by
  have hi := phase_int K (PilotWidth.translatedSpeed_full K ht)
    (measurable_fst.comp measurable_snd) u
  have hj := phase_int K (pairedPart_integrable K ht) measurable_fst u
  simp_rw [fun g => phaseDrop_mean K u g ht]
  rw [integral_const_mul]
  congr 1
  refine Eq.trans ?_ (show (∫ p : MatE d × ℝ,
      probePhase K u p.1*(pairedPart K p.1 p.2:ℂ) ∂PilotWidth.probeTime d T) = _ from ?_)
  · refine (integral_prod _ hi).symm.trans ((integral_prod_symm _ hi).trans ?_)
    simp only [Function.comp_apply]
    refine integral_congr_ae ?_
    filter_upwards [PilotWidth.pairedPart_ae K ht] with p hp
    rw [hp,integral_const_mul,integral_complex_ofReal]
  rw [integral_prod _ hj]
  simp_rw [integral_const_mul,integral_complex_ofReal]
  rfl

/-! ## Escaping rays cost at most twice their probability -/

open private PilotWidth.boundary_meas PilotWidth.boundary_measurable from roadmap.ellipsoid_clt_row_tail

private theorem phaseDrop_cont (u T : ℝ) :
    Continuous (fun p : (Fin d → ℝ) × MatE d => phaseDrop K u T p.1 p.2) := by
  have hd : Continuous (fun p : (Fin d → ℝ) × MatE d => K.drop T p.2 (rowVector p.1)) := by
    simpa only [Function.comp_def] using (K.drop_continuous T).comp
      (show Continuous (fun p : (Fin d → ℝ) × MatE d => (p.2,rowVector p.1)) from
        continuous_snd.prodMk (continuous_rowVector.comp continuous_fst))
  have hm : Continuous (fun p : (Fin d → ℝ) × MatE d => K.energy p.2 - 2*K.drop T p.2 (rowVector p.1)) :=
    (K.continuous_energy.comp continuous_snd).sub (continuous_const.mul hd)
  exact ((probePhase_continuous K u).comp continuous_snd).sub ((phase_continuous _).comp hm)

theorem phaseDrop_int (u T : ℝ) :
    Integrable (fun p : (Fin d → ℝ) × MatE d => phaseDrop K u T p.1 p.2) (pairLaw d) := by
  have hc := phaseDrop_cont K u T
  refine Integrable.of_bound hc.aestronglyMeasurable 2 (.of_forall fun p => ?_)
  exact (norm_sub_le _ _).trans (by rw [probePhase_norm,norm_phase];norm_num)

private theorem phaseDrop_section (u T : ℝ) (g : Fin d → ℝ) :
    Integrable (phaseDrop K u T g) (stdGaussian (MatE d)) := by
  have hc : Continuous (phaseDrop K u T g) := by
    simpa only [Function.comp_def] using (phaseDrop_cont K u T).comp (show Continuous (fun x : MatE d => (g,x)) from
      continuous_const.prodMk continuous_id)
  refine Integrable.of_bound hc.aestronglyMeasurable 2 (.of_forall fun p => ?_)
  exact (norm_sub_le _ _).trans (by rw [probePhase_norm,norm_phase];norm_num)

theorem probePhase_int (u : ℝ) : Integrable (probePhase K u) (stdGaussian (MatE d)) :=
  Integrable.of_bound (probePhase_continuous K u).aestronglyMeasurable 1
    (.of_forall fun x => (probePhase_norm K u x).le)

private theorem phaseDrop_remainder (u : ℝ) {T : ℝ} (ht : 0 ≤ T) (g : Fin d → ℝ) :
    ‖rankOneStep K u g - K.characteristic (u/d) +
      ∫ x, phaseDrop K u T g x ∂stdGaussian (MatE d)‖ ≤
        2*(stdGaussian (MatE d)).real (boundary K T g) := by
  let A := K.cut (rowVector g)
  have hm := PilotWidth.boundary_meas K T g
  have hi := probePhase_int A u
  have hj := probePhase_int K u
  change ‖(∫ x, probePhase A u x ∂stdGaussian (MatE d)) -
      (∫ x, probePhase K u x ∂stdGaussian (MatE d)) + _‖ ≤ _
  have hk : Integrable (fun x => probePhase A u x - probePhase K u x) (stdGaussian (MatE d)) := hi.sub hj
  rw [← integral_sub hi hj,← integral_add hk (phaseDrop_section K u T g)]
  have hf := (integrable_const (μ := stdGaussian (MatE d)) (2:ℝ)).indicator hm
  refine (norm_integral_le_of_norm_le hf (.of_forall fun x => ?_)).trans_eq ?_
  · simp only [phaseDrop,sub_add_sub_cancel]
    by_cases hx : x ∈ boundary K T g
    · rw [indicator_of_mem hx]
      exact (norm_sub_le _ _).trans (by rw [probePhase_norm,norm_phase];norm_num)
    rw [indicator_of_notMem hx,K.drop_eq_of_not_escapes ht x (rowVector g) hx,sub_sub_cancel]
    exact (show ‖probePhase A u x-probePhase A u x‖ ≤ 0 by simp)
  rw [integral_indicator_const _ hm,smul_eq_mul,mul_comm]

/-- Averaging the phase-weighted projection loss over ordinary probes
gives the characteristic decrement up to the escape probability.
Paper: Successive sections, Section 1, equation (3). -/
theorem rankOneStep_approx (u : ℝ) {T : ℝ} (ht : 0 ≤ T) :
    ‖(∫ g, rankOneStep K u g ∂standardPointLaw d) - K.characteristic (u/d) +
      phaseFactor d u * (∫ x, probePhase K u x*(pairedMean K T x:ℂ) ∂stdGaussian (MatE d))‖ ≤
      2*escapeProbability K T := by
  let μ := standardPointLaw d
  let ν := stdGaussian (MatE d)
  let F := fun g => (∫ x, phaseDrop K u T g x ∂ν)
  have hi : Integrable F μ := (phaseDrop_int K u T).integral_prod_left
  have hj : Integrable (fun g => rankOneStep K u g - K.characteristic (u/d)) μ :=
    (rankOneStep_integrable K u).sub (integrable_const (K.characteristic (u/d)))
  let A := {p : (Fin d → ℝ) × MatE d | p.2 ∈ boundary K T p.1}
  have hm : MeasurableSet A := PilotWidth.boundary_measurable K T
  have hh : Integrable (fun g => ν.real (boundary K T g)) μ := by
    have hf := (integrable_const (μ := μ.prod ν) (1:ℝ)).indicator hm
    refine hf.integral_prod_left.congr (.of_forall fun g => ?_)
    exact integral_indicator_one (μ := ν) (PilotWidth.boundary_meas K T g)
  have hu := norm_integral_le_of_norm_le (hh.const_mul 2) (.of_forall (phaseDrop_remainder K u ht))
  unfold F ν μ at hi
  rw [integral_add hj hi,integral_sub (rankOneStep_integrable K u) (integrable_const _),
    integral_const,probReal_univ,one_smul,averaged_phaseDrop K u ht,integral_const_mul] at hu
  rw [escapeProbability_eq]
  exact hu

end EllipsoidFitting.CriticalCLT.PilotWidth
