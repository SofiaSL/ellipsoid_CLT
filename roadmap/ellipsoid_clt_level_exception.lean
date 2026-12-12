import roadmap.ellipsoid_clt_level_density

/-!
# Errors from omitting the exceptional event

The tangent inequality bounds each descending speed before the
Gaussian translation. Truncating that slope bounds its mean on the
omitted event using the level-dependent row variance.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real Matrix
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow
open PilotWidth (ProbePair pairLaw)

variable {d : ℕ} (θ : ℝ)

variable (K : SectionCone (MatE d))

/-! ## A bound on the initial slope -/

private def pairingSq (p : ProbePair d) := pairing θ (K.proj p.2) p.1 ^ 2

private theorem pairingSq_int (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).IsHermitian) :
    Integrable (pairingSq θ K) (pairLaw d) ∧
      (∫ p, pairingSq θ K p ∂pairLaw d) ≤ 1+θ^2/(2*(d:ℝ)) := by
  have hm : Continuous (pairingSq θ K) := by
    have h := continuous_rowVector (d := d) θ
    have h' := K.continuous_proj
    change Continuous (fun p : ProbePair d => ⟪rowVector θ p.1,K.proj p.2⟫^2)
    fun_prop
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  let C := (1+θ^2/(2*(d:ℝ)))/(d:ℝ)^2
  have hb (x) : (∫ g, pairingSq θ K (g,x) ∂standardPointLaw d) ≤ C*‖x‖^2 := by
    apply (pairing_second_bound θ hd (K.proj x) (hs _ (K.proj_mem x))).trans
    unfold C
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (K.proj_norm_le x) 2) (by positivity)) (by positivity)
  have hi := (integrable_norm_sq_matE.const_mul C).mono_nonneg
    (hm.stronglyMeasurable.integral_prod_left' (μ := standardPointLaw d)).aestronglyMeasurable
    (.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)) (.of_forall hb)
  have hu : Integrable (pairingSq θ K) (pairLaw d) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨.of_forall fun x => (pairing_second θ (K.proj x) (hs _ (K.proj_mem x))).1,?_⟩
    simp only [pairingSq,Real.norm_of_nonneg (sq_nonneg _)]
    exact hi
  refine ⟨hu,?_⟩
  rw [integral_prod_symm _ hu]
  refine (integral_mono hi (integrable_norm_sq_matE.const_mul C) hb).trans_eq ?_
  rw [integral_const_mul, integral_norm_sq_matE]
  exact div_mul_cancel₀ _ (by positivity : (d:ℝ)^2 ≠ 0)

private theorem slope_le (g : Fin d → ℝ) (x : MatE d) {t σ : ℝ} (ht : 0 ≤ t) (hσ : σ^2 = 1) :
    rise θ K g σ (shift θ (σ*t) (g,x)) ≤ |pairing θ (K.proj x) g| := by
  let a := σ • rowVector θ g
  have h : ⟪a,K.proj (x-t • a)⟫ ≤ ⟪a,K.proj x⟫ := by
    rcases ht.eq_or_lt with e|h
    · simp [← e]
    have h1 := K.energy_tangent x a (-t) 0
    have h2 := K.energy_tangent x a 0 (-t)
    simp only [zero_smul,add_zero,neg_smul,← sub_eq_add_neg,sub_zero,zero_sub,neg_neg] at h1 h2
    apply le_of_mul_le_mul_right _ h
    linarith
  unfold a at h
  rw [real_inner_smul_left,real_inner_smul_left,smul_smul,mul_comm t σ] at h
  refine max_le (h.trans ((le_abs_self _).trans ?_)) (abs_nonneg _)
  have e : |σ| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,hσ,one_pow])
  rw [abs_mul,e,one_mul]
  exact le_rfl

private def badRise (D : Set (MatE d)) (σ t : ℝ) (p : ProbePair d) :=
  weight θ (σ*t) p.1 p.2 *
    Dᶜ.indicator (rise θ K p.1 σ) p.2

private def majorant (D : Set (MatE d)) (σ t L : ℝ) (p : ProbePair d) :=
  pairingSq θ K p/L + {p | shift θ (σ*t) p ∉ D}.indicator (fun _ => L) p

private theorem majorant_int (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).IsHermitian)
    {D : Set (MatE d)} (hD : MeasurableSet D) (σ t : ℝ) {L : ℝ} (hL : 0 < L) :
    Integrable (majorant θ K D σ t L) (pairLaw d) ∧
      (∫ p, majorant θ K D σ t L p ∂pairLaw d) ≤
        (1+θ^2/(2*(d:ℝ)))/L + L*shiftedException θ (σ*t) D := by
  have hm : MeasurableSet {p | shift θ (σ*t) p ∉ D} := (shift_continuous θ _).measurable hD.compl
  obtain ⟨hi,hb⟩ := pairingSq_int θ K hd hs
  have hj := (integrable_const (μ := pairLaw d) L).indicator hm
  refine ⟨(hi.div_const L).fun_add hj,?_⟩
  unfold majorant
  rw [integral_add (hi.div_const L) hj,integral_div,integral_indicator_const _ hm,
    smul_eq_mul, mul_comm _ L]
  exact add_le_add (div_le_div_of_nonneg_right hb hL.le) le_rfl

/-! ## A shifted exceptional set for each sign -/

private theorem badRise_meas {D : Set (MatE d)} (hD : MeasurableSet D) (σ t : ℝ) :
    Measurable (badRise θ K D σ t) := by
  let U := {p : ProbePair d | p.2 ∉ D}
  have hu : MeasurableSet U := measurable_snd hD.compl
  have hm : Continuous (fun p : ProbePair d => rise θ K p.1 σ p.2) := by
    have h := continuous_rowVector (d := d) θ
    have h' := K.continuous_proj
    unfold rise
    fun_prop
  exact (weight_continuous θ _).measurable.mul (hm.measurable.indicator hu)

private theorem badRise_nonneg (D : Set (MatE d)) (σ t : ℝ) (p : ProbePair d) :
    0 ≤ badRise θ K D σ t p :=
  mul_nonneg (Real.exp_pos _).le (indicator_nonneg (fun _ _ => le_max_right _ _) _)

private theorem badRise_section {D : Set (MatE d)} (hD : MeasurableSet D)
    (σ t : ℝ) (g : Fin d → ℝ) :
    Integrable (fun x => badRise θ K D σ t (g,x)) (stdGaussian (MatE d)) :=
  (weight_L2 θ g _).integrable_mul ((rise_L2 θ K g σ).indicator hD.compl.nullMeasurableSet)

private theorem badRise_le {D : Set (MatE d)} (hD : MeasurableSet D)
    {σ t L : ℝ} (hσ : σ^2 = 1) (ht : 0 ≤ t) (hL : 0 < L)
    (g : Fin d → ℝ) (hi : Integrable (fun x => majorant θ K D σ t L (g,x)) (stdGaussian (MatE d))) :
    (∫ x, badRise θ K D σ t (g,x) ∂stdGaussian (MatE d)) ≤
      ∫ x, majorant θ K D σ t L (g,x) ∂stdGaussian (MatE d) := by
  let F := Dᶜ.indicator (rise θ K g σ)
  have hm : Measurable F := (rise_continuous θ K g σ).measurable.indicator hD.compl
  change (∫ x, weight θ (σ*t) g x * F x ∂stdGaussian (MatE d)) ≤ _
  rw [← probe_translate θ _ _ hm]
  refine integral_mono_of_nonneg (.of_forall fun _ =>
    indicator_nonneg (fun _ _ => le_max_right _ _) _) hi (.of_forall fun x => ?_)
  change Dᶜ.indicator _ (shift θ (σ*t) (g,x)) ≤ majorant θ K D σ t L (g,x)
  unfold majorant pairingSq
  by_cases hh : shift θ (σ*t) (g,x) ∈ Dᶜ
  · rw [indicator_of_mem hh,indicator_of_mem (show (g,x) ∈ {p | shift θ (σ*t) p ∉ D} from hh)]
    refine (slope_le θ K g x ht hσ).trans ?_
    rw [← sub_le_iff_le_add,le_div_iff₀ hL]
    have hu := sq_nonneg (|pairing θ (K.proj x) g|-L)
    rw [sub_sq,sq_abs] at hu
    dsimp only
    nlinarith [sq_nonneg (pairing θ (K.proj x) g)]
  rw [indicator_of_notMem hh,indicator_of_notMem (show (g,x) ∉ {p | shift θ (σ*t) p ∉ D} from hh)]
  positivity

private theorem badRise_estimate (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).IsHermitian)
    {D : Set (MatE d)} (hD : MeasurableSet D) {σ t L : ℝ}
    (hσ : σ^2 = 1) (ht : 0 ≤ t) (hL : 0 < L) :
    Integrable (badRise θ K D σ t) (pairLaw d) ∧
      (∫ p, badRise θ K D σ t p ∂pairLaw d) ≤
        (1+θ^2/(2*(d:ℝ)))/L + L*shiftedException θ (σ*t) D := by
  obtain ⟨hi,hb⟩ := majorant_int θ K hd hs hD σ t hL
  have hm := badRise_meas θ K hD σ t
  have hc : ∀ᵐ g ∂standardPointLaw d,
      (∫ x, badRise θ K D σ t (g,x) ∂stdGaussian (MatE d)) ≤
        ∫ x, majorant θ K D σ t L (g,x) ∂stdGaussian (MatE d) := by
    filter_upwards [hi.prod_right_ae] with g hg
    exact badRise_le θ K hD hσ ht hL g hg
  have hj : Integrable (badRise θ K D σ t) (pairLaw d) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨.of_forall (badRise_section θ K hD σ t),?_⟩
    simp_rw [Real.norm_of_nonneg (badRise_nonneg θ K D σ t _)]
    exact hi.integral_prod_left.mono_nonneg
      (hm.stronglyMeasurable.integral_prod_right' (ν := stdGaussian (MatE d))).aestronglyMeasurable
      (.of_forall fun _ => integral_nonneg (fun _ => badRise_nonneg θ _ _ _ _ _)) hc
  refine ⟨hj, le_trans ?_ hb⟩
  rw [integral_prod _ hj,integral_prod _ hi]
  exact integral_mono_ae hj.integral_prod_left hi.integral_prod_left hc

/-! ## Integration over all omitted probes -/

private def badPart (D : Set (MatE d)) (p : MatE d × ℝ) :=
  ∫ g, badRise θ K D 1 p.2 (g,p.1) + badRise θ K D (-1) p.2 (g,p.1) ∂standardPointLaw d

private theorem badPart_ae {D : Set (MatE d)} (hD : MeasurableSet D)
    {T : ℝ} (hT : 0 ≤ T) :
    Integrable (badPart θ K D) ((stdGaussian (MatE d)).prod (volume.restrict (Ioc 0 T))) ∧
    (∫ x in Dᶜ, (∫ t in Ioc 0 T, pairedPart θ K x t) ∂stdGaussian (MatE d)) =
      ∫ p, badPart θ K D p ∂(stdGaussian (MatE d)).prod (volume.restrict (Ioc 0 T)) := by
  let U := {p : MatE d × ℝ | p.1 ∉ D}
  have hu : MeasurableSet U := measurable_fst hD.compl
  let f := U.indicator (fun p => pairedPart θ K p.1 p.2)
  have hi : Integrable f ((stdGaussian (MatE d)).prod (volume.restrict (Ioc 0 T))) :=
    (pairedPart_integrable θ K hT).indicator hu
  have he : f =ᵐ[(stdGaussian (MatE d)).prod (volume.restrict (Ioc 0 T))] badPart θ K D := by
    filter_upwards [pairedPart_ae θ K hT] with p hp
    change pairedPart θ K p.1 p.2 = _ at hp
    by_cases h : p.1 ∈ D
    · simp [f,U,indicator,h,badPart,badRise]
    · simp [f,U,indicator,h,badPart,badRise,hp,translatedSpeed]
  refine ⟨hi.congr he,?_⟩
  rw [← integral_congr_ae he,integral_prod _ hi,← integral_indicator hD.compl]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases h : x ∈ D <;> simp [f,U,indicator,h]

private theorem badPart_time (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).IsHermitian)
    {D : Set (MatE d)} (hD : MeasurableSet D) {t L δ : ℝ}
    (ht : 0 ≤ t) (hL : 0 < L) (he : shiftedException θ t D + shiftedException θ (-t) D ≤ δ) :
    (∫ x, badPart θ K D (x,t) ∂stdGaussian (MatE d)) ≤ 2*((1+θ^2/(2*(d:ℝ)))/L) + L*δ := by
  obtain ⟨h1,u1⟩ := badRise_estimate θ K hd hs hD (by norm_num : (1:ℝ)^2=1) ht hL
  obtain ⟨h2,u2⟩ := badRise_estimate θ K hd hs hD (by norm_num : (-1:ℝ)^2=1) ht hL
  simp only [one_mul,neg_one_mul] at u1 u2
  unfold badPart
  rw [← integral_prod_symm _ (h1.fun_add h2),integral_add h1 h2]
  linarith [mul_le_mul_of_nonneg_left he hL.le]

theorem omitted_bound (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).IsHermitian)
    {D : Set (MatE d)} (hD : MeasurableSet D) {T L δ : ℝ} (hT : 0 ≤ T) (hL : 0 < L)
    (he : ∀ t ∈ Ioc (0:ℝ) T, shiftedException θ t D + shiftedException θ (-t) D ≤ δ) :
    |∫ x in Dᶜ, (∫ t in Ioc 0 T, pairedPart θ K x t) ∂stdGaussian (MatE d)| ≤
      T*(2*((1+θ^2/(2*(d:ℝ)))/L) + L*δ) := by
  obtain ⟨hi,ha⟩ := badPart_ae θ K hD hT
  have hn (p) : 0 ≤ badPart θ K D p := integral_nonneg (fun _ =>
    add_nonneg (badRise_nonneg θ K _ _ _ _) (badRise_nonneg θ K _ _ _ _))
  rw [ha,abs_of_nonneg (integral_nonneg hn),integral_prod_symm _ hi]
  refine (integral_mono_ae hi.integral_prod_right
    (integrable_const (2*((1+θ^2/(2*(d:ℝ)))/L) + L*δ)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact badPart_time θ K hd hs hD ht.1.le hL (he t ht)
  rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hT,smul_eq_mul]


end EllipsoidFitting.CriticalCLT.Level
