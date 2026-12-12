import roadmap.ellipsoid_clt_level_second

/-!
# Averaging the translated loss at a fixed level

Integrability of the ray speed follows from the finite-interval
projection formula. The shifted Gaussian density then permits an
exchange between the probe and the incoming row.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow
open RowVariation (weightedPart)

variable {d : ℕ} (θ : ℝ) (K : SectionCone (MatE d))

/-! ## Truncated losses -/

theorem drop_int {T : ℝ} (hT : 0 ≤ T) (g : Fin d → ℝ) :
    Integrable (fun x => K.drop T x (rowVector θ g)) (stdGaussian (MatE d)) := by
  have hm : Continuous (fun x => K.drop T x (rowVector θ g)) := by
    simpa only [Function.comp_def] using (K.drop_continuous T).comp
      (show Continuous (fun x : MatE d => (x,rowVector θ g)) from continuous_id.prodMk continuous_const)
  refine integrable_norm_sq_matE.mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun x => (K.drop_bounds hT x _).1) (.of_forall fun x => ?_)
  linarith [K.drop_le_full hT x (rowVector θ g),K.energy_le x,
    (K.cut (rowVector θ g)).energy_nonneg x,sq_nonneg ‖x‖]

theorem loss_integrable {T : ℝ} (hT : 0 ≤ T) :
    Integrable (loss θ K T) (standardPointLaw d) := by
  have hm : AEStronglyMeasurable (loss θ K T) (standardPointLaw d) :=
    ((truncated_measurable θ K T).stronglyMeasurable.integral_prod_left'
      (μ := stdGaussian (MatE d))).aestronglyMeasurable
  refine Integrable.of_bound hm ((d:ℝ)^2) (.of_forall fun g => ?_)
  have h0 : 0 ≤ loss θ K T g := integral_nonneg fun x => (K.drop_bounds hT x _).1
  rw [Real.norm_of_nonneg h0]
  refine (integral_mono (drop_int θ K hT g) integrable_norm_sq_matE (fun x => ?_)).trans_eq
    integral_norm_sq_matE
  linarith [K.drop_le_full hT x (rowVector θ g),K.energy_le x,
    (K.cut (rowVector θ g)).energy_nonneg x,sq_nonneg ‖x‖]

def speed (g : Fin d → ℝ) (x : MatE d) (t : ℝ) :=
  K.ray 0 x (rowVector θ g) t + K.ray 0 x (-rowVector θ g) t

theorem speed_continuous (g : Fin d → ℝ) :
    Continuous (fun p : MatE d × ℝ => speed θ K g p.1 p.2) := by
  have h := K.continuous_proj
  simp only [speed,SectionCone.ray,neg_zero,zero_mul,Real.exp_zero,one_mul]
  fun_prop

theorem speed_int {T : ℝ} (hT : 0 ≤ T) (g : Fin d → ℝ) :
    let F := fun p : MatE d × ℝ => speed θ K g p.1 p.2
    let μ := (stdGaussian (MatE d)).prod (volume.restrict (Ioc 0 T))
    Integrable F μ ∧ (∫ p, F p ∂μ) = loss θ K T g := by
  intro F μ
  have hi (x a : MatE d) : IntegrableOn (K.ray 0 x a) (Ioc 0 T) :=
    (K.continuous_ray _ _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (x) : (∫ t in Ioc 0 T, F (x,t)) = K.drop T x (rowVector θ g) := by
    rw [K.drop_integral hT]
    exact integral_add (hi x _) (hi x _)
  have hn (x t) : 0 ≤ F (x,t) := add_nonneg (K.ray_nonneg _ _ _ _) (K.ray_nonneg _ _ _ _)
  have h : Integrable F μ := by
    refine (integrable_prod_iff (f := F) (speed_continuous θ K g).aestronglyMeasurable).mpr
      ⟨.of_forall fun x => (hi x _).add (hi x _),?_⟩
    simp_rw [Real.norm_of_nonneg (hn _ _),he]
    exact drop_int θ K hT g
  refine ⟨h,?_⟩
  rw [integral_prod _ h]
  simp_rw [he]
  rfl

/-! ## Integrability after the change of Gaussian density -/

theorem weight_L2 (g : Fin d → ℝ) (t : ℝ) :
    MemLp (weight θ t g) 2 (stdGaussian (MatE d)) := by
  have hm : Measurable (weight θ t g) := by unfold weight;fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have h : Integrable (weight θ (2*t) g) (stdGaussian (MatE d)) :=
    Integrable.of_integral_ne_zero (by rw [weight_normalized];norm_num)
  have he (x) : weight θ t g x ^ 2 = exp (t^2*‖rowVector θ g‖^2) * weight θ (2*t) g x := by
    unfold weight
    rw [sq (Real.exp _),← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact h.const_mul _

def rise (g : Fin d → ℝ) (σ : ℝ) (x : MatE d) :=
  max (σ*⟪rowVector θ g,K.proj x⟫) 0

theorem rise_continuous (g : Fin d → ℝ) (σ : ℝ) : Continuous (rise θ K g σ) := by
  have h := K.continuous_proj
  unfold rise
  fun_prop

theorem rise_L2 (g : Fin d → ℝ) (σ : ℝ) :
    MemLp (rise θ K g σ) 2 (stdGaussian (MatE d)) := by
  apply (memLp_two_iff_integrable_sq (rise_continuous θ K g σ).aestronglyMeasurable).mpr
  refine (integrable_norm_sq_matE.const_mul ((|σ| * ‖rowVector θ g‖)^2)).mono_nonneg
    ((rise_continuous θ K g σ).pow 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun x => ?_)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (le_max_right _ _)
  refine max_le ((le_abs_self _).trans ?_) (by positivity)
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (K.proj_norm_le x) (norm_nonneg _))) (abs_nonneg _)

def translatedSpeed (g : Fin d → ℝ) (x : MatE d) (t : ℝ) :=
  weight θ t g x * rise θ K g 1 x + weight θ (-t) g x * rise θ K g (-1) x

theorem translatedSpeed_nonneg (g : Fin d → ℝ) (x : MatE d) (t : ℝ) :
    0 ≤ translatedSpeed θ K g x t :=
  add_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
    (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))

theorem translatedSpeed_continuous :
    Continuous (fun p : (Fin d → ℝ) × MatE d × ℝ => translatedSpeed θ K p.1 p.2.1 p.2.2) := by
  have h := K.continuous_proj
  have hh := continuous_rowVector (d := d) θ
  unfold translatedSpeed weight rise
  fun_prop

theorem translatedSpeed_int (g : Fin d → ℝ) (t : ℝ) :
    Integrable (fun x => translatedSpeed θ K g x t) (stdGaussian (MatE d)) :=
  ((weight_L2 θ g t).integrable_mul (rise_L2 θ K g 1)).add
    ((weight_L2 θ g (-t)).integrable_mul (rise_L2 θ K g (-1)))

theorem speed_eq (g : Fin d → ℝ) (t : ℝ) :
    (∫ x, translatedSpeed θ K g x t ∂stdGaussian (MatE d)) =
      ∫ x, speed θ K g x t ∂stdGaussian (MatE d) := by
  have he (x : MatE d) : speed θ K g x t =
      rise θ K g 1 (x-t • rowVector θ g) + rise θ K g (-1) (x-(-t) • rowVector θ g) := by
    simp [speed,SectionCone.ray,rise]
  simp_rw [he]
  have hi (s u : ℝ) : Integrable (fun x => weight θ s g x * rise θ K g u x)
      (stdGaussian (MatE d)) := (weight_L2 θ g s).integrable_mul (rise_L2 θ K g u)
  have hj (s u : ℝ) : Integrable (fun x => rise θ K g u (x-s • rowVector θ g))
      (stdGaussian (MatE d)) := by
    have hx : Integrable (fun x : MatE d => ‖x‖) (stdGaussian (MatE d)) :=
      ((memLp_two_iff_integrable_sq (by fun_prop)).mpr integrable_norm_sq_matE).integrable
        (by norm_num)
    have hm : Continuous (fun x => rise θ K g u (x-s • rowVector θ g)) := by
      have h := rise_continuous θ K g u
      fun_prop
    refine ((hx.fun_add (integrable_const ‖s • rowVector θ g‖)).const_mul
      (|u| * ‖rowVector θ g‖)).mono_nonneg hm.aestronglyMeasurable
        (.of_forall fun _ => le_max_right _ _) (.of_forall fun x => ?_)
    refine max_le ((le_abs_self _).trans ?_) (by positivity)
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((K.proj_norm_le _).trans (norm_sub_le _ _))
        (norm_nonneg _))) (abs_nonneg _)
  unfold translatedSpeed
  rw [integral_add (hi t 1) (hi (-t) (-1)),integral_add (hj t 1) (hj (-t) (-1)),
    probe_translate θ t g (rise_continuous θ K g 1).measurable,
    probe_translate θ (-t) g (rise_continuous θ K g (-1)).measurable]

abbrev probeTime (d : ℕ) (T : ℝ) :=
  (stdGaussian (MatE d)).prod (volume.restrict (Ioc 0 T))

theorem translatedSpeed_pair {T : ℝ} (hT : 0 ≤ T) (g : Fin d → ℝ) :
    let F := fun p : MatE d × ℝ => translatedSpeed θ K g p.1 p.2
    Integrable F (probeTime d T) ∧ (∫ p, F p ∂probeTime d T) = loss θ K T g := by
  intro F
  have hm : Continuous F := by
    simpa only [Function.comp_def,F] using (translatedSpeed_continuous θ K).comp
      (show Continuous (fun p : MatE d × ℝ => (g,p)) from continuous_const.prodMk continuous_id)
  obtain ⟨hi,he⟩ := speed_int θ K hT g
  have hn (x t) : 0 ≤ F (x,t) := translatedSpeed_nonneg θ _ _ _ _
  have hh (t) : (∫ x, F (x,t) ∂stdGaussian (MatE d)) =
      ∫ x, speed θ K g x t ∂stdGaussian (MatE d) := speed_eq θ K g t
  have h : Integrable F (probeTime d T) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨.of_forall (translatedSpeed_int θ K g),?_⟩
    simp_rw [Real.norm_of_nonneg (hn _ _),hh]
    exact hi.integral_prod_right
  refine ⟨h,?_⟩
  rw [integral_prod_symm _ h]
  simp_rw [hh]
  rw [← he,integral_prod_symm _ hi]

theorem translatedSpeed_full {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun p : (Fin d → ℝ) × MatE d × ℝ => translatedSpeed θ K p.1 p.2.1 p.2.2)
      ((standardPointLaw d).prod (probeTime d T)) := by
  refine (integrable_prod_iff (translatedSpeed_continuous θ K).aestronglyMeasurable).mpr
    ⟨.of_forall fun g => (translatedSpeed_pair θ K hT g).1,?_⟩
  simp_rw [Real.norm_of_nonneg (translatedSpeed_nonneg θ K _ _ _),
    fun g => (translatedSpeed_pair θ K hT g).2]
  exact loss_integrable θ K hT

/-! ## First average over a fresh pilot row -/

/-- Signed pair of real weighted positive parts at a fixed translated
probe x and line-search time t. -/
def pairedPart (x : MatE d) (t : ℝ) :=
  (rowPart θ (toMat (K.proj x)) (symPart (toMat x)) t +
    rowPart θ (-(toMat (K.proj x))) (symPart (toMat x)) (-t)).re

theorem one_part (x : MatE d) (t σ : ℝ) :
    rowPart θ (σ • toMat (K.proj x)) (symPart (toMat x)) t =
      ((∫ g, weight θ t g x * rise θ K g σ x ∂standardPointLaw d : ℝ):ℂ) := by
  unfold rowPart weightedPart
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  have he : rowPair θ (σ • toMat (K.proj x)) g = σ*⟪rowVector θ g,K.proj x⟫ := by
    rw [rowPair,frobInner_comm,frobInner_smul_left,rowVector,real_inner_comm,inner_ofMat]
  rw [he,weight_eq,Complex.ofReal_mul,Complex.ofReal_exp]
  rfl

theorem pairedPart_eq (x : MatE d) (t : ℝ)
    (hi : Integrable (fun g => translatedSpeed θ K g x t) (standardPointLaw d)) :
    pairedPart θ K x t = ∫ g, translatedSpeed θ K g x t ∂standardPointLaw d := by
  have hm (s σ : ℝ) : Continuous (fun g => weight θ s g x * rise θ K g σ x) := by
    have h := continuous_rowVector (d := d) θ
    unfold weight rise
    fun_prop
  have hn (g : Fin d → ℝ) (s σ : ℝ) : 0 ≤ weight θ s g x * rise θ K g σ x :=
    mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  have h1 := hi.mono_nonneg (hm t 1).aestronglyMeasurable
    (.of_forall fun g => hn g t 1) (.of_forall fun g => le_add_of_nonneg_right (hn g (-t) (-1)))
  have h2 := hi.mono_nonneg (hm (-t) (-1)).aestronglyMeasurable
    (.of_forall fun g => hn g (-t) (-1)) (.of_forall fun g => le_add_of_nonneg_left (hn g t 1))
  have he := one_part θ K x t 1
  have he' := one_part θ K x (-t) (-1)
  rw [one_smul] at he
  rw [neg_one_smul] at he'
  unfold pairedPart translatedSpeed
  rw [he,he',integral_add h1 h2,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re]

theorem pairedPart_ae {T : ℝ} (hT : 0 ≤ T) :
    (fun p : MatE d × ℝ => pairedPart θ K p.1 p.2) =ᵐ[probeTime d T]
      (fun p => ∫ g, translatedSpeed θ K g p.1 p.2 ∂standardPointLaw d) := by
  filter_upwards [(translatedSpeed_full θ K hT).prod_left_ae] with p hp
  exact pairedPart_eq θ K p.1 p.2 hp

theorem pairedPart_integrable {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun p : MatE d × ℝ => pairedPart θ K p.1 p.2)
      ((stdGaussian (MatE d)).prod (volume.restrict (Ioc 0 T))) :=
  (translatedSpeed_full θ K hT).integral_prod_right.congr (pairedPart_ae θ K hT).symm

/-- Exact truncated conditional drift after translation of the Gaussian
probe. In particular the Fourier estimates are applied with the fresh
rank-one row already integrated out.
Paper: Successive sections, Section 1, (3) truncated for the first half of (7). -/
theorem mean_loss_eq {T : ℝ} (hT : 0 ≤ T) :
    (∫ g, loss θ K T g ∂standardPointLaw d) =
      ∫ x, (∫ t in Ioc 0 T, pairedPart θ K x t) ∂stdGaussian (MatE d) := by
  have h := translatedSpeed_full θ K hT
  rw [← integral_prod _ (pairedPart_integrable θ K hT), integral_congr_ae (pairedPart_ae θ K hT),
    ← integral_prod_symm _ h, integral_prod _ h]
  exact integral_congr_ae (.of_forall fun g => (translatedSpeed_pair θ K hT g).2.symm)


end EllipsoidFitting.CriticalCLT.Level
