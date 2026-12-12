import roadmap.ellipsoid_clt_row_escape

/-!
# Truncated expected loss as a signed transform integral

Integrate the decrease along each of the two finite rays and translate
the Gaussian probe. The incoming vector is then integrated first,
so that the truncated width loss is represented by the signed pair
of weighted positive parts in the one-row transform calculation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT
open TighterWindow RowVariation

variable {d : ℕ}

/-! ## Integration along the finite search interval -/

open private RowVariation.integral_truncated from roadmap.ellipsoid_clt_row_variation

theorem SectionCone.drop_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : SectionCone E) {T : ℝ} (hT : 0 ≤ T) (x a : E) :
    K.drop T x a = (∫ t in Ioc 0 T, K.ray 0 x a t) +
      ∫ t in Ioc 0 T, K.ray 0 x (-a) t := by
  have h := RowVariation.integral_truncated (K.energy_deriv x a) (K.energy_tangent x a)
    (show ∀ t : ℝ, HasDerivAt (fun y => y/2) ((fun _ => (1:ℝ)/2) t) t from
      fun t => (hasDerivAt_id' t).div_const _) continuous_const hT
  have hm (z : ℝ) : max (2*z) 0 * (1/2) = max z 0 := by
    rw [show max (2*z) 0 = 2 * max z 0 by rw [mul_max_of_nonneg _ _ (by norm_num), mul_zero]]
    ring
  rw [drop,sub_div,add_comm (∫ t in Ioc 0 T, K.ray 0 x a t)]
  simpa only [intervalIntegral.integral_of_le hT,RowVariation.descending, SectionCone.ray,
    smul_eq_mul,neg_neg,← mul_neg,hm,zero_smul, add_zero, inner_neg_left,smul_neg,
    neg_smul,sub_eq_add_neg,neg_zero,zero_mul,Real.exp_zero,one_mul] using h.symm

namespace PilotWidth

variable (K : SectionCone (MatE d))

private theorem drop_int {T : ℝ} (hT : 0 ≤ T) (g : Fin d → ℝ) :
    Integrable (fun x => K.drop T x (rowVector g)) (stdGaussian (MatE d)) := by
  have hm : Continuous (fun x => K.drop T x (rowVector g)) := by
    simpa only [Function.comp_def] using (K.drop_continuous T).comp
      (show Continuous (fun x : MatE d => (x,rowVector g)) from continuous_id.prodMk continuous_const)
  refine integrable_norm_sq_matE.mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun x => (K.drop_bounds hT x _).1) (.of_forall fun x => ?_)
  linarith [K.drop_le_full hT x (rowVector g),K.energy_le x,
    (K.cut (rowVector g)).energy_nonneg x,sq_nonneg ‖x‖]

theorem loss_integrable {T : ℝ} (hT : 0 ≤ T) :
    Integrable (loss K T) (standardPointLaw d) := by
  have hm : AEStronglyMeasurable (loss K T) (standardPointLaw d) :=
    ((truncated_measurable K T).stronglyMeasurable.integral_prod_left'
      (μ := stdGaussian (MatE d))).aestronglyMeasurable
  refine Integrable.of_bound hm ((d:ℝ)^2) (.of_forall fun g => ?_)
  obtain ⟨h0,h1,_,h2⟩ := loss_bounds K hT g
  rw [Real.norm_of_nonneg h0]
  linarith

private def speed (g : Fin d → ℝ) (x : MatE d) (t : ℝ) :=
  K.ray 0 x (rowVector g) t + K.ray 0 x (-rowVector g) t

private theorem speed_continuous (g : Fin d → ℝ) :
    Continuous (fun p : MatE d × ℝ => speed K g p.1 p.2) := by
  have h := K.continuous_proj
  simp only [speed,SectionCone.ray,neg_zero,zero_mul,Real.exp_zero,one_mul]
  fun_prop

private theorem speed_int {T : ℝ} (hT : 0 ≤ T) (g : Fin d → ℝ) :
    let F := fun p : MatE d × ℝ => speed K g p.1 p.2
    let μ := (stdGaussian (MatE d)).prod (volume.restrict (Ioc 0 T))
    Integrable F μ ∧ (∫ p, F p ∂μ) = loss K T g := by
  intro F μ
  have hi (x a : MatE d) : IntegrableOn (K.ray 0 x a) (Ioc 0 T) :=
    (K.continuous_ray _ _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (x) : (∫ t in Ioc 0 T, F (x,t)) = K.drop T x (rowVector g) := by
    rw [K.drop_integral hT]
    exact integral_add (hi x _) (hi x _)
  have hn (x t) : 0 ≤ F (x,t) := add_nonneg (K.ray_nonneg _ _ _ _) (K.ray_nonneg _ _ _ _)
  have h : Integrable F μ := by
    refine (integrable_prod_iff (f := F) (speed_continuous K g).aestronglyMeasurable).mpr
      ⟨.of_forall fun x => (hi x _).add (hi x _),?_⟩
    simp_rw [Real.norm_of_nonneg (hn _ _),he]
    exact drop_int K hT g
  refine ⟨h,?_⟩
  rw [integral_prod _ h]
  simp_rw [he]
  rfl

/-! ## Integrability after the change of Gaussian density -/

private theorem weight_L2 (g : Fin d → ℝ) (t : ℝ) :
    MemLp (weight t g) 2 (stdGaussian (MatE d)) := by
  have hm : Measurable (weight t g) := by unfold weight;fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have h : Integrable (weight (2*t) g) (stdGaussian (MatE d)) :=
    Integrable.of_integral_ne_zero (by rw [weight_normalized];norm_num)
  have he (x) : weight t g x ^ 2 = exp (t^2*‖rowVector g‖^2) * weight (2*t) g x := by
    unfold weight
    rw [sq (Real.exp _),← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact h.const_mul _

private def rise (g : Fin d → ℝ) (σ : ℝ) (x : MatE d) :=
  max (σ*⟪rowVector g,K.proj x⟫) 0

private theorem rise_continuous (g : Fin d → ℝ) (σ : ℝ) : Continuous (rise K g σ) := by
  have h := K.continuous_proj
  unfold rise
  fun_prop

private theorem rise_L2 (g : Fin d → ℝ) (σ : ℝ) :
    MemLp (rise K g σ) 2 (stdGaussian (MatE d)) := by
  apply (memLp_two_iff_integrable_sq (rise_continuous K g σ).aestronglyMeasurable).mpr
  refine (integrable_norm_sq_matE.const_mul ((|σ| * ‖rowVector g‖)^2)).mono_nonneg
    ((rise_continuous K g σ).pow 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun x => ?_)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (le_max_right _ _)
  refine max_le ((le_abs_self _).trans ?_) (by positivity)
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (K.proj_norm_le x) (norm_nonneg _))) (abs_nonneg _)

private def translatedSpeed (g : Fin d → ℝ) (x : MatE d) (t : ℝ) :=
  weight t g x * rise K g 1 x + weight (-t) g x * rise K g (-1) x

private theorem translatedSpeed_nonneg (g : Fin d → ℝ) (x : MatE d) (t : ℝ) :
    0 ≤ translatedSpeed K g x t :=
  add_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
    (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))

private theorem translatedSpeed_continuous :
    Continuous (fun p : (Fin d → ℝ) × MatE d × ℝ => translatedSpeed K p.1 p.2.1 p.2.2) := by
  have h := K.continuous_proj
  have hh := continuous_rowVector (d := d)
  unfold translatedSpeed weight rise
  fun_prop

private theorem translatedSpeed_int (g : Fin d → ℝ) (t : ℝ) :
    Integrable (fun x => translatedSpeed K g x t) (stdGaussian (MatE d)) :=
  ((weight_L2 g t).integrable_mul (rise_L2 K g 1)).add
    ((weight_L2 g (-t)).integrable_mul (rise_L2 K g (-1)))

private theorem speed_eq (g : Fin d → ℝ) (t : ℝ) :
    (∫ x, translatedSpeed K g x t ∂stdGaussian (MatE d)) =
      ∫ x, speed K g x t ∂stdGaussian (MatE d) := by
  have he (x : MatE d) : speed K g x t =
      rise K g 1 (x-t • rowVector g) + rise K g (-1) (x-(-t) • rowVector g) := by
    simp [speed,SectionCone.ray,rise]
  simp_rw [he]
  have hi (s u : ℝ) : Integrable (fun x => weight s g x * rise K g u x)
      (stdGaussian (MatE d)) := (weight_L2 g s).integrable_mul (rise_L2 K g u)
  have hj (s u : ℝ) : Integrable (fun x => rise K g u (x-s • rowVector g))
      (stdGaussian (MatE d)) := by
    have hx : Integrable (fun x : MatE d => ‖x‖) (stdGaussian (MatE d)) :=
      ((memLp_two_iff_integrable_sq (by fun_prop)).mpr integrable_norm_sq_matE).integrable
        (by norm_num)
    have hm : Continuous (fun x => rise K g u (x-s • rowVector g)) := by
      have h := rise_continuous K g u
      fun_prop
    refine ((hx.fun_add (integrable_const ‖s • rowVector g‖)).const_mul
      (|u| * ‖rowVector g‖)).mono_nonneg hm.aestronglyMeasurable
        (.of_forall fun _ => le_max_right _ _) (.of_forall fun x => ?_)
    refine max_le ((le_abs_self _).trans ?_) (by positivity)
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((K.proj_norm_le _).trans (norm_sub_le _ _))
        (norm_nonneg _))) (abs_nonneg _)
  unfold translatedSpeed
  rw [integral_add (hi t 1) (hi (-t) (-1)),integral_add (hj t 1) (hj (-t) (-1)),
    probe_translate t g (rise_continuous K g 1).measurable,
    probe_translate (-t) g (rise_continuous K g (-1)).measurable]

private abbrev probeTime (d : ℕ) (T : ℝ) :=
  (stdGaussian (MatE d)).prod (volume.restrict (Ioc 0 T))

private theorem translatedSpeed_pair {T : ℝ} (hT : 0 ≤ T) (g : Fin d → ℝ) :
    let F := fun p : MatE d × ℝ => translatedSpeed K g p.1 p.2
    Integrable F (probeTime d T) ∧ (∫ p, F p ∂probeTime d T) = loss K T g := by
  intro F
  have hm : Continuous F := by
    simpa only [Function.comp_def,F] using (translatedSpeed_continuous K).comp
      (show Continuous (fun p : MatE d × ℝ => (g,p)) from continuous_const.prodMk continuous_id)
  obtain ⟨hi,he⟩ := speed_int K hT g
  have hn (x t) : 0 ≤ F (x,t) := translatedSpeed_nonneg _ _ _ _
  have hh (t) : (∫ x, F (x,t) ∂stdGaussian (MatE d)) =
      ∫ x, speed K g x t ∂stdGaussian (MatE d) := speed_eq K g t
  have h : Integrable F (probeTime d T) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨.of_forall (translatedSpeed_int K g),?_⟩
    simp_rw [Real.norm_of_nonneg (hn _ _),hh]
    exact hi.integral_prod_right
  refine ⟨h,?_⟩
  rw [integral_prod_symm _ h]
  simp_rw [hh]
  rw [← he,integral_prod_symm _ hi]

private theorem translatedSpeed_full {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun p : (Fin d → ℝ) × MatE d × ℝ => translatedSpeed K p.1 p.2.1 p.2.2)
      ((standardPointLaw d).prod (probeTime d T)) := by
  refine (integrable_prod_iff (translatedSpeed_continuous K).aestronglyMeasurable).mpr
    ⟨.of_forall fun g => (translatedSpeed_pair K hT g).1,?_⟩
  simp_rw [Real.norm_of_nonneg (translatedSpeed_nonneg K _ _ _),
    fun g => (translatedSpeed_pair K hT g).2]
  exact loss_integrable K hT

/-! ## First average over a fresh pilot row -/

/-- Signed pair of real weighted positive parts at a fixed translated
probe x and line-search time t. -/
def pairedPart (x : MatE d) (t : ℝ) :=
  (rowPart (toMat (K.proj x)) (symPart (toMat x)) t +
    rowPart (-(toMat (K.proj x))) (symPart (toMat x)) (-t)).re

private theorem one_part (x : MatE d) (t σ : ℝ) :
    rowPart (σ • toMat (K.proj x)) (symPart (toMat x)) t =
      ((∫ g, weight t g x * rise K g σ x ∂standardPointLaw d : ℝ):ℂ) := by
  unfold rowPart weightedPart
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  have he : rowPair (σ • toMat (K.proj x)) g = σ*⟪rowVector g,K.proj x⟫ := by
    rw [rowPair,frobInner_comm,frobInner_smul_left,rowVector,real_inner_comm,inner_ofMat]
  rw [he,weight_eq,Complex.ofReal_mul,Complex.ofReal_exp]
  rfl

private theorem pairedPart_eq (x : MatE d) (t : ℝ)
    (hi : Integrable (fun g => translatedSpeed K g x t) (standardPointLaw d)) :
    pairedPart K x t = ∫ g, translatedSpeed K g x t ∂standardPointLaw d := by
  have hm (s σ : ℝ) : Continuous (fun g => weight s g x * rise K g σ x) := by
    have h := continuous_rowVector (d := d)
    unfold weight rise
    fun_prop
  have hn (g : Fin d → ℝ) (s σ : ℝ) : 0 ≤ weight s g x * rise K g σ x :=
    mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  have h1 := hi.mono_nonneg (hm t 1).aestronglyMeasurable
    (.of_forall fun g => hn g t 1) (.of_forall fun g => le_add_of_nonneg_right (hn g (-t) (-1)))
  have h2 := hi.mono_nonneg (hm (-t) (-1)).aestronglyMeasurable
    (.of_forall fun g => hn g (-t) (-1)) (.of_forall fun g => le_add_of_nonneg_left (hn g t 1))
  have he := one_part K x t 1
  have he' := one_part K x (-t) (-1)
  rw [one_smul] at he
  rw [neg_one_smul] at he'
  unfold pairedPart translatedSpeed
  rw [he,he',integral_add h1 h2,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re]

private theorem pairedPart_ae {T : ℝ} (hT : 0 ≤ T) :
    (fun p : MatE d × ℝ => pairedPart K p.1 p.2) =ᵐ[probeTime d T]
      (fun p => ∫ g, translatedSpeed K g p.1 p.2 ∂standardPointLaw d) := by
  filter_upwards [(translatedSpeed_full K hT).prod_left_ae] with p hp
  exact pairedPart_eq K p.1 p.2 hp

theorem pairedPart_integrable {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun p : MatE d × ℝ => pairedPart K p.1 p.2)
      ((stdGaussian (MatE d)).prod (volume.restrict (Ioc 0 T))) :=
  (translatedSpeed_full K hT).integral_prod_right.congr (pairedPart_ae K hT).symm

/-- Exact truncated conditional drift after translation of the Gaussian
probe. In particular the Fourier estimates are applied with the fresh
rank-one row already integrated out.
Paper: Successive sections, Section 1, (3) truncated for the first half of (7). -/
theorem mean_loss_eq {T : ℝ} (hT : 0 ≤ T) :
    (∫ g, loss K T g ∂standardPointLaw d) =
      ∫ x, (∫ t in Ioc 0 T, pairedPart K x t) ∂stdGaussian (MatE d) := by
  have h := translatedSpeed_full K hT
  rw [← integral_prod _ (pairedPart_integrable K hT), integral_congr_ae (pairedPart_ae K hT),
    ← integral_prod_symm _ h, integral_prod _ h]
  exact integral_congr_ae (.of_forall fun g => (translatedSpeed_pair K hT g).2.symm)

/-! ## Normalization of the probe and signed approximation -/

private theorem rowPart_smul (X G : Mat d) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    rowPart (r • X) G t = r • rowPart X G t := by
  have he (g : Fin d → ℝ) : rowPair (r • X) g = r * rowPair X g := by
    rw [rowPair,rowPair,frobInner_comm,frobInner_smul_left,frobInner_comm]
  unfold rowPart weightedPart
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  rw [he,show max (r*rowPair X g) 0 = r*max (rowPair X g) 0 by
    rw [mul_max_of_nonneg _ _ hr,mul_zero],Complex.real_smul,Complex.ofReal_mul]
  ring

theorem pairedPart_coe (x : MatE d) (t : ℝ) :
    (pairedPart K x t:ℂ) = rowPart (toMat (K.proj x)) (symPart (toMat x)) t +
      rowPart (-(toMat (K.proj x))) (symPart (toMat x)) (-t) := by
  have he := one_part K x t 1
  have he' := one_part K x (-t) (-1)
  rw [one_smul] at he
  rw [neg_one_smul] at he'
  rw [pairedPart,he,he',Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_add]

def probeRadius (x : MatE d) := ‖K.proj x‖ / d

theorem pairedPart_rescale (hd : 0 < d) (x : MatE d) (hn : 0 < ‖K.proj x‖)
    {T : ℝ} (hT : 0 < T) :
    let r := probeRadius K x
    let X := endpointMatrix K x
    let G := symPart (toMat x)
    ((∫ t in Ioc 0 T, pairedPart K x t : ℝ):ℂ) =
      ∫ s in Ioc 0 (r*T), rowPart X G (s/r) + rowPart (-X) G (-(s/r)) := by
  intro r X G
  have hr : 0 < r := by unfold r probeRadius; positivity
  have he : toMat (K.proj x) = r • X := by
    unfold X endpointMatrix r probeRadius
    rw [smul_smul,show ‖K.proj x‖ / (d:ℝ) * (d / ‖K.proj x‖) = 1 by field_simp,one_smul]
  let f := fun s => rowPart X G (s/r) + rowPart (-X) G (-(s/r))
  have hh (t) : (pairedPart K x t:ℂ) = r • f (r*t) := by
    rw [pairedPart_coe,he,← smul_neg,rowPart_smul _ _ hr.le,rowPart_smul _ _ hr.le,← smul_add]
    unfold f
    rw [mul_div_cancel_left₀ _ hr.ne']
  rw [← integral_complex_ofReal]
  simp_rw [hh]
  rw [integral_smul,← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.smul_integral_comp_mul_left f r,mul_zero,
    intervalIntegral.integral_of_le (mul_pos hr hT).le]

/-- A common first-order correction on the two signs cancels after
integration on the entire truncated interval.
Paper: Successive sections, Section 4, first estimate in (7). -/
theorem pairedPart_drift (hd : 0 < d) (x : MatE d) (hn : 0 < ‖K.proj x‖)
    {T ε : ℝ} (hT : 0 < T) (P : ℝ → ℝ → ℂ) :
    let r := probeRadius K x
    let X := endpointMatrix K x
    let G := symPart (toMat x)
    (∀ s ∈ Ioc (0:ℝ) (r*T), ∀ u, ‖rowTilt X G (s/r) (line u) - (leading s u + P s u)‖ ≤ ε) →
    (∀ s ∈ Ioc (0:ℝ) (r*T), ∀ u, ‖rowTilt X G (-(s/r)) (-line u) - (leading s u - P s u)‖ ≤ ε) →
    |(∫ t in Ioc 0 T, pairedPart K x t) - 1/2| ≤
      ε*(r*T) + 2*Real.exp (-(r*T)^2/2)/(r*T)^2 := by
  intro r X G h1 h2
  have hr : 0 < r := by unfold r probeRadius;positivity
  have h := truncated_drift X G (mul_pos hr hT) hr P h1 h2
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    pairedPart_rescale K hd x hn hT,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  exact h

end PilotWidth
end EllipsoidFitting.CriticalCLT
