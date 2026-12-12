import roadmap.ellipsoid_clt_support_from_mean
import roadmap.ellipsoid_clt_row_direction

/-!
# Gaussian polynomial tests at a normalized projection
-/
noncomputable section
open Real Finset MeasureTheory Matrix Filter ProbabilityTheory
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Spectral
open SupportAlignment TighterWindow BlockSampling
variable {d m : ℕ}

def unitProj (K : SectionCone (MatE d)) (g : MatE d) : MatE d :=
  ‖K.proj g‖⁻¹ • K.proj g

def secondTest (g : MatE d) : Mat d :=
  (√((d:ℝ)/2)/3) • (GOE.normalized g ^ 2 - 1)

def thirdTest (g : MatE d) : Mat d :=
  (√((d:ℝ)/2)/4) • (GOE.normalized g ^ 3 - (2:ℝ) • GOE.normalized g)

def mixed (K : SectionCone (MatE d)) (P : MatE d → Mat d) :=
  ∫ g, ⟪ofMat (P g),unitProj K g⟫ ∂stdGaussian (MatE d)

/-- The two tests in equation (1) of Completing a narrow pilot cone. -/
def MixedBound (K : SectionCone (MatE d)) (a : ℝ) : Prop :=
  |mixed K secondTest| ≤ a*√K.dimension ∧ |mixed K thirdTest| ≤ a*√K.dimension

theorem unitProj_meas (K : SectionCone (MatE d)) : Measurable (unitProj K) :=
  K.continuous_proj.measurable.norm.inv.smul K.continuous_proj.measurable

theorem unitProj_mem (K : SectionCone (MatE d)) (g : MatE d) : unitProj K g ∈ K :=
  K.smul_mem _ (K.proj_mem g) _ (by positivity : 0 ≤ ‖K.proj g‖⁻¹)

theorem unitProj_norm (K : SectionCone (MatE d)) (g : MatE d) (h : K.energy g ≠ 0) :
    ‖unitProj K g‖ = 1 := by
  have hn : ‖K.proj g‖ ≠ 0 := fun hn => h (by rw [K.energy_eq,hn]; norm_num)
  rw [unitProj,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn]

theorem unitProj_zero (K : SectionCone (MatE d)) (g : MatE d) (h : K.energy g = 0) :
    unitProj K g = 0 := by
  rw [K.energy_eq,sq_eq_zero_iff] at h
  rw [unitProj,h,_root_.inv_zero,zero_smul]

theorem unitProj_le (K : SectionCone (MatE d)) (g : MatE d) : ‖unitProj K g‖ ≤ 1 := by
  by_cases h : K.energy g = 0
  · rw [unitProj_zero _ _ h,norm_zero]; exact zero_le_one
  · exact (unitProj_norm _ _ h).le

theorem unitProj_pair (K : SectionCone (MatE d)) (hk : ∀ u ∈ K, (toMat u).IsSymm)
    (g : MatE d) : ⟪ofMat (rawGOE g),unitProj K g⟫ = ‖K.proj g‖ := by
  rw [rawGOE_pair g _ (hk _ (unitProj_mem K g)),unitProj,real_inner_smul_right,K.inner_proj]
  by_cases he : ‖K.proj g‖ = 0
  · simp [he]
  field_simp

theorem poly_eq (q p : ℝ) (g : MatE d) :
    polyGOE q p g = rawGOE g + q • secondTest g + p • thirdTest g := by
  simp only [polyGOE,corrected,rawGOE,secondTest,thirdTest,GOE.normalized,
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2),smul_smul,← mul_div_assoc,
    show (3:ℕ) = 2+1 by decide,pow_succ _ 2,sq]

theorem corrected_sym (q p : ℝ) (g : MatE d) : (correctedGOE q p g).IsHermitian := by
  have hn : (GOE.normalized g).IsHermitian :=
    (symPart_isHermitian (toMat g)).smul (IsSelfAdjoint.all _)
  change (centerSpectrum (polyGOE q p g)).IsHermitian
  rw [centerSpectrum,poly_eq]
  apply IsHermitian.sub _ (isHermitian_one.smul (IsSelfAdjoint.all _))
  apply IsHermitian.add
  · exact (symPart_isHermitian (toMat g)).add
      ((((hn.pow 2).sub isHermitian_one).smul (IsSelfAdjoint.all _)).smul (IsSelfAdjoint.all _))
  · exact (((hn.pow 3).sub (hn.smul (IsSelfAdjoint.all _))).smul
      (IsSelfAdjoint.all _)).smul (IsSelfAdjoint.all _)

theorem corrected_int {q p : ℝ} (hd : 2 ≤ d) (hq : |q| ≤ 1) (hp : |p| ≤ 1) :
    Integrable (fun g => ‖ofMat (correctedGOE q p g)‖) (stdGaussian (MatE d)) := by
  have hc : Continuous (ofMat (d:=d)) := by unfold ofMat; fun_prop
  exact ((memLp_two_iff_integrable_sq
    ((hc.measurable.comp (corrected_meas d q p)).norm.aestronglyMeasurable)).mpr
      (corrected_moment hd hq hp).1).integrable (by norm_num)

theorem poly_int {q p : ℝ} (hd : 2 ≤ d) (hq : |q| ≤ 1) (hp : |p| ≤ 1) :
    Integrable (fun g => ‖ofMat (polyGOE q p g)‖) (stdGaussian (MatE d)) := by
  have hd' : 0 < d := by omega
  have hc : Continuous (fun g : MatE d => ‖ofMat (polyGOE q p g)‖) := by
    have h := continuous_toMat (d:=d)
    unfold ofMat polyGOE corrected symPart
    fun_prop
  refine ((cost_poly hd' hq hp).1.add (corrected_int hd hq hp)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (cost_norm hd' _) le_rfl)

theorem poly_meas (q p : ℝ) : Measurable (polyGOE (d:=d) q p) := by
  have h := continuous_toMat (d:=d)
  apply Continuous.measurable
  unfold polyGOE corrected symPart; fun_prop

theorem pair_int (K : SectionCone (MatE d)) {q p : ℝ}
    (hd : 2 ≤ d) (hq : |q| ≤ 1) (hp : |p| ≤ 1) :
    Integrable (fun g => ⟪ofMat (polyGOE q p g),unitProj K g⟫) (stdGaussian (MatE d)) := by
  have hc : Continuous (ofMat (d:=d)) := by unfold ofMat; fun_prop
  refine (poly_int hd hq hp).mono' (((hc.measurable.comp (poly_meas q p)).inner
    (unitProj_meas K)).aestronglyMeasurable) (ae_of_all _ fun g => ?_)
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (unitProj_le K g))

theorem poly_pair (K : SectionCone (MatE d)) (hk : ∀ u ∈ K, (toMat u).IsSymm)
    (q p : ℝ) (g : MatE d) : ⟪ofMat (polyGOE q p g),unitProj K g⟫ =
      ‖K.proj g‖ + q * ⟪ofMat (secondTest g),unitProj K g⟫ +
        p * ⟪ofMat (thirdTest g),unitProj K g⟫ := by
  rw [poly_eq]
  change ⟪ofMat (rawGOE g) + q • ofMat (secondTest g) + p • ofMat (thirdTest g),unitProj K g⟫ = _
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,unitProj_pair K hk]

theorem width_lower (K : SectionCone (MatE d)) :
    Integrable (fun g => ‖K.proj g‖) (stdGaussian (MatE d)) ∧
    √K.dimension - 2 ≤ ∫ g, ‖K.proj g‖ ∂stdGaussian (MatE d) := by
  have h : LipschitzWith 1 (fun g => ‖K.proj g‖) := LipschitzWith.of_dist_le_mul fun g f =>
    (dist_norm_norm_le _ _).trans (K.proj_lipschitz.dist_le_mul g f)
  have hm : 0 ≤ ∫ g, ‖K.proj g‖ ∂stdGaussian (MatE d) := integral_nonneg fun _ => norm_nonneg _
  have hh := sq_mean_ge_matE h
  simp only [K.proj_norm_sq] at hh
  refine ⟨integrable_of_lipschitz h,sub_le_iff_le_add.mpr (sqrt_le_iff.mpr ⟨by positivity,?_⟩)⟩
  unfold SectionCone.dimension
  nlinarith

theorem poly_pair_mean (K : SectionCone (MatE d)) (hk : ∀ u ∈ K, (toMat u).IsSymm)
    {q p : ℝ} (hd : 2 ≤ d) {a : ℝ} (h : MixedBound K a) :
    √K.dimension * (1-a*(|q|+|p|)) - 2 ≤
      ∫ g, ⟪ofMat (polyGOE q p g),unitProj K g⟫ ∂stdGaussian (MatE d) := by
  obtain ⟨hi,hw⟩ := width_lower K
  have hi₂ : Integrable (fun g => ⟪ofMat (secondTest g),unitProj K g⟫) (stdGaussian (MatE d)) := by
    have h' := (pair_int K hd (q:=1) (p:=0) (by norm_num) (by norm_num)).sub hi
    simpa only [show ∀ (f g : MatE d → ℝ), f-g = fun x => f x - g x from fun _ _ => rfl,poly_pair K hk,one_mul,zero_mul,add_zero,add_sub_cancel_left] using h'
  have hi₃ : Integrable (fun g => ⟪ofMat (thirdTest g),unitProj K g⟫) (stdGaussian (MatE d)) := by
    have h' := (pair_int K hd (q:=0) (p:=1) (by norm_num) (by norm_num)).sub hi
    simpa only [show ∀ (f g : MatE d → ℝ), f-g = fun x => f x - g x from fun _ _ => rfl,poly_pair K hk,one_mul,zero_mul,add_zero,add_sub_cancel_left] using h'
  simp_rw [poly_pair K hk]
  rw [integral_add (hi.fun_add (hi₂.const_mul q)) (hi₃.const_mul p),
    integral_add hi (hi₂.const_mul q),integral_const_mul,integral_const_mul]
  have hbound (s y : ℝ) (hy : |y| ≤ a*√K.dimension) : -(|s| *(a*√K.dimension)) ≤ s*y := by
    apply le_trans _ (neg_abs_le _)
    rw [abs_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  have h1 := hbound q _ h.1
  have h2 := hbound p _ h.2
  unfold mixed at h1 h2
  linarith only [h1,h2,hw]

end EllipsoidFitting.CriticalCLT.Spectral
