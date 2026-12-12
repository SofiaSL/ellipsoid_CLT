import roadmap.ellipsoid_clt_section_characteristic
import roadmap.ellipsoid_clt_goe_variance
import tighter.features_regularity

/-!
# Initial width and second moments of the incoming row

The fourth moment of the Gaussian norm controls the initial cap error.
For a fixed history the exact covariance of the incoming row bounds
the second moment of the truncated loss through a tangent inequality.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Filter Set Real
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT
open TighterWindow

variable {d m : ℕ}

/-! ## Removing the initial cap in expectation -/

private theorem capped_gap (v : Fin m → Fin d → ℝ) (z : RowNoise d) :
    |prefixEnergy v 0 (canonicalGaussian z.2.2) - energyRV d 0 z| ≤
      frobInner (haarMatrix z) (haarMatrix z) := by
  have h1 : 0 ≤ prefixEnergy v 0 (canonicalGaussian z.2.2) ∧
      prefixEnergy v 0 (canonicalGaussian z.2.2) ≤ frobInner (haarMatrix z) (haarMatrix z) :=
    prefixEnergy_bounds _ _ _
  have h2 : 0 ≤ energyRV d 0 z ∧
      energyRV d 0 z ≤ frobInner (haarMatrix z) (haarMatrix z) :=
    projectionEnergy_bounds _ _
  rw [abs_le]
  constructor <;> linarith

theorem prefixCone_initial_estimate (hd : 50 ≤ d) (v : Fin m → Fin d → ℝ) {R : ℝ}
    (hR : 0 < R) :
    |(prefixCone v 0).dimension - haarCenter d| ≤
      3*(d:ℝ)^4/R + R*(8 * exp (-(d / 12500 : ℝ))) := by
  let B := {z : RowNoise d | prefixEnergy v 0 (canonicalGaussian z.2.2) ≠ energyRV d 0 z}
  have hb : MeasurableSet B := by
    have hm : Measurable (fun z : RowNoise d => prefixEnergy v 0 (canonicalGaussian z.2.2)) := by
      simp_rw [← prefixCone_energy]
      exact (prefixCone v 0).continuous_energy.measurable.comp (initialProbe_preserving d).measurable
    have hc : Measurable (energyRV d 0) := by
      rw [show energyRV d 0 = _ from funext (energyRV_eq_coneSup_sq (d := d))]
      exact (continuous_coneSup.pow 2).measurable.comp (initialProbe_preserving d).measurable
    exact (measurableSet_eq_fun hm hc).compl
  have hbad : (rowNoiseLaw d).real B ≤ 8 * exp (-(d / 12500 : ℝ)) := by
    simpa [B, energyRV_eq_coneSup_sq, prefixEnergy, InSectionCone] using initial_uncap_tail hd
  have hi := (haar_norm_memLp d).integrable_sq.div_const R
  have hj := (integrable_const (μ := rowNoiseLaw d) R).indicator hb
  rw [prefixCone_dimension, ← statDimension_zero, statDimension, ← integral_sub
    (integrable_prefixEnergy v 0) ((energyRV_memLp d 0).integrable (by norm_num)),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.fun_add hj) (.of_forall fun z => ?_)).trans ?_
  · by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, Real.norm_eq_abs]
      refine (capped_gap v z).trans ?_
      let X := frobInner (haarMatrix z) (haarMatrix z)
      change X ≤ X^2/R + R
      rw [← sub_le_iff_le_add, le_div_iff₀ hR]
      nlinarith [sq_nonneg (X-R),sq_nonneg X]
    · have he : prefixEnergy v 0 (canonicalGaussian z.2.2) = energyRV d 0 z :=
        not_ne_iff.mp hz
      rw [he, sub_self, norm_zero, indicator_of_notMem hz, add_zero]
      positivity
  · rw [integral_add hi hj, integral_div, integral_indicator_const _ hb, smul_eq_mul, mul_comm _ R]
    exact add_le_add (div_le_div_of_nonneg_right (haar_norm_fourth d) hR.le)
      (mul_le_mul_of_nonneg_left hbad hR.le)

/-- The initial statistical dimension is within one of the uncapped
mean uniformly in the number and values of the rows.
Paper: Successive sections, Section 5, initialization of (10). -/
theorem prefixCone_initial_bound : ∀ᶠ d : ℕ in atTop, ∀ {m : ℕ} (v : Fin m → Fin d → ℝ),
    |(prefixCone v 0).dimension - haarCenter d| ≤ 1 := by
  have h : Tendsto (fun d : ℕ => (d:ℝ)^4 * exp (-(d / 12500 : ℝ))) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4:ℕ) : ℝ)
      (12500:ℝ)⁻¹ (by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, Real.rpow_natCast, div_eq_mul_inv, mul_comm] using ht
  filter_upwards [eventually_ge_atTop 50,
    h.eventually_lt_const (by norm_num : (0:ℝ) < 1/96)] with d hd he
  intro m v
  have hD : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  refine (prefixCone_initial_estimate hd v (R := 6*(d:ℝ)^4) (by positivity)).trans ?_
  rw [show 3*(d:ℝ)^4 / (6*d^4) = 1/2 by field_simp; ring]
  linarith

/-! ## Covariance including the trace bias -/

namespace RowVariation

/-- Pairing used by the truncated one-row loss. -/
def pairing (x : MatE d) (g : Fin d → ℝ) := ⟪ofMat (pilotRowDirection g),x⟫

theorem pairing_eq (x : MatE d) (g : Fin d → ℝ) :
    pairing x g = (Real.sqrt 2*d)⁻¹ * (g ⬝ᵥ (toMat x *ᵥ g) - (toMat x).trace +
      (4/(d:ℝ))*(toMat x).trace) := by
  rw [pairing, real_inner_comm, inner_ofMat, frobInner_comm, pilotRowDirection_inner]
  ring

private theorem centered_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (h : Integrable f μ)
    (h2 : Integrable (fun g => f g ^ 2) μ) (hz : (∫ g, f g ∂μ) = 0) (b c : ℝ) :
    Integrable (fun g => (b*(f g+c))^2) μ ∧
    (∫ g, (b*(f g+c))^2 ∂μ) = b^2*((∫ g, f g^2 ∂μ) + c^2) := by
  have he (x : ℝ) : (b*(x+c))^2 = b^2*(x^2 + 2*c*x + c^2) := by ring
  have hi := h2.fun_add (h.const_mul (2*c))
  simp_rw [he]
  refine ⟨(hi.fun_add (integrable_const _)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add hi (integrable_const _),
    integral_add h2 (h.const_mul _), integral_const_mul, hz]
  simp

/-- The centering shift 4/d contributes exactly 8 times the squared
normalized trace to the numerator of the second moment.
Paper: Successive sections, Section 4, variance in (7). -/
theorem pairing_second (x : MatE d) (hx : (toMat x).IsHermitian) :
    Integrable (fun g => pairing x g ^ 2) (standardPointLaw d) ∧
    (∫ g, pairing x g ^ 2 ∂standardPointLaw d) =
      (‖x‖^2 + 8*((toMat x).trace / (d:ℝ))^2) / (d:ℝ)^2 := by
  let f := fun g => g ⬝ᵥ (toMat x *ᵥ g) - (toMat x).trace
  have hf : Integrable f (stdGaussianPi d) := by
    simpa only [pow_one] using integrable_quadForm_centered_pow hx (j := 1) (by norm_num)
  have hi := centered_shift hf (integrable_quadForm_centered_pow hx (j := 2) (by norm_num))
    (quadForm_centered_moments hx).1 (Real.sqrt 2*d)⁻¹ ((4/(d:ℝ))*(toMat x).trace)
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
    (∫ g, pairing x g ^ 2 ∂standardPointLaw d) ≤
      (1+8/(d:ℝ)) * ‖x‖^2 / (d:ℝ)^2 := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht := trace_sq_le_frob (toMat x)
  rw [← norm_sq_ofMat, ofMat_toMat] at ht
  rw [(pairing_second x hx).2]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  field_simp
  linarith

end RowVariation

/-! ## Truncating a cut before averaging -/

namespace SectionCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] (K : SectionCone E)

/-- Loss of half the squared projection length with the line minimization
restricted to [-T,T]. -/
def drop (T : ℝ) (x a : E) :=
  (K.energy x - sInf ((fun t : ℝ => K.energy (x+t • a)) '' Icc (-T) T))/2

theorem drop_bounds {T : ℝ} (hT : 0 ≤ T) (x a : E) :
    0 ≤ K.drop T x a ∧ K.drop T x a ≤ T * |⟪a,K.proj x⟫| := by
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (neg_le_self hT))
    (K.continuous_energy.comp (show Continuous (fun t : ℝ => x+t • a) by fun_prop)).continuousOn
  have he : sInf ((fun t : ℝ => K.energy (x+t • a)) '' Icc (-T) T) = K.energy (x+s • a) := by
    apply IsLeast.csInf_eq
    refine ⟨mem_image_of_mem _ hs,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hm ht
  have hz : K.energy (x+s • a) ≤ K.energy x := by
    have h := hm (show (0:ℝ) ∈ Icc (-T) T from ⟨neg_nonpos.mpr hT,hT⟩)
    simpa using h
  have hl := K.energy_tangent x a 0 s
  rw [zero_smul, add_zero, sub_zero] at hl
  have hb : -(s * ⟪a,K.proj x⟫) ≤ T * |⟪a,K.proj x⟫| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hs) (abs_nonneg _)
  rw [drop, he]
  constructor <;> linarith

theorem drop_continuous (T : ℝ) : Continuous (fun p : E × E => K.drop T p.1 p.2) := by
  unfold drop
  refine ((K.continuous_energy.comp continuous_fst).sub ?_).div_const _
  exact isCompact_Icc.continuous_sInf
    (f := fun p : E × E => fun t : ℝ => K.energy (p.1+t • p.2))
    (K.continuous_energy.comp (by fun_prop))

end SectionCone

/-! ## Second moment with an arbitrary independent probe law -/

namespace RowVariation

variable (K : SectionCone (MatE d))

/-- Pointwise truncated loss in response to the original Gaussian vector g. -/
def truncated (T : ℝ) (x : MatE d) (g : Fin d → ℝ) :=
  K.drop T x (ofMat (pilotRowDirection g))

theorem truncated_measurable (T : ℝ) :
    Measurable (fun p : MatE d × (Fin d → ℝ) => truncated K T p.1 p.2) := by
  have ha : Measurable (fun g : Fin d → ℝ => ofMat (pilotRowDirection g)) := by
    unfold ofMat pilotRowDirection vecMulVec
    fun_prop
  have hb : Measurable (fun p : MatE d × (Fin d → ℝ) =>
      (p.1, ofMat (pilotRowDirection p.2))) := measurable_fst.prodMk (ha.comp measurable_snd)
  simpa only [Function.comp_def, truncated] using (K.drop_continuous T).measurable.comp hb

theorem truncated_pointwise (hd : 0 < d) {T : ℝ} (hT : 0 ≤ T) (x : MatE d)
    (hx : (toMat (K.proj x)).IsHermitian) :
    Integrable (fun g => truncated K T x g ^ 2) (standardPointLaw d) ∧
    (∫ g, truncated K T x g ^ 2 ∂standardPointLaw d) ≤
      (T^2*(1+8/(d:ℝ))/(d:ℝ)^2)*K.energy x := by
  have hi := ((pairing_second _ hx).1).const_mul (T^2)
  have he (g : Fin d → ℝ) : truncated K T x g ^ 2 ≤ T^2*pairing (K.proj x) g ^ 2 := by
    obtain ⟨ha,hb⟩ := K.drop_bounds hT x (ofMat (pilotRowDirection g))
    simpa only [pairing, truncated, mul_pow, sq_abs] using pow_le_pow_left₀ ha hb 2
  have hm : Measurable (truncated K T x) := by
    simpa only [Function.comp_def] using (truncated_measurable K T).comp
      (show Measurable (fun g : Fin d → ℝ => (x,g)) from measurable_const.prodMk measurable_id)
  have h := hi.mono_nonneg (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) (.of_forall he)
  refine ⟨h, (integral_mono h hi he).trans ?_⟩
  rw [integral_const_mul, K.energy_eq]
  exact (mul_le_mul_of_nonneg_left (pairing_second_bound hd _ hx)
    (sq_nonneg T)).trans_eq (by ring)

/-- Averaging over the probe first retains the pointwise second-moment
bound. The law may also be that of a perturbed Gaussian objective.
Paper: Successive sections, Sections 4–5, truncated losses in (7) and (12). -/
theorem truncated_second (hd : 0 < d) {T : ℝ} (hT : 0 ≤ T)
    (hs : ∀ x ∈ K, (toMat x).IsHermitian)
    {μ : Measure (MatE d)} [IsProbabilityMeasure μ] (hi : Integrable K.energy μ) :
    let D := fun g => ∫ x, truncated K T x g ∂μ
    Integrable (fun g => D g ^ 2) (standardPointLaw d) ∧
    (∫ g, D g ^ 2 ∂standardPointLaw d) ≤
      (T^2*(1+8/(d:ℝ))/(d:ℝ)^2)*(∫ x, K.energy x ∂μ) := by
  let C := T^2*(1+8/(d:ℝ))/(d:ℝ)^2
  let F := fun p : MatE d × (Fin d → ℝ) => truncated K T p.1 p.2
  let ν := standardPointLaw d
  have hm : Measurable F := truncated_measurable _ _
  have hp (x : MatE d) := truncated_pointwise K hd hT x (hs _ (K.proj_mem x))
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

/-- Truncated conditional mean loss for the pilot process, in units of
half the squared projection length. -/
def truncatedMean (v : Fin m → Fin d → ℝ) (l : ℕ) (T : ℝ) (g : Fin d → ℝ) :=
  ∫ x, truncated (prefixCone v l) T x g ∂stdGaussian (MatE d)

theorem truncatedMean_second (hd : 0 < d) (v : Fin m → Fin d → ℝ) (l : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun g => truncatedMean v l T g ^ 2) (standardPointLaw d) ∧
    (∫ g, truncatedMean v l T g ^ 2 ∂standardPointLaw d) ≤
      (T^2*(1+8/(d:ℝ))/(d:ℝ)^2)*(prefixCone v l).dimension := by
  have hi : Integrable (prefixCone v l).energy (stdGaussian (MatE d)) := by
    refine integrable_norm_sq_matE.mono_nonneg (prefixCone v l).continuous_energy.aestronglyMeasurable
      (.of_forall (prefixCone v l).energy_nonneg) (.of_forall (prefixCone v l).energy_le)
  exact truncated_second _ hd hT (fun x hx => ((mem_prefixCone v l x).mp hx).1.isHermitian) hi

/-- At the manuscript cutoff T = p / ρ, no dimension-dependent growth
remains in the conditional second moment.
Paper: Successive sections, Section 4, truncated part of (7). -/
theorem truncatedMean_cutoff (hd : 0 < d) (v : Fin m → Fin d → ℝ) (l : ℕ)
    {p : ℝ} (hp : 0 ≤ p) :
    (∫ g, truncatedMean v l (p / (Real.sqrt (prefixCone v l).dimension / d)) g ^ 2
      ∂standardPointLaw d) ≤ (1+8/(d:ℝ))*p^2 := by
  let δ := (prefixCone v l).dimension
  have hn : 0 ≤ δ := integral_nonneg (prefixCone v l).energy_nonneg
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  refine (truncatedMean_second hd v l (T := p / (Real.sqrt δ / d)) (by positivity)).2.trans ?_
  change _ * δ ≤ _
  rcases hn.eq_or_lt with h|h
  · rw [← h, mul_zero]
    positivity
  · rw [div_pow, div_pow, Real.sq_sqrt hn]
    field_simp
    exact le_rfl

end RowVariation
end EllipsoidFitting.CriticalCLT
