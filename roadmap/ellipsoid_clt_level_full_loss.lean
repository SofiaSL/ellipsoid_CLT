import roadmap.ellipsoid_clt_level_probe_estimate
import roadmap.ellipsoid_clt_level_boundary

/-! # Full loss at an arbitrary pilot level -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Filter Set Real
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow
open private PilotWidth.energy_int PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail
variable {d m : ℕ} (θ : ℝ) (K : SectionCone (MatE d))

def increment (g : Fin d → ℝ) :=
  (K.cut (rowVector θ g)).dimension - K.dimension + 1

def boundaryCost (T : ℝ) (g : Fin d → ℝ) : ℝ :=
  ∫ x in boundary θ K T g, K.energy x ∂stdGaussian (MatE d)

theorem boundaryCost_integrable (T : ℝ) :
    Integrable (boundaryCost θ K T) (standardPointLaw d) := by
  let S := {p : (Fin d → ℝ) × MatE d | p.2 ∈ boundary θ K T p.1}
  have he : boundaryCost θ K T = fun g =>
      ∫ x, S.indicator (fun p => K.energy p.2) (g,x) ∂stdGaussian (MatE d) := by
    funext g
    rw [boundaryCost, ← integral_indicator (boundary_meas θ K T g)]
    rfl
  have hm : Measurable (S.indicator (fun p => K.energy p.2)) :=
    (K.continuous_energy.measurable.comp measurable_snd).indicator (boundary_measurable θ K T)
  refine Integrable.of_bound ?_ K.dimension ?_
  · rw [he]
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := stdGaussian (MatE d))).aestronglyMeasurable
  · refine .of_forall fun g => ?_
    have hn : 0 ≤ boundaryCost θ K T g := integral_nonneg K.energy_nonneg
    rw [Real.norm_of_nonneg hn]
    exact setIntegral_le_integral (PilotWidth.energy_int K) (.of_forall K.energy_nonneg)

theorem loss_bounds {T : ℝ} (hT : 0 ≤ T) (g : Fin d → ℝ) :
    0 ≤ loss θ K T g ∧
    2 * loss θ K T g ≤ 1-increment θ K g ∧
    1-increment θ K g ≤ 2 * loss θ K T g + boundaryCost θ K T g ∧
    1-increment θ K g ≤ (d:ℝ)^2 := by
  let a := ofMat (row θ g)
  let μ := stdGaussian (MatE d)
  have hh (x : MatE d) := K.drop_le_full hT x a
  have hm : Continuous (fun x : MatE d => K.drop T x a) := by
    simpa only [Function.comp_def] using (K.drop_continuous T).comp
      (show Continuous (fun x : MatE d => (x,a)) from continuous_id.prodMk continuous_const)
  have hl : Integrable (fun x => K.drop T x a) μ := by
    refine (PilotWidth.energy_int K).mono_nonneg hm.aestronglyMeasurable
      (.of_forall fun x => (K.drop_bounds hT x a).1) (.of_forall fun x => ?_)
    linarith [hh x,K.energy_nonneg x,(K.cut a).energy_nonneg x]
  have ht : 1-increment θ K g = ∫ x, K.energy x - (K.cut a).energy x ∂μ := by
    rw [integral_sub (PilotWidth.energy_int K) (PilotWidth.energy_int (K.cut a))]
    unfold increment SectionCone.dimension
    unfold a rowVector
    ring
  have hB := boundary_meas θ K T g
  refine ⟨integral_nonneg (fun x => (K.drop_bounds hT x a).1),?_,?_,?_⟩
  · rw [ht, loss, ← integral_const_mul]
    exact integral_mono (hl.const_mul _) ((PilotWidth.energy_int K).sub (PilotWidth.energy_int (K.cut a))) hh
  · rw [ht, loss, ← integral_const_mul, boundaryCost, ← integral_indicator hB]
    unfold truncated
    rw [
      ← integral_add (hl.const_mul 2) ((PilotWidth.energy_int K).indicator hB)]
    refine integral_mono ((PilotWidth.energy_int K).sub (PilotWidth.energy_int (K.cut a)))
      ((hl.const_mul 2).add ((PilotWidth.energy_int K).indicator hB)) fun x => ?_
    by_cases hx : x ∈ boundary θ K T g
    · rw [indicator_of_mem hx]
      linarith [(K.cut a).energy_nonneg x,(K.drop_bounds hT x a).1]
    rw [indicator_of_notMem hx,add_zero,K.drop_eq_of_not_escapes hT x a hx]
  · have hn : 0 ≤ (K.cut a).dimension := integral_nonneg (K.cut a).energy_nonneg
    change 1-((K.cut a).dimension - K.dimension + 1) ≤ _
    linarith [PilotWidth.dim_bound K]

theorem increment_bound {T : ℝ} (hT : 0 ≤ T) (g : Fin d → ℝ) :
    increment θ K g ^ 2 ≤ 1 + 4*(loss θ K T g)^2 + 2*(d:ℝ)^2 * boundaryCost θ K T g := by
  obtain ⟨h0,h1,h2,h3⟩ := loss_bounds θ K hT g
  have h := mul_le_mul
    (show 1-increment θ K g - 2*loss θ K T g ≤ boundaryCost θ K T g by linarith)
    (show 1-increment θ K g + 2*loss θ K T g ≤ 2*(d:ℝ)^2 by linarith)
    (by linarith) (by linarith)
  linarith

theorem escapeProbability_eq (T : ℝ) :
    escapeProbability θ K T =
      ∫ g, (stdGaussian (MatE d)).real (boundary θ K T g) ∂standardPointLaw d := by
  let S := {p : (Fin d → ℝ) × MatE d | p.2 ∈ boundary θ K T p.1}
  have hs := boundary_measurable θ K T
  unfold escapeProbability
  have hf : Integrable (S.indicator (1 : (Fin d → ℝ) × MatE d → ℝ))
      ((standardPointLaw d).prod (stdGaussian (MatE d))) := (integrable_const (1:ℝ)).indicator hs
  rw [← integral_indicator_one hs, integral_prod _ hf]
  refine integral_congr_ae (.of_forall fun g => ?_)
  exact integral_indicator_one (μ := stdGaussian (MatE d)) (boundary_meas θ K T g)

theorem boundaryCost_bound (v : Fin m → Fin d → ℝ) (l : ℕ) (T : ℝ) (g : Fin d → ℝ)
    {R : ℝ} (hR : 0 < R) :
    boundaryCost θ (prefixCone v l) T g ≤ 3*(d:ℝ)^4/R +
      R*(stdGaussian (MatE d)).real (boundary θ (prefixCone v l) T g) := by
  let C := prefixCone v l
  let B := boundary θ C T g
  let S := initialProbe ⁻¹' B
  have hb : MeasurableSet B := boundary_meas θ C T g
  have hp := initialProbe_preserving d
  have hs : MeasurableSet S := hp.measurable hb
  have hi := (haar_norm_memLp d).integrable_sq.div_const R
  have hj := (integrable_const (μ := rowNoiseLaw d) R).indicator hs
  change (∫ x in B, C.energy x ∂stdGaussian (MatE d)) ≤ _ + R*(stdGaussian (MatE d)).real B
  rw [← integral_indicator hb, ← hp.map_eq, integral_map hp.measurable.aemeasurable
    (C.continuous_energy.measurable.indicator hb).aestronglyMeasurable, hp.map_eq]
  have hF := (hp.integrable_comp (C.continuous_energy.measurable.indicator hb).aestronglyMeasurable).mpr
    ((PilotWidth.energy_int C).indicator hb)
  refine (integral_mono hF (hi.fun_add hj)
    (fun z => ?_)).trans ?_
  · by_cases hz : z ∈ S
    · change B.indicator C.energy (initialProbe z) ≤ _
      rw [indicator_of_mem hz, indicator_of_mem (show initialProbe z ∈ B from hz)]
      unfold C
      rw [prefixCone_energy]
      refine (prefixEnergy_bounds v l _).2.trans ?_
      let X := frobInner (haarMatrix z) (haarMatrix z)
      change X ≤ X^2/R + R
      rw [← sub_le_iff_le_add, le_div_iff₀ hR]
      nlinarith [sq_nonneg (X-R),sq_nonneg X]
    · change B.indicator C.energy (initialProbe z) ≤ _
      rw [indicator_of_notMem hz, indicator_of_notMem (show initialProbe z ∉ B from hz), add_zero]
      positivity
  · rw [integral_add hi hj,integral_div,integral_indicator_const _ hs,smul_eq_mul,mul_comm _ R]
    unfold S
    rw [hp.measureReal_preimage hb.nullMeasurableSet]
    exact add_le_add (div_le_div_of_nonneg_right (haar_norm_fourth d) hR.le) le_rfl

theorem mean_boundaryCost_bound (v : Fin m → Fin d → ℝ) (l : ℕ) (T : ℝ)
    {R : ℝ} (hR : 0 < R) :
    (∫ g, boundaryCost θ (prefixCone v l) T g ∂standardPointLaw d) ≤
      3*(d:ℝ)^4/R + R*escapeProbability θ (prefixCone v l) T := by
  let C := prefixCone v l
  have hs : Integrable (fun g => (stdGaussian (MatE d)).real (boundary θ C T g))
      (standardPointLaw d) := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun g => ?_)
    · exact ((measurable_measure_prodMk_left (ν := stdGaussian (MatE d))
        (boundary_measurable θ C T)).ennreal_toReal).aestronglyMeasurable
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have h := integral_mono (boundaryCost_integrable θ C T)
    ((integrable_const (3*(d:ℝ)^4/R)).fun_add (hs.const_mul R)) (fun g =>
      boundaryCost_bound θ v l T g hR)
  rw [integral_add (integrable_const _) (hs.const_mul R), integral_const,probReal_univ,
    one_smul, integral_const_mul] at h
  rw [escapeProbability_eq]
  exact h

end EllipsoidFitting.CriticalCLT.Level
