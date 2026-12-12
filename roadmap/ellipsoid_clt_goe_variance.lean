import roadmap.ellipsoid_clt_initial_uncap
import roadmap.ellipsoid_clt_haar_energy
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Second moments from the initial energy CLT

The variance limit for the unstretched Gaussian projection follows from the
initial characteristic-function limit. The finite-dimensional exponential
tail for the standardized GOE energy supplies an integrable majorant for its
squared tail. The layer-cake formula then transfers the second moment.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped Topology

namespace EllipsoidFitting.CriticalCLT
open EllipsoidFitting.TighterWindow

/-! ## Identifying the two projection statistics -/

/-- The variational quadratic maximum on the PSD cone is the squared
support of the PSD ball for the same Gaussian input. -/
theorem projectionEnergy_eq_coneSup_sq {d : ℕ} (g : MatE d) :
    projectionEnergy 0 (symPart (toMat g)) = coneSup g ^ 2 := by
  let hS := symPart_isHermitian (toMat g)
  let p := fun i => max (hS.eigenvalues i) 0
  let q := fun i => max (-hS.eigenvalues i) 0
  let P := specMat hS p
  let Q := specMat hS q
  have he : symPart (toMat g) = P - Q := by
    have hdiff : (fun i => p i - q i) = hS.eigenvalues := by
      funext i
      unfold p q
      rcases le_total 0 (hS.eigenvalues i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
      · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
    unfold P Q
    rw [← specMat_sub, hdiff]
    exact eq_specMat_eigenvalues hS
  have hqp : frobInner Q P = 0 := by
    rw [frobInner_specMat]
    apply Finset.sum_eq_zero
    intro i _
    rcases le_total 0 (hS.eigenvalues i) with hi | hi
    · simp [q, neg_nonpos.mpr hi]
    · simp [p, hi]
  rw [coneSup_eq_posPart, Real.sq_sqrt (frobInner_self_nonneg _)]
  change _ = frobInner P P
  rw [projectionEnergy, he]
  simp only [stretchTrace, zero_mul, zero_smul, add_zero]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨P, posSemidef_iff_loewnerLB_zero.mpr
      (loewnerLB_specMat hS fun i => le_max_right _ _), ?_⟩
    rw [frobInner_sub_left, hqp]
    ring
  · rintro _ ⟨X,hX,rfl⟩
    have hx : 0 ≤ frobInner Q X := frobInner_specMat_nonneg hS (fun _ => le_max_right _ _) hX
    have h := frobInner_self_nonneg (X-P)
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right, frobInner_comm X P] at h
    rw [frobInner_sub_left]
    linarith

theorem energyRV_eq_coneSup_sq {d : ℕ} (z : RowNoise d) :
    energyRV d 0 z = coneSup (initialProbe z) ^ 2 := by
  rw [energyRV, zero_div, ← projectionEnergy_eq_coneSup_sq]
  simp only [haarMatrix, canonicalGaussian, symPart, one_div]
  rfl

private theorem measurable_projection_fluct (d : ℕ) :
    Measurable (goeProjectionFluctuation d) :=
  ((continuous_coneSup.pow 2).sub continuous_const).measurable.div_const _

private theorem standardized_goe_sq (d : ℕ) :
    (fun z => (goeProjectionFluctuation d (initialProbe z)) ^ 2) =
      fun z => (energyRV d 0 z - statDimension d 0) ^ 2 / (d:ℝ) ^ 2 := by
  funext z
  rw [goeProjectionFluctuation, div_pow, energyRV_eq_coneSup_sq, statDimension_zero]

/-- Square integrability of the centered and rescaled GOE energy. -/
theorem goeProjectionFluctuation_sq_integrable (d : ℕ) :
    Integrable (fun g => (goeProjectionFluctuation d g)^2) (stdGaussian (MatE d)) := by
  apply ((initialProbe_preserving d).integrable_comp
    ((measurable_projection_fluct d).pow_const 2).aestronglyMeasurable).mp
  rw [Function.comp_def, standardized_goe_sq]
  exact ((energyRV_memLp d 0).sub (memLp_const (statDimension d 0))).integrable_sq.div_const _

/-- The normalization here uses d², including at dimension zero by totalized division. -/
theorem goeProjectionFluctuation_second (d : ℕ) :
    (∫ g, (goeProjectionFluctuation d g)^2 ∂stdGaussian (MatE d)) =
      projEnergyVar d 0 / (d:ℝ)^2 := by
  rw [← (initialProbe_preserving d).map_eq,
    integral_map (initialProbe_preserving d).measurable.aemeasurable
      ((measurable_projection_fluct d).pow_const 2).aestronglyMeasurable,
    standardized_goe_sq, integral_div, projEnergyVar]

/-! ## Passing the square through the limiting law -/

private theorem sq_tail_envelope_integrable :
    IntegrableOn (fun t => 2 * Real.exp (-(Real.sqrt t / 320))) (Ioi 0) := by
  have hh := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 0)
    (by norm_num : (0:ℝ) < 1 / 2) (by norm_num : (0:ℝ) < 1 / 320)
  refine (hh.const_mul 2).congr (.of_forall fun t => ?_)
  simp only [Real.sqrt_eq_rpow, Real.rpow_zero, one_mul]
  ring_nf

private theorem sq_tail_dominated {d : ℕ} (hd : 10 ≤ d) (t : ℝ) :
    (stdGaussian (MatE d)).real {g | t ≤ (goeProjectionFluctuation d g)^2} ≤
      2 * Real.exp (-(Real.sqrt t / 320)) := by
  rcases le_total 1 (Real.sqrt t) with ht | ht
  · refine le_trans (measureReal_mono (s₂ := {g | Real.sqrt t ≤ |goeProjectionFluctuation d g|}) ?_ (measure_ne_top _ _)) ?_
    · exact fun g (hg : t ≤ (goeProjectionFluctuation d g)^2) =>
        show Real.sqrt t ≤ |goeProjectionFluctuation d g| from
          (Real.sqrt_le_sqrt hg).trans_eq (Real.sqrt_sq_eq_abs _)
    · simpa only [Measure.real,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.exp (-(Real.sqrt t / 320)))]
        using ENNReal.toReal_mono ENNReal.ofReal_ne_top (goeProjectionFluctuation_tail hd ht)
  · exact measureReal_le_one.trans (by linarith [Real.add_one_le_exp (-(Real.sqrt t / 320))])

private theorem sq_tail_limit {v : NNReal} (hv : v ≠ 0)
    (h : TendstoInDistribution goeProjectionFluctuation atTop id
      (fun d => stdGaussian (MatE d)) (gaussianReal 0 v)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun d => (stdGaussian (MatE d)).real {g | t ≤ (goeProjectionFluctuation d g)^2})
      atTop (𝓝 ((gaussianReal 0 v).real {x | t ≤ x^2})) := by
  let f := fun x : ℝ => x^2
  have hf : Continuous f := by unfold f; fun_prop
  have hs := h.continuous_comp hf
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hb : ((gaussianReal 0 v).map f) (frontier (Ici t)) = 0 := by
    apply measure_mono_null (frontier_Ici_subset t)
    rw [Measure.map_apply hf.measurable (measurableSet_singleton t)]
    refine measure_mono_null ?_
      (measure_union_null (measure_singleton (Real.sqrt t)) (measure_singleton (-Real.sqrt t)))
    intro x hx
    change x^2 = t at hx
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans (Real.sq_sqrt ht.le).symm)
  have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hs.tendsto hb
  have hc := (ENNReal.tendsto_toReal (measure_ne_top ((gaussianReal 0 v).map f) (Ici t))).comp hm
  change Tendsto (fun d => ((stdGaussian (MatE d)).map (f ∘ goeProjectionFluctuation d)).real (Ici t))
    atTop (𝓝 (((gaussianReal 0 v).map f).real (Ici t))) at hc
  rw [map_measureReal_apply hf.measurable measurableSet_Ici] at hc
  exact hc.congr fun d =>
    map_measureReal_apply (hf.measurable.comp (measurable_projection_fluct d)) measurableSet_Ici

private theorem goe_second_limit {v : NNReal} (hv : v ≠ 0)
    (h : TendstoInDistribution goeProjectionFluctuation atTop id
      (fun d => stdGaussian (MatE d)) (gaussianReal 0 v)) :
    Tendsto (fun d => projEnergyVar d 0 / (d:ℝ)^2) atTop (𝓝 (v:ℝ)) := by
  let F (d : ℕ) (t : ℝ) :=
    (stdGaussian (MatE d)).real {g | t ≤ (goeProjectionFluctuation d g)^2}
  let G (t : ℝ) := (gaussianReal 0 v).real {x | t ≤ x^2}
  have hm (d : ℕ) : Measurable (F d) := by
    apply Antitone.measurable
    intro a b hab
    exact measureReal_mono (fun _ hx => hab.trans hx) (measure_ne_top _ _)
  have hl : Tendsto (fun d => ∫ t in Ioi 0, F d t) atTop (𝓝 (∫ t in Ioi 0, G t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => 2 * Real.exp (-(Real.sqrt t / 320)))
      (.of_forall fun d => (hm d).aestronglyMeasurable) ?_ sq_tail_envelope_integrable ?_
    · filter_upwards [eventually_ge_atTop 10] with d hd
      refine .of_forall fun t => ?_
      rw [Real.norm_of_nonneg (show 0 ≤ F d t from measureReal_nonneg)]
      exact sq_tail_dominated hd t
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact sq_tail_limit hv h ht
  have hg : (∫ t in Ioi 0, G t) = (v:ℝ) :=
    ((Graph.gaussian_pow_integrable v 2).integral_eq_integral_meas_le
      (.of_forall fun x => sq_nonneg x)).symm.trans (Graph.gaussian_moment_two v)
  rw [hg] at hl
  refine hl.congr fun d => ?_
  exact ((goeProjectionFluctuation_sq_integrable d).integral_eq_integral_meas_le
    (.of_forall fun _ => sq_nonneg _)).symm.trans (goeProjectionFluctuation_second d)

/-- Conditional on the initial rank-one input alone, the mean and variance
calibration of the unstretched conic reference follows with no further
probabilistic hypotheses. -/
theorem GOE_energy_moments_of_initial (h : InitialEnergyCLT) :
    (∀ d : ℕ, statDimension d 0 = haarCenter d) ∧
    Tendsto (fun d : ℕ => projEnergyVar d 0 / (d:ℝ)^2) atTop (𝓝 (sigmaSq + 1/2)) := by
  have hp : 0 < sigmaSq + 1 / 2 := by linarith [sigmaSq_pos]
  refine ⟨statDimension_zero, ?_⟩
  simpa only [Real.coe_toNNReal _ hp.le] using
    goe_second_limit (Real.toNNReal_pos.mpr hp).ne' (initialEnergyCLT_iff_goe.mp h)

end EllipsoidFitting.CriticalCLT
