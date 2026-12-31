import Ellipsoid.CLT.covariance_levels
import Ellipsoid.CLT.covariance_pair
import Ellipsoid.CLT.loss_common
import Ellipsoid.CLT.loss_limit
import Ellipsoid.CLT.level_coupling
import Ellipsoid.CLT.level_shift_transport
import Ellipsoid.CLT.infinite_sample
import Ellipsoid.CLT.gaussian_section

/-! # The fitting threshold on an infinite Gaussian sample

At a fixed displacement x, the two sign tests and the dimension surplus law
give the fitting probability. Complement the integer upper tail to obtain
the distribution of the stopping index. Finally transfer the law to the
finite, rescaled sample of the comparator.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

/-- In the window m = δ_d − κd − xd + o(d), the probability of fitting the
first m rows of the infinite sample converges to Φ(x / σ).
Paper: Theorem 1.1. -/
theorem fitting_window {m : ℕ → ℕ} {x : ℝ} (hm : CriticalScale m x) :
    Tendsto (fun d => (infiniteGaussianSample d).real {v | m d ≤ infiniteLastFit v})
      atTop (𝓝 (Phi (x / sigma))) := by
  simp_rw [tail_infiniteLastFit]
  exact fitProfile m x hm

/-- Fixing level four and imposing the spectral cap change the fitting event
by a set of vanishing probability throughout the critical window.
Paper: Section 7, The cost of fixing the trace. -/
theorem cost_of_fixing_trace {m : ℕ → ℕ} {x : ℝ} (hm : CriticalScale m x) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | HasEllipsoidFit v ∧ ¬ CappedFit v}) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ hb => .of_forall fun _ => hb.trans_le measureReal_nonneg, ?_⟩
  intro b hb
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), profile x - profile (x - ε) < b := by
    have hc : Continuous (fun ε : ℝ => profile x - profile (x - ε)) :=
      continuous_const.sub (continuous_profile.comp (continuous_const.sub continuous_id))
    exact hc.continuousAt.continuousWithinAt.tendsto.eventually_lt_const (by simpa using hb)
  obtain ⟨ε, hε, he⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have ht := ((fitProfile m x hm).sub (pilotLaw hm ε)).add (pilotCompletion hm ε he)
  rw [add_zero] at ht
  filter_upwards [ht.eventually_lt_const hε, eventually_gt_atTop (4:ℕ)] with d h hd
  let μ := pilotLawMeasure d (m d)
  let A := {v : Fin (m d) → Fin d → ℝ | HasEllipsoidFit v}
  let C := {v : Fin (m d) → Fin d → ℝ | CappedFit v}
  let S := pilotSurplus d (m d) ε
  have ha : μ.real (A ∩ C) + μ.real (A \ C) = μ.real A :=
    measureReal_inter_add_sdiff (measurableSet_cappedFit _ _)
  have hs : μ.real (S ∩ C) + completionError d (m d) ε = surplusProb d (m d) ε :=
    measureReal_inter_add_sdiff (measurableSet_cappedFit _ _)
  have hle : μ.real (S ∩ C) ≤ μ.real (A ∩ C) :=
    measureReal_mono fun _ h => ⟨CappedFit.hasEllipsoidFit h.2 hd, h.2⟩
  have hA : actualProb d (m d) = μ.real A := by
    unfold actualProb
    rw [fitProb_eq_std (by omega : 0 < d)]
    rfl
  change μ.real (A \ C) < b
  linarith only [ha,hs,hle,hA,h]

/-- The stopping index in standard deviation units. -/
noncomputable def standardizedThreshold (d : ℕ) (v : InfiniteCloud d) : ℝ :=
  ((infiniteLastFit v : ℝ) - center d) / (sigma * d)

theorem measurable_standardizedThreshold (d : ℕ) : Measurable (standardizedThreshold d) := by
  have h := measurable_infiniteLastFit d
  unfold standardizedThreshold
  fun_prop

/-- The floor plus one is essential at an integer cutoff.
Paper: Theorem 1.1. -/
theorem threshold_cdf (z : ℝ) :
    Tendsto (fun d => (infiniteGaussianSample d).real {v | standardizedThreshold d v ≤ z})
      atTop (𝓝 (Phi z)) := by
  have ht := (fitting_window (crossingIndex_criticalScale z)).const_sub 1
  rw [neg_div, mul_div_cancel_left₀ _ sigma_pos.ne', Phi_reflected] at ht
  apply ht.congr'
  filter_upwards [threshold_le_iff z] with d hd
  have he : {v : InfiniteCloud d | standardizedThreshold d v ≤ z} =
      {v : InfiniteCloud d | crossingIndex z d ≤ infiniteLastFit v}ᶜ := by
    ext v
    exact hd _
  rw [he]
  exact (probReal_compl_eq_one_sub (s := {v : InfiniteCloud d | crossingIndex z d ≤ infiniteLastFit v})
    ((measurable_infiniteLastFit d) measurableSet_Ici)).symm

/-- The machinascript's stopping index N_d on an infinite standard Gaussian
sample, centered at d²/4 and divided by d.
Paper: Theorem 1.1. -/
theorem infinite_threshold_CLT :
    TendstoInDistribution
      (fun (d : ℕ) (v : InfiniteCloud d) => ((infiniteLastFit v : ℝ) - (d : ℝ)^2/4) / d)
      atTop id infiniteGaussianSample (gaussianReal (1/4 - kappa) sigmaSq.toNNReal) := by
  have hs := gaussian_weak_of_cdf _ _ measurable_standardizedThreshold threshold_cdf
  have h := hs.continuous_comp (g := fun z : ℝ => 1/4 - kappa + sigma*z) (by fun_prop)
  refine ⟨fun d => ?_, measurable_id.aemeasurable, ?_⟩
  · have hm := measurable_infiniteLastFit d
    fun_prop
  · have hlim := h.tendsto
    simp only [Function.comp_id, gaussian_shift_scale] at hlim
    simp only [Measure.map_id]
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    apply Subtype.ext
    change (infiniteGaussianSample d).map _ = (infiniteGaussianSample d).map _
    congr 1
    funext v
    rw [Function.comp_apply, standardizedThreshold, center_expanded]
    field_simp [sigma_pos.ne']
    ring

/-- Subtract the full center for the comparator. -/
noncomputable def thresholdFluctuation (d : ℕ) (v : Cloud d) : ℝ :=
  ((lastFit v : ℝ) - center d) / d

/-- The finite, rescaled formulation follows from the infinite-sample theorem
by equality of stopping-index laws and subtraction of the limiting mean.
Paper: Theorem 1.1. -/
theorem ellipsoid_threshold_CLT :
    TendstoInDistribution thresholdFluctuation atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 sigmaSq.toNNReal) := by
  have h := infinite_threshold_CLT.continuous_comp
    (g := fun z : ℝ => z - (1/4 - kappa)) (by fun_prop)
  refine ⟨fun d => ?_, measurable_id.aemeasurable, ?_⟩
  · have hm := measurable_lastFit d
    unfold thresholdFluctuation
    fun_prop
  · have hlim := h.tendsto
    simp only [Function.comp_id, gaussianReal_map_sub_const, sub_self] at hlim
    simp only [Measure.map_id]
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    apply Subtype.ext
    change (infiniteGaussianSample d).map _ = (gaussianSample d (symDim d)).map _
    unfold thresholdFluctuation
    rw [← map_infiniteLastFit d (fun n => ((n : ℝ) - center d) / d)]
    congr 1
    funext v
    rw [Function.comp_apply, center_expanded]
    field_simp
    ring

end EllipsoidFitting.CriticalCLT
