import Ellipsoid.CLT.rank_one_upper
import Ellipsoid.CLT.threshold

/-! # Critical window for actual ellipsoid fitting -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace EllipsoidFitting.CriticalCLT

theorem measurable_sectionStandardizedThreshold (d : ℕ) :
    Measurable (sectionStandardizedThreshold d) := by
  have hlast := measurable_lastFit d
  unfold sectionStandardizedThreshold
  fun_prop

/-- Pointwise CDF of the recentered threshold. -/
theorem rankOne_threshold_cdf (h : ShiftedFitProfile) (x : ℝ) :
    Tendsto (fun d => (gaussianSample d (symDim d)).real {v | sectionStandardizedThreshold d v ≤ x})
      atTop (𝓝 (Phi x)) := by
  have ht := h _ _ (crossingIndex_criticalScale (x + sectionShift / sigma))
  have he : sectionProfile (-(sigma * (x + sectionShift / sigma))) = Phi (-x) := by
    unfold sectionProfile profile
    congr 1
    field_simp [sigma_pos.ne']
    ring
  rw [he] at ht
  have hc := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [Phi_reflected] at hc
  exact hc.congr' ((section_threshold_cdf_eq x).mono fun _ e => e.symm)

/-- Weak convergence at the rank-one center follows from the exact profile. -/
theorem rankOne_threshold_CLT (h : ShiftedFitProfile) :
    TendstoInDistribution sectionStandardizedThreshold atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 1) :=
  gaussian_weak_of_cdf _ _ measurable_sectionStandardizedThreshold (rankOne_threshold_cdf h)

/-- Divide the recentered last fitting prefix by d. -/
noncomputable def thresholdFluctuation (d : ℕ) (v : Cloud d) : ℝ :=
  ((lastFit v : ℝ) - sectionCenter d) / d

/-- Weak convergence with the limiting variance as the parameter of the Gaussian law. -/
theorem rankOne_fluctuation_CLT (hp : ShiftedFitProfile) :
    TendstoInDistribution thresholdFluctuation atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 sigmaSq.toNNReal) := by
  have h := (rankOne_threshold_CLT hp).continuous_comp (g := fun x : ℝ => sigma*x) (by fun_prop)
  have heq (d : ℕ) :
      (fun x : ℝ => sigma*x) ∘ sectionStandardizedThreshold d = thresholdFluctuation d := by
    funext v
    simp only [Function.comp_apply, sectionStandardizedThreshold, thresholdFluctuation, div_eq_mul_inv,
      mul_inv_rev]
    field_simp [sigma_pos.ne']
  have hmap : (gaussianReal 0 1).map ((fun x : ℝ => sigma*x) ∘ id) =
      (gaussianReal 0 sigmaSq.toNNReal).map id := by
    rw [Function.comp_id, gaussianReal_map_const_mul, Measure.map_id]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    simp [sigma_sq, Real.toNNReal_of_nonneg sigmaSq_pos.le]
  refine ⟨fun d => heq d ▸ h.forall_aemeasurable d, measurable_id.aemeasurable, ?_⟩
  have ht := h.tendsto
  simpa only [heq, hmap] using ht

/-- Central limit theorem for the largest fitting prefix of an ordered Gaussian cloud. -/
theorem ellipsoid_threshold_CLT :
    TendstoInDistribution thresholdFluctuation atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 sigmaSq.toNNReal) :=
  rankOne_fluctuation_CLT shiftedFitProfile

end EllipsoidFitting.CriticalCLT
