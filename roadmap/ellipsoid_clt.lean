import roadmap.ellipsoid_clt_goe_limit
import roadmap.ellipsoid_clt_scalar_exclusion
import roadmap.ellipsoid_clt_one_leg_capacity_bound
import roadmap.ellipsoid_clt_level_smoothing
import roadmap.ellipsoid_clt_signed_interpolation
import roadmap.ellipsoid_clt_smoothed_transfer
import roadmap.ellipsoid_clt_outer
import roadmap.ellipsoid_clt_pilot_law
import roadmap.ellipsoid_clt_last_block
import roadmap.ellipsoid_clt_sampling
import roadmap.ellipsoid_clt_deficit_test
import roadmap.ellipsoid_clt_support_alignment
import roadmap.ellipsoid_clt_initial_uncap
import roadmap.ellipsoid_clt_fourier_correction
import roadmap.ellipsoid_clt_row_frequency
import roadmap.ellipsoid_clt_summation
import roadmap.ellipsoid_clt_separator_primal_width
import roadmap.ellipsoid_clt_separator_soft
import roadmap.ellipsoid_clt_offset_rank_one
import roadmap.ellipsoid_clt_support_gain
import roadmap.ellipsoid_clt_row_truncated
import roadmap.ellipsoid_clt_goe_rate
import roadmap.ellipsoid_clt_goe_positive_rate
import roadmap.ellipsoid_clt_offset_diameter
import roadmap.ellipsoid_clt_separator_complete
import roadmap.ellipsoid_clt_support_bridge
import roadmap.ellipsoid_clt_outward
import roadmap.ellipsoid_clt_late_estimate
import roadmap.ellipsoid_clt_inward
import roadmap.ellipsoid_clt_empirical_goe_moments
import roadmap.ellipsoid_clt_empirical_sample
import roadmap.ellipsoid_clt_offset_forced
import roadmap.ellipsoid_clt_offset_directional
import roadmap.ellipsoid_clt_rank_one_upper

/-!
# Critical window for actual ellipsoid fitting

The fitting threshold is centered at d(d+1)/4 − 352d/(225π²).
After division by d its fluctuations converge to a Gaussian with
variance 4/π² − 1/4. See `ellipsoid_threshold_CLT` and
`rankOne_fit_probability` below for the unconditional statements.
The historical comparison with the one-leg model is retained as a diagnostic.
Build `roadmap.ellipsoid_clt_signed_gap` for the exact difference of the profiles.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace EllipsoidFitting.CriticalCLT

/-- At each critical offset the signed lemma is equivalent to agreement of the
two probabilities that the common radial distance falls below the respective
whole-sample angular capacity. -/
theorem signed_balance_iff_global_capacity_comparison {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) :
    Tendsto (fun d => ∑ k ∈ Finset.range (m d),
      (angularFlux d (m d) k - ghostFlux d (m d) k)) atTop (𝓝 0) ↔
    Tendsto (fun d => rankOneAngularRayProb d (m d) - oneLegAngularRayProb d (m d))
      atTop (𝓝 0) := by
  rw [signed_balance_iff_endpoint_comparison hm]
  have he : ∀ᶠ d in atTop, actualProb d (m d) = rankOneAngularRayProb d (m d) := by
    filter_upwards [hm.eventually_admissible] with d hd
    exact actualProb_eq_angularRayCapacity hd.1 hd.2
  have hrem := oneLegProb_sub_angularRayProb_tendsto_zero hm
  constructor
  · intro h
    have ht := h.add hrem
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [he] with d hd
    rw [hd]
    ring
  · intro h
    have ht := h.sub hrem
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [he] with d hd
    rw [hd]
    ring

/-- Any successful comparison with the proxy transfers its critical profile. -/
theorem fit_profile_of_comparison {m : ℕ → ℕ} {α : ℝ}
    (hproxy : Tendsto (fun d => oneLegProb d (m d)) atTop (𝓝 (profile α)))
    (hgap : Tendsto (fun d => actualProb d (m d) - oneLegProb d (m d)) atTop (𝓝 0)) :
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 (profile α)) := by
  simpa using hgap.add hproxy

/-! ## Bounds and sharpness for the actual sample -/

/-- Matching bounds on the unrestricted probability give the proposed exact profile. -/
theorem rankOne_fit_profile
    (hl : ∀ m α, CriticalScale m α → SectionLowerBound m α)
    (hu : ∀ m α, CriticalScale m α → SectionUpperBound m α) : ShiftedFitProfile :=
  fun m α hm => tendsto_order.2 ⟨hl m α hm, hu m α hm⟩

/-- Once the two estimates from the manuscript have been verified, exactly one
additional exclusion property is needed for this candidate profile. -/
theorem rankOne_fit_profile_iff_pilotExclusion
    (hLaw : ∀ m α, CriticalScale m α → PilotLaw m α)
    (hC : ∀ m α, CriticalScale m α → PilotCompletion m) :
    ShiftedFitProfile ↔ ∀ m α, CriticalScale m α → PilotExclusion m := by
  constructor
  · exact fun ht m α hm =>
      (section_limit_iff_pilotExclusion (hLaw m α hm) (hC m α hm)).mp (ht m α hm)
  · exact fun hE m α hm =>
      (section_limit_iff_pilotExclusion (hLaw m α hm) (hC m α hm)).mpr (hE m α hm)

/-- A statement about sample counts with finite normalized slack relative to
the Haar center. This condition does not specify either displacement. -/
def ThroughoutWindow (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ (m : ℕ → ℕ) (b : ℝ), Tendsto (fun d : ℕ => (haarCenter d - (m d : ℝ)) / d)
    atTop (𝓝 b) → P m

/-- The pilot law supplies the location and width. Regular separators and the
support estimate give completion. A single test at three fixed levels controls
unrestricted fits, including those at a sample-dependent level.
Paper: From three fixed levels to an unrestricted upper bound, Section 4. -/
theorem shiftedFitProfile_of_estimates (h₀ : InitialEnergyCLT)
    (hstep : ThroughoutWindow PilotStepEstimate) (hspread : ThroughoutWindow SeparatorSpread)
    (hsupport : ThroughoutWindow PilotSupport) (htest : ThroughoutWindow ThreeSliceEstimate) :
    ShiftedFitProfile := by
  intro m α hm
  have hLaw := pilotLaw_of_energy hm h₀ (hstep m _ hm.haar_slack)
  have hC := pilotCompletion_of_support (hspread m _ hm.haar_slack) (hsupport m _ hm.haar_slack)
  have hE := pilotExclusion_of_three_slices hm (htest m _ hm.haar_slack)
  exact (section_limit_iff_pilotExclusion hLaw hC).mpr hE

/-- The center is identifiable from the fitting probabilities alone.
No bound on the sample schedule is needed in the reverse direction.
Paper: From three fixed levels to an unrestricted upper bound, Section 4. -/
theorem ShiftedFitProfile.center_iff (h : ShiftedFitProfile) (m : ℕ → ℕ) :
    Tendsto (fun d : ℕ => (haarCenter d - (m d : ℝ)) / d) atTop (𝓝 kappaT) ↔
      Tendsto (fun d => actualProb d (m d)) atTop (𝓝 (1/2)) := by
  have hz : profile 0 = 1/2 := by
    have hp := Phi_reflected 0
    rw [neg_zero] at hp
    simp only [profile, zero_div]
    linarith
  constructor
  · intro ht
    have hm : CriticalScale m (kappaT - kappa) := by
      apply (ht.sub_const kappa).congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
      have hp : (0 : ℝ) < d := by exact_mod_cast hd
      unfold center
      field_simp
      ring
    simpa only [sectionProfile, sectionShift_eq, sub_add_sub_cancel, sub_self, hz] using h m _ hm
  intro ht
  let cut (b : ℝ) := crossingIndex (-((b - kappa) / sigma))
  have hc (b : ℝ) : CriticalScale (cut b) (b - kappa) := by
    have he : -(sigma * (-((b - kappa) / sigma))) = b - kappa := by
      field_simp [sigma_pos.ne']
    simpa only [cut, he] using crossingIndex_criticalScale (-((b - kappa) / sigma))
  have hs (b : ℝ) : Tendsto (fun d : ℕ => (haarCenter d - (cut b d : ℝ)) / d) atTop (𝓝 b) := by
    simpa only [sub_add_cancel] using (hc b).haar_slack
  have hp (b : ℝ) : Tendsto (fun d => actualProb d (cut b d)) atTop (𝓝 (profile (b - kappaT))) := by
    simpa only [sectionProfile, sectionShift_eq, sub_add_sub_cancel] using h _ _ (hc b)
  rw [← hz] at ht
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨b, hab, hb⟩ := exists_between ha
    filter_upwards [(hs b).eventually_const_lt hab,
      (hp b).eventually_lt ht (strictMono_profile (sub_neg.mpr hb))] with d hs' hp'
    have hm := lt_of_not_ge fun he => hp'.not_ge (actualProb_antitone d he)
    exact hs'.trans_le (div_le_div_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hm.le) _)
      (Nat.cast_nonneg _))
  · intro a ha
    obtain ⟨b, hb, hab⟩ := exists_between ha
    filter_upwards [(hs b).eventually_lt_const hab,
      ht.eventually_lt (hp b) (strictMono_profile (sub_pos.mpr hb))] with d hs' hp'
    have hm := lt_of_not_ge fun he => hp'.not_ge (actualProb_antitone d he)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hm.le) _)
      (Nat.cast_nonneg _)) hs'

/-- The production probability in coordinates relative to the rank-one center. -/
theorem ellipsoid_fit_probability_CLT (h : ShiftedFitProfile) {m : ℕ → ℕ} {β : ℝ}
    (hm : Tendsto (fun d : ℕ => (sectionCenter d - (m d : ℝ)) / d) atTop (𝓝 β)) :
    Tendsto (fun d => EllipsoidFitting.fitProb d (m d)) atTop (𝓝 (ENNReal.ofReal (profile β))) := by
  have ht := h _ _ (sectionScale_iff.mp hm)
  rw [sectionProfile, sub_add_cancel] at ht
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).congr'
  exact Eventually.of_forall fun d =>
    ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt (fitProb_le_one _ _) ENNReal.one_lt_top))

/-! ## Threshold law conditional on sharpness -/

/-- The threshold measured from the center of the lower profile. -/
noncomputable def sectionStandardizedThreshold (d : ℕ) (v : Cloud d) : ℝ :=
  ((lastFit v : ℝ) - sectionCenter d) / (sigma * d)

theorem measurable_sectionStandardizedThreshold (d : ℕ) :
    Measurable (sectionStandardizedThreshold d) := by
  have hlast := measurable_lastFit d
  unfold sectionStandardizedThreshold
  fun_prop

/-- The reference cutoff already implements the correct integer rounding. -/
theorem section_threshold_cdf_eq (x : ℝ) : ∀ᶠ d : ℕ in atTop,
    (gaussianSample d (symDim d)).real {v | sectionStandardizedThreshold d v ≤ x} =
      1 - actualProb d (crossingIndex (x + sectionShift / sigma) d) := by
  filter_upwards [threshold_cdf_eq (x + sectionShift / sigma), eventually_gt_atTop (0 : ℕ)]
    with d hc hd
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have he : {v : Cloud d | sectionStandardizedThreshold d v ≤ x} =
      {v | standardizedThreshold d v ≤ x + sectionShift / sigma} := by
    ext v
    change sectionStandardizedThreshold d v ≤ x ↔ standardizedThreshold d v ≤ x + sectionShift / sigma
    have hs : sectionStandardizedThreshold d v =
        standardizedThreshold d v - sectionShift / sigma := by
      unfold standardizedThreshold sectionStandardizedThreshold
      rw [sectionCenter_eq]
      field_simp [sigma_pos.ne']
      ring
    rw [hs, sub_le_iff_le_add]
  rw [he, hc]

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

/-- The actual Gaussian threshold limit from analytic estimates alone.
No hypothesis here uses the proposed center or the fitting profile.
Paper: From three fixed levels to an unrestricted upper bound, Section 4. -/
theorem rankOne_fluctuation_CLT_of_estimates (h₀ : InitialEnergyCLT)
    (hstep : ThroughoutWindow PilotStepEstimate) (hspread : ThroughoutWindow SeparatorSpread)
    (hsupport : ThroughoutWindow PilotSupport) (htest : ThroughoutWindow ThreeSliceEstimate) :
    TendstoInDistribution thresholdFluctuation atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 sigmaSq.toNNReal) :=
  rankOne_fluctuation_CLT (shiftedFitProfile_of_estimates h₀ hstep hspread hsupport htest)

/-- The threshold law from the uncapped Gaussian support law, a one-row estimate,
full-sample certificates, flat support bounds and separate one-sided tests.
All four inputs are independent of the proposed threshold displacement. -/
theorem rankOne_fluctuation_CLT_of_full_estimates
    (hstep : ThroughoutWindow PilotStepEstimate)
    (hspread : ThroughoutWindow FullSeparatorEstimate)
    (hsupport : ThroughoutWindow FlatSupportEstimate)
    (htest : ThroughoutWindow DirectionalEstimate) :
    TendstoInDistribution thresholdFluctuation atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 sigmaSq.toNNReal) := by
  apply rankOne_fluctuation_CLT
  intro m α hm
  have hLaw := pilotLaw_of_energy hm initialEnergyCLT
    (hstep m _ hm.haar_slack)
  have hC := pilotCompletion_of_support (separatorSpread_of_full hm (hspread m _ hm.haar_slack))
    (pilotSupport_of_flat (hsupport m _ hm.haar_slack))
  exact (section_limit_iff_pilotExclusion hLaw hC).mpr
    (pilotExclusion_of_directional hm (htest m _ hm.haar_slack))

/-- Local sufficient conditions for the actual threshold law. The pilot
conditions concern a truncated fresh row and one-step Fourier errors. The
separator condition tests only exceptional directions after the head is removed.
Paper: Successive sections, Sections 4–7 and Spread of the dual certificate. -/
theorem rankOne_fluctuation_CLT_of_local
    (hw : ThroughoutWindow PilotWidth.TruncatedEstimate)
    (hc : ThroughoutWindow PilotWidth.LocalComparison)
    (ht : ThroughoutWindow Separator.MarginEstimate)
    (hs : ThroughoutWindow SupportGainEstimate)
    (he : ThroughoutWindow DirectionalEstimate) :
    TendstoInDistribution thresholdFluctuation atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 sigmaSq.toNNReal) := by
  apply rankOne_fluctuation_CLT
  intro m α hm
  have hLaw := pilotLaw_of_energy hm initialEnergyCLT
    (PilotWidth.pilotStep_of_truncation hm (hw m _ hm.haar_slack) (hc m _ hm.haar_slack))
  have hC := pilotCompletion_of_support
    (separatorSpread_of_full hm (Separator.fullSeparatorEstimate_of_margin hm (ht m _ hm.haar_slack)))
    (pilotSupport_of_gain hm (hs m _ hm.haar_slack))
  exact (section_limit_iff_pilotExclusion hLaw hC).mpr
    (pilotExclusion_of_directional hm (he m _ hm.haar_slack))

/-- The rank-one threshold law from the three remaining analytic estimates.
The separator margin and the sampling bound are unconditional. The support
input concerns only the gain over the reference, and the deficit input only
the two directional scores, without any size factor. -/
theorem rankOne_fluctuation_CLT_of_three
    (hstep : ThroughoutWindow PilotStepEstimate)
    (hs : ThroughoutWindow SupportGainEstimate)
    (he : ThroughoutWindow Offset.ScoreEstimate) :
    TendstoInDistribution thresholdFluctuation atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 sigmaSq.toNNReal) := by
  apply rankOne_fluctuation_CLT
  intro m α hm
  have hLaw := pilotLaw_of_energy hm initialEnergyCLT (hstep m _ hm.haar_slack)
  have hC := pilotCompletion_of_support (Separator.separatorSpread hm)
    (pilotSupport_of_gain hm (hs m _ hm.haar_slack))
  exact (section_limit_iff_pilotExclusion hLaw hC).mpr
    (Offset.exclusion_of_scores hm (he m _ hm.haar_slack))

/-- Pointwise probe conditions and a fixed-direction mean bound suffice.
There is no uniform final-block comparison or separator assumption here. -/
theorem rankOne_fluctuation_CLT_of_fixed
    (hw : ∀ (m : ℕ → ℕ) (α : ℝ), CriticalScale m α →
      ∀ᶠ d in atTop, ∀ l < pilotCount d (m d), ∀ v : Fin (m d) → Fin d → ℝ,
        |PilotWidth.offset l v| ≤ PilotWidth.band d → PilotWidth.GaussianTraces (prefixCone v l))
    (hc : ThroughoutWindow PilotWidth.LocalComparison)
    (hs : ThroughoutWindow Spectral.MeanEstimate)
    (he : ThroughoutWindow Offset.ScoreEstimate) :
    TendstoInDistribution thresholdFluctuation atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 sigmaSq.toNNReal) := by
  apply rankOne_fluctuation_CLT
  intro m α hm
  have hstep := PilotWidth.pilotStep_of_truncation hm
    (PilotWidth.truncatedEstimate_of_gaussian hm (hw m α hm)) (hc m _ hm.haar_slack)
  have hLaw := pilotLaw_of_energy hm initialEnergyCLT hstep
  have hg := Spectral.gain_of_fixed_weights hm (hs m _ hm.haar_slack)
  have hC := pilotCompletion_of_support (Separator.separatorSpread hm) (pilotSupport_of_gain hm hg)
  exact (section_limit_iff_pilotExclusion hLaw hC).mpr
    (Offset.exclusion_of_scores hm (he m _ hm.haar_slack))

/-- The local row comparison and the last pilot mixed moments suffice for
the lower bound. The threshold law also needs exclusion on a deficit. -/
theorem rankOne_fluctuation_CLT_of_comparison
    (hc : ThroughoutWindow PilotWidth.LocalComparison)
    (hmix : ThroughoutWindow Spectral.PilotMixedEstimate)
    (he : ThroughoutWindow Offset.ScoreEstimate) :
    TendstoInDistribution thresholdFluctuation atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 sigmaSq.toNNReal) := by
  apply rankOne_fluctuation_CLT
  intro m α hm
  have hstep := PilotWidth.pilotStep_of_truncation hm
    (PilotWidth.truncatedEstimate hm) (hc m _ hm.haar_slack)
  have hLaw := pilotLaw_of_energy hm initialEnergyCLT hstep
  have hC := pilotCompletion_of_support (Separator.separatorSpread hm)
    (Spectral.pilotSupport hm Spectral.inwardEstimate (hmix m _ hm.haar_slack))
  exact (section_limit_iff_pilotExclusion hLaw hC).mpr
    (Offset.exclusion_of_scores hm (he m _ hm.haar_slack))

/-- The pilot law and completion leave a single exclusion event. -/
theorem rankOne_profile_iff_exclusion :
    ShiftedFitProfile ↔ ∀ m α, CriticalScale m α → PilotExclusion m :=
  rankOne_fit_profile_iff_pilotExclusion (fun _ _ => pilotLaw) (fun _ _ => pilotCompletion)

/-- Only the deficit scores are required for this threshold CLT. -/
theorem rankOne_fluctuation_CLT_of_scores (he : ThroughoutWindow Offset.ScoreEstimate) :
    TendstoInDistribution thresholdFluctuation atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 sigmaSq.toNNReal) := by
  apply rankOne_fluctuation_CLT
  exact rankOne_profile_iff_exclusion.mpr fun m _ hm =>
    Offset.exclusion_of_scores hm (he m _ hm.haar_slack)

/-- The lower tail of the fitting threshold at diverging positive slack. -/
theorem rankOne_fit_below_window {m : ℕ → ℕ}
    (hm : Tendsto (fun d : ℕ => (center d - (m d : ℝ)) / d) atTop atTop) :
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 1) :=
  fitProb_tendsto_one_of_lower sectionShift (fun _ _ => rankOne_section_lower) hm

/-- Diverging positive slack in units of d gives the outer fitting statement. -/
theorem rankOne_fit_below
    (hl : ∀ m α, CriticalScale m α → SectionLowerBound m α) {m : ℕ → ℕ}
    (hm : Tendsto (fun d : ℕ => (center d - (m d : ℝ)) / d) atTop atTop) :
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 1) :=
  fitProb_tendsto_one_of_lower sectionShift hl hm

/-- Diverging negative slack in units of d gives the outer nonfitting statement. -/
theorem rankOne_fit_above
    (hu : ∀ m α, CriticalScale m α → SectionUpperBound m α) {m : ℕ → ℕ}
    (hm : Tendsto (fun d : ℕ => (center d - (m d : ℝ)) / d) atTop atBot) :
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 0) :=
  fitProb_tendsto_zero_of_upper sectionShift hu hm

/-! ## Unconditional critical-window laws for rank-one samples -/

/-- Probability of a fit on a strictly negative pilot surplus, with zero margin. -/
theorem deficitFitProb_zero {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    Tendsto (fun d => deficitFitProb d (m d) 0) atTop (𝓝 0) := by
  simpa only [sub_self] using (actualProb_limit_iff_deficit_limit (pilotLaw hm)
    (pilotCompletion hm) (sectionProfile α)).mp (shiftedFitProfile m α hm)

/-- The production fitting probability at any fixed offset from the rank-one center. -/
theorem rankOne_fit_probability {m : ℕ → ℕ} {β : ℝ}
    (hm : Tendsto (fun d : ℕ => (sectionCenter d - (m d : ℝ)) / d) atTop (𝓝 β)) :
    Tendsto (fun d => EllipsoidFitting.fitProb d (m d)) atTop (𝓝 (ENNReal.ofReal (profile β))) :=
  ellipsoid_fit_probability_CLT shiftedFitProfile hm

theorem rankOne_center_iff (m : ℕ → ℕ) :
    Tendsto (fun d : ℕ => (haarCenter d - (m d : ℝ)) / d) atTop (𝓝 kappaT) ↔
      Tendsto (fun d => actualProb d (m d)) atTop (𝓝 (1/2)) :=
  shiftedFitProfile.center_iff m

theorem rankOne_fit_above_window {m : ℕ → ℕ}
    (hm : Tendsto (fun d : ℕ => (center d - (m d : ℝ)) / d) atTop atBot) :
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 0) :=
  rankOne_fit_above (fun _ _ => rankOne_section_upper) hm

theorem ellipsoid_standardized_CLT :
    TendstoInDistribution sectionStandardizedThreshold atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 1) :=
  rankOne_threshold_CLT shiftedFitProfile

/-- Central limit theorem for the largest fitting prefix of an ordered Gaussian cloud. -/
theorem ellipsoid_threshold_CLT :
    TendstoInDistribution thresholdFluctuation atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 sigmaSq.toNNReal) :=
  rankOne_fluctuation_CLT shiftedFitProfile

end EllipsoidFitting.CriticalCLT
