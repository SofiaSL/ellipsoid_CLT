import roadmap.ellipsoid_clt
import Lean.Util.CollectAxioms

/-! # Statement and axiom checks for the critical window

Pin the one-leg reference, the exact fitting profile and the unrestricted
deficit event. Check the Gaussian initialization and the unconditional rank-one endpoints
independently of the one-leg proof.
-/

open Filter MeasureTheory ProbabilityTheory EllipsoidFitting EllipsoidFitting.CriticalCLT
open scoped Topology

example (m : ℕ → ℕ) (α : ℝ) : CriticalScale m α ↔
    Tendsto (fun d : ℕ =>
      ((d : ℝ) * ((d : ℝ)+1)/4 - 16/(9*Real.pi^2)*d - (m d : ℝ))/d) atTop (𝓝 α) := Iff.rfl

example (m : ℕ → ℕ) (α : ℝ) : PilotLaw m α ↔
    ∀ t : ℝ, Tendsto (fun d => (Measure.pi fun _ : Fin (m d) => standardPointLaw d).real
      {v | (lastBlockSize d : ℝ) + t * d ≤ pilotDimension v}) atTop
      (𝓝 (Phi ((α - t + 3 * kappa / 25) / sigma))) := Iff.rfl

example (m : ℕ → ℕ) : PilotCompletion m ↔
    ∀ t : ℝ, 0 < t → Tendsto (fun d =>
      (Measure.pi fun _ : Fin (m d) => standardPointLaw d).real
        {v | (lastBlockSize d : ℝ) + t * d ≤ pilotDimension v ∧ ¬ CappedFit v})
        atTop (𝓝 0) := Iff.rfl

example : ShiftedFitProfile ↔ ∀ m α, CriticalScale m α →
    Tendsto (fun d => actualProb d (m d)) atTop
      (𝓝 (Phi ((α + 3 * kappa / 25) / sigma))) := Iff.rfl

example (m : ℕ → ℕ) (α : ℝ) (hLaw : PilotLaw m α) (hc : PilotCompletion m) :
    Tendsto (fun d => actualProb d (m d)) atTop
      (𝓝 (cdf (gaussianReal 0 1)
        ((α + 3 * (16 / (9 * Real.pi^2)) / 25) / Real.sqrt (4/Real.pi^2 - 1/4)))) ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun d =>
      (Measure.pi fun _ : Fin (m d) => standardPointLaw d).real
        {v | HasEllipsoidFit v ∧ ¬ ((lastBlockSize d : ℝ) + -ε * d ≤ pilotDimension v)})
      atTop (𝓝 0) :=
  section_limit_iff_pilotExclusion hLaw hc

example (m : ℕ → ℕ) (α p : ℝ) (hLaw : PilotLaw m α) (hc : PilotCompletion m) :
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 p) ↔
    Tendsto (fun d => (Measure.pi fun _ : Fin (m d) => standardPointLaw d).real
      {v | HasEllipsoidFit v ∧ pilotDimension v < (⌊(d : ℝ) * Real.log (d : ℝ) ^ (1000 : ℕ)⌋₊ : ℝ)})
      atTop (𝓝 (p - sectionProfile α)) := by
  simpa only [deficitFitProb, pilotSurplus, lastBlockSize, Set.sdiff_eq, Set.compl_ofPred,
    Set.ofPred_and, neg_zero, zero_mul, add_zero, not_le]
    using actualProb_limit_iff_deficit_limit hLaw hc p

example (hLaw : PilotLaw (fun d => ⌊center d⌋₊) 0)
    (hc : PilotCompletion (fun d => ⌊center d⌋₊))
    (hp : Tendsto (fun d => oneLegProb d ⌊center d⌋₊) atTop (𝓝 (1/2))) :
    0 < Phi ((3 * kappa / 25) / sigma) - 1/2 ∧
    Phi ((3 * kappa / 25) / sigma) - 1/2 ≤ liminf (fun d =>
      ∑ k ∈ Finset.range ⌊center d⌋₊,
        (angularFlux d ⌊center d⌋₊ k - ghostFlux d ⌊center d⌋₊ k)) atTop :=
  floor_center_signed_gap hLaw hc hp

example {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    Tendsto (fun d => 2 * AngularCoefficient.drift (2 * Real.sqrt 2 / (3 * Real.pi)) 4 *
      (((m d - lastBlockSize d : ℕ) : ℝ) / (d : ℝ)^2)) atTop (𝓝 (352/(225*Real.pi^2))) :=
  hm.pilotDrift_limit

example (h : ShiftedFitProfile) (m : ℕ → ℕ) :
    Tendsto (fun d : ℕ => ((d : ℝ) * ((d : ℝ)+1)/4 - (m d : ℝ)) / d)
      atTop (𝓝 (352/(225*Real.pi^2))) ↔
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 (1/2)) :=
  h.center_iff m

example (h₀ : InitialEnergyCLT) (hstep : ThroughoutWindow PilotStepEstimate)
    (hspread : ThroughoutWindow SeparatorSpread) (hsupport : ThroughoutWindow PilotSupport)
    (htest : ThroughoutWindow ThreeSliceEstimate) :
    TendstoInDistribution
      (fun (d : ℕ) (v : Cloud d) =>
        ((lastFit v : ℝ) - ((d : ℝ) * ((d : ℝ)+1)/4 - 352/(225*Real.pi^2)*d)) / d)
      atTop id (fun d => gaussianSample d (symDim d))
      (gaussianReal 0 (4/Real.pi^2 - 1/4).toNNReal) :=
  rankOne_fluctuation_CLT_of_estimates h₀ hstep hspread hsupport htest

example :
    TendstoInDistribution
      (fun (d : ℕ) (v : Cloud d) =>
        ((lastFit v : ℝ) - ((d : ℝ) * ((d : ℝ)+1)/4 - 352/(225*Real.pi^2)*d)) / d)
      atTop id (fun d => gaussianSample d (symDim d))
      (gaussianReal 0 (4/Real.pi^2 - 1/4).toNNReal) :=
  ellipsoid_threshold_CLT

example {m : ℕ → ℕ} {β : ℝ}
    (hm : Tendsto (fun d : ℕ =>
      ((d : ℝ) * ((d : ℝ)+1)/4 - 352/(225*Real.pi^2)*d - (m d : ℝ))/d) atTop (𝓝 β)) :
    Tendsto (fun d => fitProb d (m d)) atTop
      (𝓝 (ENNReal.ofReal (cdf (gaussianReal 0 1) (β / Real.sqrt (4/Real.pi^2 - 1/4))))) :=
  rankOne_fit_probability hm

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [``center_expanded, ``sigmaSq_pos, ``tail_lastFit, ``threshold_cdf_eq,
    ``gaussian_weak_of_cdf, ``fitProfile_iff_threshold_clt, ``ActualFitProfile.fitProb_tendsto_one,
    ``ActualFitProfile.fitProb_tendsto_zero, ``signed_flux_eq_crossing_difference,
    ``signed_balance_iff_exclusive_crossings, ``radial_minimum_band, ``radial_maximum_band,
    ``conditional_interval_formula, ``bad_cavity_difference_bound, ``comparison_error_le,
    ``badCavityProb_le, ``badCavity_sum_tendsto_zero, ``comparison_remainder_tendsto_zero,
    ``signed_balance_iff_endpoint_comparison, ``isCompact_shapeOutputs, ``angularRayReach_eq_Icc,
    ``shapeMean_pos_of_floor, ``ones_mem_shapeOutputs, ``commonLevel_iff_angularRayCapacity,
    ``angularShape_formulas, ``angularShape_trace, ``rowSample_iff_angularRayCapacity,
    ``rowSample_iff_angularRayCapacity_all_radii, ``actualProb_eq_angularRayCapacity,
    ``oneLegMeanFloor_failure_le, ``oneLegMeanFloor_failure_tendsto_zero,
    ``oneLegProb_angularRay_error_le, ``oneLegProb_sub_angularRayProb_tendsto_zero, ``signed_balance_iff_global_capacity_comparison,
    ``commonLevel_of_spectral_chord,
    ``oneLeg_rejection_of_spectral_floor, ``trueOnlyOnInsertionMargin_sum_tendsto_zero,
    ``signed_balance_iff_remaining_insertions, ``normalizedProjectionEnergy_mean_lower,
    ``normalizedProjectionEnergy_lower_tail, ``trueProjectionEnergy_lower_tail,
    ``eventually_trueProjection_cutoff, ``trueRow_residual_log_tail,
    ``true_commonLevel_of_projection_energy, ``trueRow_rejection_le_of_margin,
    ``HasTrueInsertionMargin.toOneLeg, ``oneLegOnlyOnTrueMargin_le, ``disagreementOnTrueMargin_le,
    ``oneLegOnlyOnTrueMargin_sum_tendsto_zero,
    ``signed_balance_iff_off_both_insertion_margins, ``signed_balance_iff_off_true_insertion_margin,
    ``standardPoint_invRadius_band, ``standardPoint_radiusSq_band, ``measurePreserving_polarJointRow,
    ``affine_row_level_band, ``compact_cavity_endpoint_level_band,
    ``compact_cavity_crossing_perturbation_le, ``CriticalScale.endpoint_band_budget_tendsto_zero,
    ``compact_fit_eq_joint_interval, ``signed_flux_eq_jointIntervalResponse,
    ``cavityFit_exclusive_stability, ``cavityFit_probability_stability,
    ``scalarTrace_exclusive_comparison, ``scalarTrace_signed_comparison,
    ``narrowCavity_frozen_fit_le, ``narrowCavity_disagreement_le,
    ``signed_balance_iff_off_margin_wide_insertions, ``signed_balance_iff_off_margin_inverse_fourth_radius,
    ``uniformLevelInsertionProb_error, ``uniformLevelSignedSum_remainder,
    ``signed_balance_iff_uniform_level_smoothing,
    ``scalarPairCompatibility_probability_le, ``nearScalarWitness_probability_le,
    ``nearScalarWitness_sum_tendsto_zero, ``nearScalarWitness_any_index_tendsto_zero,
    ``signed_balance_iff_off_scalar_insertions,
    ``commonLevel_of_projected_operator_chord,
    ``psd_chord_of_spectral_products, ``commonLevel_of_spectral_product_chord,
    ``exists_psd_floor_iff_dilated_rhs,
    ``ae_cavity_rankOne_difference, ``mean_angularTangentEntry, ``angularTangentEntry_centered,
    ``mean_angularTangent_components, ``integral_signedReplacementRate, ``sum_hybrid_mixture_disagreement_le_one,
    ``poissonized_hybrid_comparison, ``poissonized_actual_comparison_error,
    ``gaussian_smoothing_iff, ``gaussian_integral_abs_response_sub_clip_tendsto,
    ``signed_balance_iff_raw_gaussian_average, ``fit_profile_of_comparison,
    ``strictMono_Phi, ``strictMono_profile, ``measurable_lastFit,
    ``cappedFit_iff_nonzero_section, ``measurableSet_cappedFit, ``CappedFit.hasEllipsoidFit,
    ``cappedProb_le_actualProb, ``pilotEnergy_bounds, ``integrable_pilotEnergy, ``measurableSet_pilotSurplus,
    ``angularDrift_half, ``CriticalScale.pilotDrift_limit, ``CriticalScale.pilotSlack_limit,
    ``CriticalScale.pilotCount_div_sq, ``stopped_multiplier_sub_le, ``rowMultiplier_error,
    ``measurable_prefixIntegrand, ``arrayEnergy_contDiff, ``arrayEnergy_gradient,
    ``probe_variance_bound, ``pilotEnergyConcentration_of_variance, ``subquadraticEnergy_of_step,
    ``pilotEnergyConcentration_of_step, ``PilotEnergyConcentration.phase, ``pilotChar_limit,
    ``section_tails_of_char, ``pilotLaw_of_char, ``pilotLaw_of_energy,
    ``lastSeparator_of_not_cappedFit, ``pilotCompletion_of_support, ``slicePoint_of_fit,
    ``slicePoint_mix, ``three_level_bound, ``ThreeSliceTest.fit_bound, ``pilotExclusion_of_three_slices,
    ``shiftedFitProfile_of_estimates, ``ShiftedFitProfile.center_iff, ``rankOne_fluctuation_CLT_of_estimates,
    ``kappaT_eq, ``sectionShift_eq, ``sectionCenter_expanded, ``sectionCenter_eq,
    ``profile_lt_sectionProfile, ``continuous_sectionProfile, ``sectionScale_iff,
    ``pilot_bounds, ``actualProb_sub_deficit_tendsto, ``actualProb_limit_iff_deficit_limit,
    ``signedResponse_sub_deficit_tendsto, ``sectionLowerBound_of_pilot, ``sectionUpperBound_of_pilot,
    ``section_limit_iff_pilotExclusion, ``SectionLowerBound.le_liminf,
    ``not_actualFitProfile_of_sectionLowerBound, ``not_reference_CLT_of_sectionLowerBound,
    ``signedResponse_liminf_ge, ``not_signed_balance_of_pilot, ``floor_center_criticalScale,
    ``floor_center_signed_gap, ``rankOne_fit_profile, ``rankOne_fit_profile_iff_pilotExclusion,
    ``ellipsoid_fit_probability_CLT, ``measurable_sectionStandardizedThreshold,
    ``section_threshold_cdf_eq, ``rankOne_threshold_cdf, ``rankOne_threshold_CLT,
    ``rankOne_fluctuation_CLT, ``fitProb_tendsto_one_of_lower, ``fitProb_tendsto_zero_of_upper,
    ``rankOne_fit_below, ``rankOne_fit_above, ``goeProjection_CLT, ``initialEnergyCLT,
    ``initialEnergyCLT_iff_goeSupport, ``goeGradient_overlap, ``GaussianPath.Energy.covariance,
    ``energyChar_loss_gaussian, ``RowVariation.freshFourier_drift_cutoff, ``pilotStepEstimate_of_frozen,
    ``separatorSpread_of_full, ``pilotSupport_of_flat, ``pilotExclusion_of_directional,
    ``rankOne_fluctuation_CLT_of_full_estimates, ``rankOne_fluctuation_CLT_of_local,
    ``RowVariation.mode_weight, ``RowVariation.angularDrift_integral, ``RowVariation.quadExp_sq_det,
    ``RowVariation.rowTilt_scalar, ``RowVariation.gaussian_reference, ``PilotWidth.width_control,
    ``PilotWidth.localMoments_of_truncation, ``PilotWidth.width_lower, ``PilotWidth.cumulative,
    ``pilotStep_of_local, ``PilotWidth.pilotStep_of_truncation, ``Separator.fullSeparatorEstimate_of_margin,
    ``Separator.exceptional_gordon, ``Offset.pilot_gaussian, ``Offset.pilot_rankOne_offsets,
    ``SupportAlignment.quadratic_cube, ``SupportAlignment.UnitCap.third, ``SupportAlignment.UnitCap.typical,
    ``SupportAlignment.reference_typical, ``SupportAlignment.pairing_limit, ``pilotSupport_of_gain,
    ``Separator.gaussianGap_high_probability, ``Separator.Soft.minmax_bounds,
    ``RowVariation.rowTilt_expansion, ``RowVariation.rowTilt_frequency,
    ``Offset.pilot_fixed_frame, ``Offset.quadratic_one_row,
    ``Offset.pilot_badTrace_bound, ``Offset.levels_diameter, ``Offset.sections_diameter, ``Offset.slices_diameter,
    ``RowVariation.signed_segment, ``PilotWidth.mean_loss_bound, ``PilotWidth.truncatedEstimate_of_typical,
    ``Spectral.scaled_spectrum, ``Spectral.orbit_comparison, ``Spectral.block_comparison,
    ``Spectral.support_comparison, ``GOE.error_bounds, ``Spectral.cost_poly,
    ``Separator.Soft.transfer, ``Separator.Soft.game_tail, ``Separator.netGame_miss,
    ``Separator.marginEstimate, ``Separator.fullSeparatorEstimate, ``Separator.separatorSpread,
    ``Spectral.radial_moment, ``Spectral.comparison, ``Offset.exclusion_of_scores,
    ``rankOne_fluctuation_CLT_of_three, ``rankOne_fluctuation_CLT_of_fixed, ``rankOne_fluctuation_CLT_of_comparison,
    ``Spectral.binMean_le, ``Spectral.meanReps, ``Spectral.uniform_tail, ``Spectral.uniformGainEstimate,
    ``Spectral.change_direction, ``Spectral.rounding, ``Spectral.Rounded.mean, ``Spectral.uniform_rate,
    ``Spectral.gain_of_mean, ``Spectral.gain_of_fixed_weights, ``Offset.escape,
    ``Spectral.directional_powers, ``PilotWidth.shiftedException_le, ``PilotWidth.truncatedEstimate_of_gaussian,
    ``GOE.Resolvent.abs_error_log, ``GOE.Resolvent.center_rate, ``GOE.moment_rate,
    ``Spectral.corrected_lower, ``Spectral.fixed_light, ``Spectral.meanEstimate, ``Spectral.pilotSupport,
    ``Spectral.typical_powers, ``PilotWidth.truncatedEstimate_of_powers, ``Offset.forced,
    ``Spectral.sampleLaw, ``Spectral.goeMoments, ``Spectral.Transport.bootstrap,
    ``Spectral.Transport.root_close, ``Spectral.Transport.near_potential, ``Spectral.Transport.compare,
    ``Spectral.Transport.quantiles, ``Spectral.Transport.outward, ``Spectral.inwardEstimate,
    ``PilotWidth.truncatedEstimate, ``PilotWidth.Radial.stein_sym, ``PilotWidth.radialAverage,
    ``Spectral.outwardEstimate, ``GOE.Mixed.forced_words, ``GOE.Mixed.middle_polynomial,
    ``PilotWidth.Late.forced_words, ``PilotWidth.Late.miss_prob, ``PilotWidth.Late.late_polynomial,
    ``PilotWidth.Shift.regress, ``PilotWidth.Shift.regression_bound, ``PilotWidth.Shift.initial,
    ``PilotWidth.Shift.step, ``PilotWidth.Shift.terminal, ``PilotWidth.Shift.iterate,
    ``PilotWidth.Shift.terminal_tail, ``PilotWidth.Shift.all_held, ``PilotWidth.Shift.simultaneous,
    ``PilotWidth.localComparison, ``pilotStep, ``pilotLaw, ``pilotCompletion, ``rankOne_section_lower,
    ``not_reference_CLT, ``not_actualFitProfile, ``rankOne_fit_below_window, ``rankOne_profile_iff_exclusion,
    ``rankOne_fluctuation_CLT_of_scores, ``Level.Joint.Process.exit, ``Level.Joint.second,
    ``Level.Joint.spread_second, ``Level.Joint.coupling, ``Level.Joint.transport_limit,
    ``Level.Joint.capControl, ``Level.Joint.freeControl, ``Level.Joint.uncap_limit,
    ``Level.Shift.bandEstimate, ``Level.Shift.mixedEstimate, ``Level.Free.pairEstimate,
    ``Level.Free.driftEstimate, ``Level.Free.step_of_pair, ``Level.Free.simultaneous,
    ``Offset.freeEstimate, ``Offset.scoreEstimate_of_free, ``Offset.scoreEstimate, ``pilotExclusion,
    ``rankOne_section_upper, ``shiftedFitProfile, ``deficitFitProb_zero, ``rankOne_center_iff,
    ``rankOne_fit_probability, ``rankOne_fit_above_window, ``ellipsoid_standardized_CLT,
    ``ellipsoid_threshold_CLT]
  for target in targets do
    for axiomName in ← Lean.collectAxioms target do
      unless allowed.contains axiomName do
        throwError "{target} depends on unexpected axiom {axiomName}"
  logInfo m!"Pinned the reference, the exact fitting profile and the unconditional CLT and audited {targets.length} probability reductions."
