import roadmap.critical_intermediate_positive_stems
import roadmap.critical_intermediate_narrow_stems
import roadmap.critical_intermediate_masked_wrap
import roadmap.critical_intermediate_vertical
import roadmap.critical_intermediate_transverse
import roadmap.critical_intermediate_trace
import roadmap.critical_intermediate_stem_boundary
import roadmap.critical_intermediate_scalar_constant
import roadmap.critical_intermediate_root_forcing
import roadmap.critical_intermediate_restored_derivative
import roadmap.critical_intermediate_receiver
import roadmap.critical_intermediate_raw_forcing
import roadmap.critical_intermediate_radial_root
import roadmap.critical_intermediate_projection
import roadmap.critical_intermediate_projected_creation
import roadmap.critical_intermediate_pinned_inventory
import roadmap.critical_intermediate_path
import roadmap.critical_intermediate_offdiag
import roadmap.critical_intermediate_mixed_prices
import roadmap.critical_intermediate_mixed_moment
import roadmap.critical_intermediate_mixed_initial
import roadmap.critical_intermediate_low_creation_records
import roadmap.critical_intermediate_leading_receiver
import roadmap.critical_intermediate_jacobi
import roadmap.critical_intermediate_inverse_diagonal
import roadmap.critical_intermediate_horizontal
import roadmap.critical_intermediate_gram
import roadmap.critical_intermediate_fresh_record_price
import roadmap.critical_intermediate_direct_pin
import roadmap.critical_intermediate_direct_mean
import roadmap.critical_intermediate_derivative_residuals
import roadmap.critical_intermediate_deleted_pin
import roadmap.critical_intermediate_creation
import roadmap.critical_intermediate_created_sector
import roadmap.critical_intermediate_created_profiles
import roadmap.critical_intermediate_created_jacobi
import roadmap.critical_intermediate_cost_tail
import roadmap.critical_intermediate_column_pin
import roadmap.critical_intermediate_column_moment
import roadmap.critical_intermediate_column_fluctuation
import roadmap.critical_intermediate_absolute_cost_tail
import roadmap.critical_intermediate_small_forcing
import roadmap.critical_intermediate_single_response
import roadmap.critical_intermediate_root_prefix
import roadmap.critical_intermediate_propagated
import roadmap.critical_intermediate_derivative
import roadmap.critical_thirty_one_sixteenths
import roadmap.critical_intermediate_terminal
import roadmap.critical_intermediate_row_overlap
import roadmap.critical_intermediate_fresh_chains
import roadmap.critical_first_ideal_refinements
import roadmap.critical_first_positive_unmarked_contacts
import roadmap.critical_first_unmarked_ideal_count
import roadmap.critical_first_unmarked_ideal_mass
import roadmap.critical_first_positive_unmarked_window
import roadmap.critical_first_interface_column_transfer
import roadmap.critical_first_costed_column_tier
import roadmap.critical_first_unmarked_excess_count
import roadmap.critical_first_unmarked_excess_window
import roadmap.critical_first_external_row
import roadmap.critical_first_excess_root_rows
import roadmap.critical_first_generated_excess_window
import roadmap.critical_first_local_pair_mass
import roadmap.critical_first_primitive_patterns
import roadmap.critical_first_minimum_coarsenings
import roadmap.critical_first_excess_arc_slack
import roadmap.critical_first_excess_copy_interface
import roadmap.critical_first_excess_interface_rows
import roadmap.critical_first_split_coarsenings
import roadmap.critical_first_excess_coarsening_mass
import roadmap.critical_first_split_coarsening_mass
import roadmap.critical_first_excess_descendants
import roadmap.critical_first_primitive_excess_count
import roadmap.critical_first_primitive_excess_window
import roadmap.critical_first_costed_excess_matchings
import roadmap.critical_first_complete_window
import roadmap.critical_first_complete_minimum
import roadmap.critical_first_mixed_sharing_window
import roadmap.critical_first_row_sharing_window
import roadmap.critical_first_shared_interfaces
import roadmap.critical_first_six_copy_mass
import roadmap.critical_vertical_unit_terminal
import roadmap.critical_first_root_rows_window
import roadmap.critical_first_paired_shape_mass
import roadmap.critical_collision_stem_density
import roadmap.critical_matching_columns_window
import roadmap.critical_first_copy_peeling
import roadmap.critical_vertical_path_mean
import roadmap.critical_binary_decorations
import roadmap.critical_geometric_stems
import roadmap.critical_vertical_scalar_energy
import roadmap.critical_first_branch_faces
import roadmap.critical_first_minimum_structure
import roadmap.critical_first_cost_per_deficit
import roadmap.critical_calibrated_marked_floor
import roadmap.critical_frozen_projection_energy
import roadmap.critical_escape_uncentered_edge
import roadmap.critical_escape_centered_head_payment
import roadmap.critical_escape_head_payment_prefix
import roadmap.critical_gram_row_energy
import roadmap.critical_vertical_frozen_row
import roadmap.critical_occupied_two_rows
import roadmap.poincare_reductions
import roadmap.critical_quarter_word_bound
import roadmap.critical_escape_short_tail_decay
import roadmap.critical_escape_neighbor_subcritical_words
import roadmap.critical_escape_quarter_pattern_sum
import roadmap.critical_escape_outer_seam_budget
import roadmap.critical_escape_quarter_incidence_horizon
import roadmap.critical_retained_cost_sign
import roadmap.critical_escape_centered_sectors
import roadmap.critical_escape_three_anchored
import roadmap.critical_escape_anchor_sparse
import roadmap.critical_escape_anchored_edge
import roadmap.critical_escape_three_deficits
import roadmap.critical_escape_adaptive
import roadmap.critical_escape_marked_window
import roadmap.critical_escape_paid_strata
import roadmap.critical_escape_fifth_columns
import roadmap.critical_escape_paired_fibers
import roadmap.critical_escape_pinned_edge
import roadmap.critical_escape_dense_deficits
import roadmap.critical_escape_deficit_thresholds
import roadmap.critical_escape_sparse_quarter
import roadmap.critical_arc_identity
import roadmap.critical_escape_early_rate
import roadmap.critical_escape_marked_prices
import roadmap.critical_recovered_level_rate
import roadmap.critical_recovered_edge
import roadmap.critical_glue_index
import roadmap.critical_nonback_geometry_deep
import roadmap.critical_nonback_cost_contact
import roadmap.critical_nonback_geometry_contracted
import roadmap.critical_glue_fiber_unit_tail
import roadmap.critical_glue_two_full_decay
import roadmap.critical_glue_full_operator
import roadmap.critical_window_first_contacts
import roadmap.critical_occupied_leading_energy
import roadmap.critical_nonback_geometry_orbits
import roadmap.critical_nonback_cell_lift
import roadmap.critical_nonback
import roadmap.critical_fluctuation_level_upper
import roadmap.critical_remainder_first_mean
import roadmap.critical_vertical_polynomial
import roadmap.critical_fluctuation_profile
import roadmap.critical_remainder_first_centering
import roadmap.critical_remainder_backtrack
import roadmap.critical_fluctuation_rows_entry
import roadmap.critical_nonback_deficit_mass
import roadmap.critical_unpaid_operator
import roadmap.critical_backtrack_low
import roadmap.critical_horizontal_polynomial_levels
import roadmap.critical_window_tasks
import roadmap.critical_minimum_deficit
import roadmap.critical_vertical_tasks
import roadmap.critical_mixed_leaf_fresh
import roadmap.critical_mixed_fresh_score
import roadmap.critical_vertical
import roadmap.critical_row_alignment
import roadmap.restored_column_rate
import roadmap.angular_projection_gap
import Lean.Util.CollectAxioms

/-! # Critical-window dependency audit

Run `lake env lean scripts/check_critical_window.lean` after building the roadmap.
The certificate-to-window implication must have only standard axioms. For the
assembled result, follow dependencies that transitively use `sorryAx` and list
the declarations whose own type or value contains it. -/

open Lean Elab Command

private def directlyAdmitted (env : Environment) (root : Name) : CommandElabM (Array Name) := do
  let mut pending := [root]
  let mut visited : NameSet := {}
  let mut admitted : Array Name := #[]
  while let name :: rest := pending do
    pending := rest
    if visited.contains name then continue
    visited := visited.insert name
    unless (← collectAxioms name).contains ``sorryAx do continue
    let some decl := env.find? name | throwError "Could not inspect declaration {name}"
    let dependencies := decl.getUsedConstantsAsSet
    if dependencies.contains ``sorryAx then
      let some idx := env.getModuleIdxFor? name | throwError "Missing module for {name}"
      let modName := env.header.moduleNames[idx.toNat]!
      unless `roadmap |>.isPrefixOf modName do
        throwError "Reachable admitted declaration outside the roadmap: {name} in {modName}"
      admitted := admitted.push name
    for child in dependencies do
      if child != ``sorryAx then pending := child :: pending

  return admitted.qsort Name.lt

-- Pin both directions at the advertised half-width and prefactor.
open Filter Topology EllipsoidFitting EllipsoidFitting.Roadmap in
example : ∀ m : ℕ → ℕ,
    ((∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ)^2/4 - (d : ℝ)^(31/16:ℝ)) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1)) ∧
    ((∀ᶠ d : ℕ in atTop, (d : ℝ)^2/4 + (d : ℝ)^(31/16:ℝ) ≤ m d) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0)) := by
  simpa only [CriticalWindow, show (3/2+7/16:ℝ) = 31/16 by norm_num] using thirty_one_sixteenths

open EllipsoidFitting.Roadmap in
run_cmd do
  let env := (← getEnv).setExporting false
  let conditional := ``criticalWindow_of_calibrated_certificates
  let assembled := ``roadmap_criticalWindow
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [conditional,
    ``VerticalPolynomial.masked_operator_square,
    ``VerticalPolynomial.wrap_family_two_column_energy,
    ``VerticalPolynomial.stem_operator_two_column_energy,
    ``VerticalPolynomial.calibrated_narrow_positive_stem_energy,
    ``VerticalPolynomial.activation_stem_energy,
    ``VerticalPolynomial.filtered_stems_sum_sq,
    ``VerticalPolynomial.calibrated_positive_stem_energy,
    ``criticalWindow_of_positive_stems_at,
    ``criticalWindow_above_twenty_nine_fifteenths,
    ``thirty_one_sixteenths,
    ``EllipsoidFitting.Graph.DerivativeFourier.Secondary.absolute_filtered_frob_of_budget,
    ``VerticalPolynomial.calibrated_absolute_high_cost_trace,
    ``VerticalPolynomial.calibrated_absolute_high_cost_frob,
    ``VerticalPolynomial.calibrated_absolute_cost_frob,
    ``VerticalPolynomial.calibrated_column_measurement_fluctuation,
    ``VerticalPolynomial.column_quadratic_probe_eighth,
    ``VerticalPolynomial.masked_coefficient_fourth_failure,
    ``VerticalPolynomial.calibrated_centered_coefficient_mass,
    ``VerticalPolynomial.calibrated_common_inverse_pin,
    ``VerticalPolynomial.calibrated_linear_cost_budget,
    ``VerticalPolynomial.calibrated_word_cost_tail_mass,
    ``VerticalPolynomial.calibrated_masked_parent_energy,
    ``VerticalPolynomial.calibrated_cost_tail_parent_energy,
    ``VerticalPolynomial.created_jacobi_test_of_parent_levels,
    ``VerticalPolynomial.projected_created_sub_aspect,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.high_raw_sector_of_records,
    ``EllipsoidFitting.Quantitative.polynomialWitness.signedCreated_fourth_low_of_abs_sum,
    ``EllipsoidFitting.Quantitative.polynomialWitness.signedCreated_fourth_low,
    ``VerticalPolynomial.calibrated_created_profile_dimensions,
    ``VerticalPolynomial.calibrated_created_fourth_low_deficits,
    ``VerticalPolynomial.calibrated_low_cost_created_good,
    ``VerticalPolynomial.vertical_of_centered_and_large_creation,
    ``VerticalPolynomial.activation_nonlinear_abs_sum,
    ``VerticalPolynomial.calibrated_signed_created_fourth,
    ``VerticalPolynomial.calibrated_signed_created_good,
    ``VerticalPolynomial.vertical_of_intermediate_restored_constraint,
    ``VerticalPolynomial.calibrated_total_column_cost_mean,
    ``VerticalPolynomial.calibrated_restored_source_deleted_pin,
    ``VerticalPolynomial.calibrated_leading_residuals_good,
    ``VerticalPolynomial.intermediate_initial_hilbert_good,
    ``VerticalPolynomial.intermediate_direct_mean_good,
    ``VerticalPolynomial.intermediate_restored_identity_good,
    ``VerticalPolynomial.calibrated_direct_trial_pin,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.low_stratum_scaled_le,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.fixed_record_sum_at_kernel,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.fixed_record_sum_at_incidence,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.fixed_fresh_record_sum_at_low_volume,
    ``VerticalPolynomial.intermediate_inverse_diagonal_of_pin,
    ``VerticalPolynomial.vertical_of_boundary_receiver_and_pin,
    ``VerticalPolynomial.intermediate_inverse_diagonal_good,
    ``VerticalPolynomial.vertical_of_leading_receiver,
    ``VerticalPolynomial.positive_stems_of_energy,
    ``VerticalPolynomial.leading_receiver_of_positive_stems,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.low_sector_of_stratum_prices,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.low_sector_of_record_prices,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.lowFreshRaw_of_record_prices,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.lowFreshRaw_le_low_volume,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.mixed_initial_raw_fourth,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.mixed_initial_chain_trace_fourth,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.mixedMomentConstant_nonneg,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.mixed_raw_fourth_at_word_scale_of_power,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.mixed_raw_fourth_at_word_scale,
    ``VerticalPolynomial.calibrated_mixed_raw_fourth_of_power,
    ``VerticalPolynomial.calibrated_mixed_raw_fourth,
    ``VerticalPolynomial.calibrated_initial_and_raw_leading_good,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.mixed_pinned_total,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.mixed_horizontal_pinned_total,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.mixed_record_total_incidence,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.mixedWordConstant_nonneg,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.mixed_record_sum_at_word_scale,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.fresh_pinned_incidence_bound,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.fresh_pinned_total_bound,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.fresh_record_with_incidence,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.mixed_pinned_incidence_bound,
    ``EllipsoidFitting.Graph.InitialRootedWick.SourcePins.mixed_record_with_incidence,
    ``VerticalPolynomial.intermediate_projected_created_good,
    ``VerticalPolynomial.intermediate_radial_root_good,
    ``VerticalPolynomial.intermediate_signed_root_good,
    ``VerticalPolynomial.intermediate_centered_collision_of_root,
    ``VerticalPolynomial.intermediate_centered_collision_good,
    ``VerticalPolynomial.calibrated_restored_derivative_leading_good,
    ``VerticalPolynomial.constraintRemainder_sub_leading,
    ``VerticalPolynomial.calibrated_restored_sub_leading_good,
    ``thirty_one_sixteenths_of_restored_constraint,
    ``thirty_one_sixteenths_of_restored_large_creation,
    ``VerticalPolynomial.calibrated_derivative_inverse_good,
    ``VerticalPolynomial.calibrated_kernel_sub_receiver_root_good,
    ``VerticalPolynomial.calibrated_kernel_sub_receiver_of_root,
    ``VerticalPolynomial.intermediate_propagated_energies,
    ``VerticalPolynomial.intermediate_trial_sub_shared,
    ``VerticalPolynomial.intermediate_vertical_sub_kernel,
    ``VerticalPolynomial.vertical_of_intermediate_kernel,
    ``VerticalPolynomial.intermediate_root_prefix_good,
    ``VerticalPolynomial.calibrated_single_responses_good,
    ``VerticalPolynomial.calibrated_shared_sub_kernel_good,
    ``VerticalPolynomial.calibrated_projected_source_tail_good,
    ``VerticalPolynomial.calibrated_small_input_energy,
    ``VerticalPolynomial.intermediate_small_input_good,
    ``VerticalPolynomial.intermediate_small_input_at_cap_good,
    ``thirty_one_sixteenths_of_kernel,
    ``thirty_one_sixteenths_of_short_row_overlaps,
    ``VerticalPolynomial.fresh_multiplier_divided_difference_gap,
    ``VerticalPolynomial.fresh_inverse_divided_difference_gap,
    ``VerticalPolynomial.inverse_divided_difference_between_zero_and_one,
    ``VerticalPolynomial.inverse_divided_difference_lipschitz,
    ``VerticalPolynomial.third_log_fresh_inverse_gap,
    ``VerticalPolynomial.third_log_fresh_inverse_multiplier,
    ``VerticalPolynomial.third_log_fresh_inverse_common_node,
    ``VerticalPolynomial.third_log_integral_common_node,
    ``ProfileEscape.calibrated_random_gram_energy_below_one_fortieth,
    ``ProfileEscape.calibrated_collision_energy_below_one_fortieth,
    ``intermediate_dual_empirical_energies,
    ``ProfileEscape.calibrated_backtrack_energy_of_degree,
    ``ProfileEscape.calibrated_horizontal_of_level_rate,
    ``VerticalPolynomial.short_inverse_on_jacobi_gates,
    ``VerticalPolynomial.calibrated_short_offdiag_inverse,
    ``VerticalPolynomial.projected_pair_offdiag_solve,
    ``VerticalPolynomial.offdiag_reference_on_short_receiver,
    ``VerticalPolynomial.reference_pairing_of_offdiag_score,
    ``VerticalPolynomial.third_log_scalar_error_good,
    ``VerticalPolynomial.thirdLogScalar_poly,
    ``VerticalPolynomial.third_log_scalar_power_of_second_moment,
    ``VerticalPolynomial.reference_pairing_of_third_log_scalar,
    ``VerticalPolynomial.normal_source_residual,
    ``VerticalPolynomial.projection_normal_residual,
    ``VerticalPolynomial.normal_source_norm,
    ``VerticalPolynomial.triple_log_inverse,
    ``VerticalPolynomial.cleared_projection_error,
    ``VerticalPolynomial.calibrated_short_projection,
    ``VerticalPolynomial.shortPolynomialComparison_poly,
    ``VerticalPolynomial.vertical_of_short_polynomial_comparison,
    ``VerticalPolynomial.calibrated_raw_input_energy,
    ``VerticalPolynomial.intermediate_raw_input_good,
    ``VerticalPolynomial.intermediate_used_row_good,
    ``VerticalPolynomial.intermediate_mp_forcing_good,
    ``VerticalPolynomial.intermediate_root_forcing_good,
    ``VerticalPolynomial.calibrated_stem_interval_clipped_fourth,
    ``VerticalPolynomial.vertical_of_short_row_overlap,
    ``VerticalPolynomial.calibrated_coordinate_dimensions,
    ``VerticalPolynomial.calibrated_measured_stem_gates,
    ``VerticalPolynomial.constantTerminal_framed,
    ``VerticalPolynomial.third_log_constant_on_gates,
    ``VerticalPolynomial.mpInversePolynomial_constant_add_positive,
    ``VerticalPolynomial.third_log_weighted_constant_good,
    ``VerticalPolynomial.thirdLogScalar_eq_constant_add_positive,
    ``VerticalPolynomial.third_log_scalar_power_of_positive_modes,
    ``VerticalPolynomial.intermediate_boundary_energy,
    ``VerticalPolynomial.intermediate_stem_boundary_good,
    ``VerticalPolynomial.quartic_terminal_feature_zero,
    ``VerticalPolynomial.quartic_terminal_edge_zero,
    ``VerticalPolynomial.native_first_gram_term_mean_zero,
    ``VerticalPolynomial.qf_failure_le_clipped_trace,
    ``VerticalPolynomial.qf_failure_le_intermediate_fourth,
    ``VerticalPolynomial.feedback_diagonal_fourth,
    ``VerticalPolynomial.vertical_estimate_of_intermediate_fourth_at,
    ``VerticalPolynomial.vertical_estimate_of_intermediate_fourth,
    ``VerticalPolynomial.calibrated_stem_energy_at_power,
    ``VerticalPolynomial.calibrated_operator_stem_good,
    ``VerticalPolynomial.vertical_of_short_native_comparison,
    ``VerticalPolynomial.nativeReceiver_sub_thirdLogReceiver,
    ``VerticalPolynomial.third_log_stem_energy,
    ``VerticalPolynomial.third_log_stem_frob_good,
    ``VerticalPolynomial.third_log_stem_pairing_good,
    ``VerticalPolynomial.third_log_reference_error_good,
    ``intermediate_primal_of_vertical,
    ``intermediate_refutation_of_vertical,
    ``thirty_one_sixteenths_of_vertical,
    ``thirty_one_sixteenths_of_short_comparison,
    ``thirty_one_sixteenths_of_short_polynomial,
    ``thirty_one_sixteenths_of_clipped_fourth,
    ``intermediate_reference_pairing,
    ``thirty_one_sixteenths_of_transverse,
    ``thirty_one_sixteenths_of_transverse_and_short_scalar,
    ``thirty_one_sixteenths_of_transverse_and_short_second_moment,
    ``dimension_le_degree_300_of_exponent,
    ``witness_boundary_probability_of_degree,
    ``primal_construction_of_controls_at_degree,
    ``dual_construction_of_controls_at_degree,
    ``dual_trace_of_positive_slack,
    ``dual_refutation_of_control_and_energies_at_slack,
    ``VerticalPolynomial.calibrated_fractional_log_inverse_error,
    ``VerticalPolynomial.unit_path_error_at_cap,
    ``VerticalPolynomial.unitPathAt_poly,
    ``VerticalPolynomial.deep_stem_energy_at_ratio,
    ``VerticalPolynomial.native_pair_error_good_all_slacks,
    ``VerticalPolynomial.native_polynomial_transfer_good_all_slacks,
    ``VerticalPolynomial.reference_pairing_of_native_path_all_slacks,
    ``VerticalPolynomial.native_receiver_frob_good_all_slacks,
    ``VerticalPolynomial.reference_pairing_above_half_all_slacks,
    ``VerticalPolynomial.vertical_of_tasks_at_power_all_slacks,
    ``ShortCollision.first_incidence_of_confined_mates, ``ShortCollision.first_reversal_of_confined_tree_mates,
    ``ShortCollision.first_minimum_each_tree_exports,
    ``ShortCollision.first_confined_tree_constant, ``ShortCollision.first_confined_rows_all_internal,
    ``ShortCollision.first_row_sharing_forces_external_row,
    ``ShortCollision.first_dense_copy_alignment,
    ``ProfileEscape.calibrated_first_minimum_of_row_sharing_kernel,
    ``ProfileEscape.first_patterns_le_interior_column_choices, ``ProfileEscape.calibrated_first_discounted_column_kernel,
    ``ProfileEscape.first_interior_choices_times_unused, ``ProfileEscape.calibrated_first_minimum_of_discounted_sharing,
    ``ShortCollision.first_external_row_boundary_mates, ``ShortCollision.first_external_shared_roots,
    ``ShortCollision.first_external_shared_row_is_root, ``ShortCollision.first_free_row_endpoint_is_root,
    ``ShortCollision.first_row_slot_card,
    ``ShortCollision.first_interior_column_color, ``ShortCollision.first_external_row_tree_interiors,
    ``ShortCollision.first_external_row_copy_interiors, ``ShortCollision.first_external_root_slots_card_two_or_six,
    ``ShortCollision.first_external_shared_partner, ``ShortCollision.first_copy_class_exports_balance,
    ``ShortCollision.first_single_row_four_exports, ``ShortCollision.first_partner_shared_of_exports_ne_four,
    ``ShortCollision.first_exceptional_has_external_shared, ``ShortCollision.first_shared_root_partner,
    ``ShortCollision.first_external_class_all_roots, ``ShortCollision.first_exceptional_square_occurrences_are_roots,
    ``ShortCollision.first_exceptional_square_four_blocks,
    ``ShortCollision.first_minimum_patterns_constant_row_extensions,
    ``ShortCollision.surviving_polygon_branch, ``ShortCollision.first_survivors_probe,
    ``ShortCollision.first_dense_copy_extensions, ``ShortCollision.first_dense_copy_contraction,
    ``ShortCollision.first_dense_outside_card, ``ShortCollision.first_dense_fourteen_tree_mass,
    ``ShortCollision.calibrated_first_dense_copy_fourteen_tree,
    ``ShortCollision.first_shared_root_export_to_partner, ``ShortCollision.first_shared_ear_exports_to_partner,
    ``ShortCollision.first_dense_iff_two_root_exports, ``ShortCollision.first_all_dense_of_seven_dense,
    ``ShortCollision.first_shared_surviving_branch_reciprocal, ``ShortCollision.first_disjoint_surviving_branch_reciprocal,
    ``ShortCollision.first_surviving_branch_partner,
    ``ShortCollision.first_dense_copy_external_root, ``ShortCollision.first_dense_word_alignments,
    ``ProfileEscape.first_boundary_only_alignments, ``ProfileEscape.first_boundary_only_subset_aligned,
    ``ProfileEscape.calibrated_first_dense_aligned_minimum, ``ProfileEscape.calibrated_minimum_remove_dense_aligned,
    ``ShortCollision.first_survivors_erase_partners, ``ShortCollision.first_external_partners_same_type,
    ``ShortCollision.first_minimum_pair_layout,
    ``ShortCollision.first_row_crossing_has_wick_mate, ``ShortCollision.first_mixed_four_pair_rows_local,
    ``ShortCollision.first_mixed_four_pair_column_excess, ``ShortCollision.first_mixed_four_pair_column_gluing,
    ``ShortCollision.first_mixed_four_pair_gluing_unique, ``ShortCollision.first_minimum_le_mixed_pair_restrictions,
    ``ProfileEscape.calibrated_first_minimum_sub_mixed_sharing, ``seven_fourths_of_mixed_sharing_columns,
    ``ShortCollision.first_interior_tree_alignment,
    ``ShortCollision.first_sparse_interior_target_tree, ``ShortCollision.first_interior_lands_interior,
    ``ShortCollision.first_exists_interior_slot, ``ShortCollision.first_sparse_tree_permutation,
    ``ShortCollision.first_sparse_of_not_dense, ``ShortCollision.first_sparse_branch_tree_matching,
    ``ShortCollision.first_sparse_reciprocal_alignments,
    ``ShortCollision.first_sparse_pair_restrictions_card, ``ShortCollision.first_sparse_pair_code_card,
    ``ShortCollision.first_sparse_matched_restrictions_card,
    ``ShortCollision.first_paired_at_most_one_split_on, ``ShortCollision.first_paired_tree_masks_cover_on,
    ``ShortCollision.first_paired_split_cut_at_row_on, ``ShortCollision.first_mutual_tree_masks_cover_on,
    ``ShortCollision.firstCopyDisjointRows_of_all, ``ShortCollision.first_minimum_row_transport_on,
    ``ShortCollision.first_minimum_row_transport, ``ShortCollision.first_minimum_row_footprint,
    ``ShortCollision.firstRowFootprint_card_le_column_copies, ``ShortCollision.firstCopyRows_card_le_two,
    ``ShortCollision.first_minimum_branch_only_rows_card, ``ShortCollision.first_row_partner_of_two_blocks,
    ``ShortCollision.first_dense_copies_count, ``ShortCollision.first_dense_copies_bare_count,
    ``ShortCollision.first_pair_restrictions_le_modes,
    ``ShortCollision.first_dense_pair_restrictions_card,
    ``ProfileEscape.first_selected_minimum_le_local_pair_mass, ``ProfileEscape.first_selected_minimum_of_local_pair_power,
    ``ProfileEscape.first_local_pair_capacity_le, ``ProfileEscape.first_local_pair_mass_le_kernel,
    ``ShortCollision.first_local_reciprocal_of_global, ``ShortCollision.first_local_reciprocal_restrictions_card,
    ``ShortCollision.first_mutual_induced_shape_aligned_on,
    ``ShortCollision.first_aligned_quartet_capacity_expansion, ``ShortCollision.first_aligned_quartet_mass,
    ``ShortCollision.first_disjoint_rows_of_empty_pairs, ``ShortCollision.first_disjoint_matched_restrictions_card,
    ``ShortCollision.first_complete_pair_restrictions, ``ProfileEscape.first_complete_local_pair_mass,
    ``ProfileEscape.calibrated_first_complete_minimum,
    ``seven_fourths_of_excess_later_and_vertical,
    ``criticalWindow_of_fixed_certificates, ``dual_empirical_energies_of_score_radius,
    ``dual_empirical_energies_of_collision_power, ``neg_power_small,
    ``ProfileEscape.calibrated_localized_gram_fourth, ``ProfileEscape.calibrated_localized_gram_energy,
    ``ProfileEscape.calibrated_gated_collision_energy, ``dual_empirical_energies_below_one_eleventh,
    ``calibrated_weighted_backtrack, ``calibrated_activation_sub_long, ``longActivationRemainder_eq_words,
    ``horizontalWitnessControl_of_longActivation, ``horizontal_control_of_weighted_marked_localized,
    ``calibrated_first_random_fourth_gt_power, ``first_random_difference_fourth_lower,
    ``calibrated_first_marked_fourth_gt_power, ``ProfileEscape.gaussian_fourth_budget_failure,
    ``ProfileEscape.activation_weighted_of_moments, ``ProfileEscape.calibrated_marked_activation_fourth_sub_words,
    ``ProfileEscape.calibrated_activation_dense_error_twenty, ``ProfileEscape.activationWickWords_eq_minimum_add_excess,
    ``ProfileEscape.localized_trace_eq_activationWickWords, ``ProfileEscape.marked_localized_trace_eq_activationWickWords,
    ``VerticalPolynomial.simultaneous_deleted_projection_gates, ``VerticalPolynomial.calibrated_mixed_row_energy,
    ``VerticalPolynomial.calibrated_frozen_row_energy, ``VerticalPolynomial.calibrated_pairing_deletion_error,
    ``VerticalPolynomial.vertical_of_tasks_at_power, ``seven_fourths_of_controls,
    ``seven_fourths_of_long_activation, ``seven_fourths_of_moment_words, ``seven_fourths_of_activation_power,
    ``seven_fourths_of_controls_at, ``calibrated_activation_location_moment_at,
    ``seven_fourths_of_moment_words_at_power, ``seven_fourths_of_unpaid_eighth,
    ``seven_fourths_of_capped_unpaid_eighth_at, ``seven_fourths_of_capped_unpaid_eighth,
    ``seven_fourths_of_capped_eighth_above_two, ``ProfileEscape.activation_weighted_of_moment_powers,
    ``ProfileEscape.activation_weighted_of_first_good, ``ProfileEscape.first_nonback_trace_eq_words,
    ``ProfileEscape.calibrated_first_centered_eighth, ``ProfileEscape.calibrated_first_eighth_split,
    ``ProfileEscape.calibrated_nonback_cutoff_upgrade, ``ProfileEscape.calibrated_capped_nonback_cutoff_upgrade,
    ``ProfileEscape.calibrated_first_capped_nonback_good, ``ProfileEscape.calibrated_first_good_of_capped_eighth,
    ``ProfileEscape.fixedCostPaid_of_power, ``ProfileEscape.calibrated_fixed_dense_subset,
    ``ProfileEscape.calibrated_fixed_location_dense_error, ``ProfileEscape.calibrated_paired_eighth_mass,
    ``ProfileEscape.calibrated_first_nonback_sub_unpaid, ``ProfileEscape.calibrated_first_nonback_sub_unpaid_filter,
    ``ShortCollision.saturated_wick_leaf_pairs, ``ShortCollision.controlledDiagrams_at_minimum_iff,
    ``ProfileEscape.firstUnpaidEighthWords_eq_minimum_add_excess,
    ``ProfileEscape.calibrated_first_minimum_orbit_price_of_support_subset,
    ``ProfileEscape.calibrated_first_unpaid_minimum_count, ``ProfileEscape.calibrated_first_unpaid_of_count_and_excess,
    ``ShortCollision.native_minimum_three_arcs, ``ShortCollision.first_minimum_copy_budget,
    ``ShortCollision.minimum_square_separator_local, ``ShortCollision.minimum_row_disjoint_label,
    ``ShortCollision.first_minimum_branch_addresses, ``ShortCollision.calibrated_first_branch_address_count,
    ``ShortCollision.first_unpaid_patterns_le_completions, ``ShortCollision.calibrated_first_minimum_count_of_completions,
    ``ProfileEscape.first_wick_leaf_price, ``ProfileEscape.first_orbit_price_at_deficit,
    ``ProfileEscape.calibrated_first_orbit_price_at_deficit, ``ProfileEscape.calibrated_first_unpaid_excess_count,
    ``ProfileEscape.marked_unpaired_cost_le_total, ``ProfileEscape.controlledDiagrams_of_total_cost,
    ``ProfileEscape.calibrated_first_total_cost_mass, ``ProfileEscape.firstTotalCostPaid_of_logarithmic_cost,
    ``ProfileEscape.calibrated_first_unpaid_sub_large_cost, ``ProfileEscape.firstSelectedMinimum_le_half_rows,
    ``ProfileEscape.firstSelectedMinimum_le_iso_budget, ``ProfileEscape.calibrated_first_minimum_sub_isoResidual_power,
    ``ProfileEscape.firstMatchingBudget_pos_iff, ``ProfileEscape.firstSelectedMinimum_le_all_pairings,
    ``ProfileEscape.firstMatchingResidualAt_card, ``ProfileEscape.calibrated_first_minimum_sub_matchingResidual_power,
    ``ProfileEscape.calibrated_first_minimum_of_signed_rectangles, ``ProfileEscape.calibrated_first_minimum_freezing,
    ``ProfileEscape.truncated_aspect_error, ``ProfileEscape.calibrated_first_minimum_taylor,
    ``ProfileEscape.calibrated_first_matching_taylor, ``seven_fourths_of_first_pattern_estimates,
    ``seven_fourths_of_first_matching_estimates,
    ``ShortCollision.first_minimum_unique_gap_circle, ``ShortCollision.first_minimum_two_single_branch_copies,
    ``ShortCollision.first_external_mate_path, ``ShortCollision.first_minimum_two_copy_partners,
    ``ShortCollision.first_copy_destination_cost, ``ShortCollision.first_copy_remainder_card,
    ``ShortCollision.first_copy_remainder_choices, ``ShortCollision.first_copy_coordinate_balance,
    ``ShortCollision.first_minimum_circle_intersection_le_two, ``ShortCollision.first_minimum_shared_chord_separates,
    ``ShortCollision.first_minimum_chord_incidence_le_two, ``ShortCollision.first_minimum_boundary_incidence,
    ``ShortCollision.first_minimum_interior_chord_incidence, ``ShortCollision.encoded_row_support_injective,
    ``ShortCollision.firstRowFootprint_injective, ``ShortCollision.first_minimum_row_partner,
    ``ShortCollision.first_minimum_nonbranch_row_matchings, ``ShortCollision.first_minimum_tree_branch_only_rows_card,
    ``ShortCollision.first_row_footprint_of_two_blocks, ``ShortCollision.first_minimum_rows_two_of_no_separator,
    ``ShortCollision.first_patterns_le_localized_row_codes, ``ShortCollision.first_row_disjoint_circle_fiber_count,
    ``ShortCollision.first_row_disjoint_patterns_le_circle_image, ``ShortCollision.firstExceptionalRowPool_card,
    ``ShortCollision.first_minimum_exceptional_rows_middle_bound, ``ShortCollision.first_minimum_exceptional_rows_localized,
    ``ShortCollision.first_minimum_patterns_le_circle_count,
    ``ProfileEscape.first_selected_completions_le_circle_completions, ``ProfileEscape.first_selected_branch_kernel_le_circle_kernel,
    ``ProfileEscape.first_selected_patterns_le_cost_product, ``ProfileEscape.first_selected_minimum_le_branch_completion_rows,
    ``ProfileEscape.calibrated_first_selected_of_branch_rows, ``ProfileEscape.firstStemMatchingBudget_pos_iff,
    ``ProfileEscape.distinct_bare_stems_gain, ``ProfileEscape.firstSelectedMinimum_le_stem_matchings,
    ``ProfileEscape.firstStemResidualAt_card, ``ProfileEscape.calibrated_first_minimum_sub_stem_selection,
    ``ProfileEscape.calibrated_first_minimum_sub_stemResidual_power, ``ProfileEscape.firstBalancedStemResidualAt_card,
    ``ProfileEscape.firstBalancedStemResidualAt_budget, ``ProfileEscape.firstBalancedStemResidualAt_optimal,
    ``ProfileEscape.firstBalancedStemResidualAt_of_overflow, ``ProfileEscape.firstBalancedStemResidualAt_le_iff_cover,
    ``ProfileEscape.firstSelectedExcess_le_matchings, ``ProfileEscape.firstExcessMatchingResidual_card_sub,
    ``ProfileEscape.firstExcessMatchingResidual_high_deficit, ``ProfileEscape.calibrated_first_excess_sub_matchingResidual_power,
    ``ProfileEscape.firstExcessOrbitResidual_mass_le_sub_five, ``ProfileEscape.firstExcessOrbitResidual_count_le_sub_five,
    ``ProfileEscape.calibrated_first_excess_sub_orbitResidual_power, ``ProfileEscape.calibrated_first_selected_excess_count,
    ``ShortCollision.first_minimum_patterns_le_circle_count_by_separators,
    ``ShortCollision.first_minimum_exceptional_rows_and_internal_circles,
    ``first_selected_branch_kernel_le_circle, ``completion_estimates_of_circle_estimates,
    ``seven_fourths_of_first_completion_estimates, ``seven_fourths_of_first_circle_estimates,
    ``first_circle_power_at_201_100,
    ``ShortCollision.native_minimum_unique_middle_block, ``ShortCollision.firstFreeRowEndpoints_spec,
    ``ShortCollision.first_free_row_middle_partner, ``ShortCollision.first_free_rows_copy_injective,
    ``ShortCollision.first_free_row_branch_boundary, ``ProfileEscape.first_selected_patterns_le_joint_circle_count,
    ``calibrated_first_joint_circle_kernel, ``ShortCollision.first_mutual_partner_leaves,
    ``ShortCollision.first_wick_exceptional_row_seeds, ``ShortCollision.first_excess_patterns_le_circle_count,
    ``ShortCollision.first_excess_patterns_le_uniform_circle_count, ``ShortCollision.first_excess_extensions_per_deficit,
    ``ProfileEscape.calibrated_first_excess_circle_transfer, ``ProfileEscape.calibrated_first_excess_circle_ratio,
    ``first_excess_circle_powers_at_201_100, ``ShortCollision.first_ordered_column_count,
    ``ProfileEscape.first_ordered_excess_matching_cost, ``ProfileEscape.calibrated_first_ordered_excess_removal,
    ``seven_fourths_of_matching_columns_and_native_band, ``seven_fourths_of_joint_circles_and_native_band, ``VerticalPolynomial.native_second_moment_band,
    ``VerticalPolynomial.native_piece_cross_moment_zero, ``VerticalPolynomial.native_path_of_band_power,
    ``VerticalPolynomial.native_receiver_energy, ``VerticalPolynomial.reference_pairing_above_half,
    ``EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical.fixedWord_actual_deficit_mass_le_geometric,
    ``EllipsoidFitting.Graph.OriginalEstimatesProof.actualDeficitCoefficientSum_geometric,
    ``ShortCollision.first_copy_masks_for_card, ``ShortCollision.first_mutual_induced_shape_aligned,
    ``VerticalPolynomial.native_receiver_frob_good, ``capped_unpaid_of_selected_residuals,
    ``ShortCollision.small_minimum_single_branch, ``ShortCollision.first_surviving_branch_reciprocal,
    ``ShortCollision.first_separated_ear_for_witness, ``ShortCollision.first_six_survivors_card,
    ``ShortCollision.first_six_survivors_closed, ``ShortCollision.first_six_branch_lifts,
    ``ShortCollision.first_survivors_erase_pair, ``ShortCollision.first_last_two_reciprocal,
    ``ShortCollision.at_most_two_large_surviving_columns, ``ShortCollision.first_four_survivors_probe,
    ``ShortCollision.first_row_disjoint_has_layout, ``ShortCollision.first_pair_gluing_unique,
    ``ShortCollision.first_pair_realizers_card, ``ShortCollision.first_reciprocal_restrictions_card,
    ``ShortCollision.first_pair_extensions_card, ``ShortCollision.first_pair_extensions_comm,
    ``ShortCollision.first_minimum_two_ear_extensions, ``ShortCollision.first_six_copy_class_counts,
    ``ShortCollision.first_six_copy_deficit, ``ShortCollision.first_six_copy_wick_restriction,
    ``ShortCollision.first_six_copy_wick, ``ShortCollision.first_six_copy_sector, ``ShortCollision.first_six_copy_minimum,
    ``ShortCollision.first_six_copy_rows, ``ProfileEscape.first_reciprocal_pair_mass,
    ``ProfileEscape.first_pair_extensions_le_reciprocal, ``ProfileEscape.first_ear_family_card,
    ``ProfileEscape.first_ear_contraction, ``ProfileEscape.first_ear_outside_card,
    ``ProfileEscape.first_ear_sum_le_outside_mass, ``ProfileEscape.first_selected_minimum_le_twelve_tree_mass,
    ``ProfileEscape.calibrated_first_minimum_twelve_tree, ``ProfileEscape.first_outside_count_le_six,
    ``ProfileEscape.first_ear_outside_multiplicity_le_six, ``ProfileEscape.first_ear_outside_mass_le_six,
    ``ProfileEscape.first_reduced_ear_mass_le_six, ``ShortCollision.first_four_pair_refinement_eq,
    ``ShortCollision.first_four_pair_column_excess, ``ShortCollision.first_four_pair_column_gluing,
    ``ShortCollision.first_four_pair_gluing_unique, ``ShortCollision.first_four_pair_patterns_card,
    ``ShortCollision.first_outside_four_pair_iff_split, ``ProfileEscape.first_four_reciprocal_pair_mass,
    ``ProfileEscape.first_four_pair_count_mass, ``ProfileEscape.first_four_pair_selected_bound,
    ``ProfileEscape.not_mem_firstFourMutualMinimum_iff_split, ``ProfileEscape.calibrated_first_four_mutual_minimum,
    ``ProfileEscape.calibrated_minimum_remove_four_mutual, ``ProfileEscape.first_excess_column_allowance_iff,
    ``ProfileEscape.calibrated_first_tiered_matching_columns, ``ProfileEscape.calibrated_first_affordable_tier_grows,
    ``ProfileEscape.calibrated_first_adaptive_columns_exclude, ``ProfileEscape.calibrated_first_adaptive_matching_columns,
    ``seven_fourths_of_adaptive_matching_and_short_cells, ``ProfileEscape.first_paired_interior_double_count,
    ``ProfileEscape.first_paired_column_sector_count, ``VerticalPolynomial.fresh_gram_edge_zero,
    ``VerticalPolynomial.unit_last_step_pruned, ``VerticalPolynomial.shared_fresh_gram_edges,
    ``VerticalPolynomial.unit_last_steps_contracted, ``VerticalPolynomial.fresh_chain_integral,
    ``VerticalPolynomial.gram_power_eq_fresh_add_returning,
    ``VerticalPolynomial.gram_power_integral_eq_contraction_add_returns,
    ``VerticalPolynomial.polynomial_integral_eq_contraction_add_returns,
    ``VerticalPolynomial.calibrated_fresh_chain_weight, ``VerticalPolynomial.calibrated_unit_log_inverse_error,
    ``VerticalPolynomial.unit_path_error_good, ``VerticalPolynomial.unitPath_poly,
    ``VerticalPolynomial.unitPrefixScalar_poly, ``VerticalPolynomial.unit_prefix_error_good,
    ``VerticalPolynomial.native_path_of_unit_prefix, ``ProfileEscape.first_row_disjoint_minimum_eq_four_mutual,
    ``ProfileEscape.calibrated_first_row_disjoint_minimum, ``ProfileEscape.calibrated_first_minimum_remove_row_disjoint,
    ``seven_fourths_of_row_sharing_minimum, ``ProfileEscape.calibrated_first_minimum_of_row_sharing_circle_sums,
    ``ShortCollision.first_shared_interface_weight, ``ShortCollision.first_shared_interface_dichotomy,
    ``ShortCollision.first_row_sharing_internal_mate,
    ``ProfileEscape.first_minimum_word_weight_le_local_pair_mass, ``ProfileEscape.calibrated_first_complete_local_mass,
    ``ShortCollision.first_pattern_deficit_mono, ``ShortCollision.first_pattern_eq_of_refines_deficit,
    ``ShortCollision.first_exists_primitive_refinement, ``ShortCollision.first_native_live_floor,
    ``ShortCollision.first_marked_refinement_sector, ``ShortCollision.first_eight_contact_marks,
    ``ShortCollision.first_deficit_five_marked_alternative, ``ShortCollision.first_pattern_coarsenings_card,
    ``ShortCollision.first_excess_minimum_coarsenings_card, ``ShortCollision.first_deficit_five_coarsening_one_column,
    ``ShortCollision.first_native_arc_surpluses, ``ShortCollision.first_native_three_arc_excess,
    ``ShortCollision.first_native_copy_excess_budget, ``ShortCollision.first_unpaid_excess_branch_addresses,
    ``ShortCollision.first_native_external_interface_arc, ``ShortCollision.first_native_two_external_interfaces,
    ``ShortCollision.first_deficit_five_full_interface, ``ShortCollision.first_shared_roots_of_no_external_column,
    ``ShortCollision.first_tight_external_roots, ``ShortCollision.first_one_loose_row_addresses,
    ``ShortCollision.first_nonroot_shared_rows_tight, ``ShortCollision.first_nonroot_shared_rows_le_one,
    ``ShortCollision.first_one_loose_row_extensions, ``ShortCollision.first_deficit_five_tight_row_extensions,
    ``ShortCollision.first_deficit_five_one_loose_row_extensions, ``ShortCollision.first_pattern_splits_card,
    ``ShortCollision.first_excess_split_minimum_coarsenings_card, ``ShortCollision.firstAffordableSplitCoarsenings_mono,
    ``ShortCollision.first_excess_affordable_split_coarsenings_uniform, ``ShortCollision.first_excess_affordable_split_coarsenings_card,
    ``ProfileEscape.first_excess_geometric_word_price, ``ProfileEscape.first_excess_geometric_merge_price,
    ``ProfileEscape.first_selected_excess_le_word_weight, ``ProfileEscape.first_excess_of_minimum_word_budget,
    ``ProfileEscape.calibrated_first_excess_of_linear_prices, ``ProfileEscape.calibrated_first_excess_of_merge_counts,
    ``ProfileEscape.calibrated_first_excess_minimum_coarsenings, ``ProfileEscape.first_merge_cost_powers_at_201_100,
    ``ProfileEscape.calibrated_first_excess_split_coarsenings, ``ProfileEscape.calibrated_first_excess_paid_splits,
    ``ProfileEscape.first_growing_split_coarsenings_card, ``ProfileEscape.calibrated_first_excess_growing_splits,
    ``ShortCollision.first_live_primitive_generated, ``ShortCollision.first_live_positive_primitive_cover,
    ``ShortCollision.first_deficit_five_live_primitive, ``ShortCollision.first_positive_descendants_weight,
    ``ProfileEscape.calibrated_first_adaptive_descendants, ``ProfileEscape.calibrated_first_excess_of_generator_columns,
    ``ProfileEscape.calibrated_first_excess_of_primitive_columns, ``seven_fourths_of_primitive_excess_columns,
    ``ProfileEscape.first_costed_excess_matching_mass, ``ProfileEscape.first_costed_excess_matching_strict,
    ``ProfileEscape.calibrated_first_excess_costed_matching_budget, ``ProfileEscape.first_costed_excess_covered_spec,
    ``ShortCollision.firstMinimumCoarsenings_subset_affordableSplit, ``ShortCollision.firstAffordableSplitCoarsenings_of_refines,
    ``ShortCollision.first_mem_affordableSplit_iff, ``seven_fourths_of_excess_generator_cover,
    ``ProfileEscape.calibrated_first_costed_matching_descendants, ``ProfileEscape.calibrated_first_split_costed_removal,
    ``ProfileEscape.first_generated_excess_cover, ``ProfileEscape.first_generated_excess_structure,
    ``ProfileEscape.first_generated_excess_at_five, ``seven_fourths_of_generated_excess_columns,
    ``ShortCollision.first_pattern_coarsenings_unweighted_card, ``ShortCollision.first_interface_row_addresses,
    ``ShortCollision.first_three_interface_column_boundary, ``ShortCollision.first_deficit_five_four_row_extensions,
    ``ShortCollision.first_split_price_bounds, ``ProfileEscape.first_costed_fixed_columns_removed,
    ``ProfileEscape.first_costed_address_bonus_bounds, ``ProfileEscape.first_costed_address_bonus_equal_costs,
    ``ProfileEscape.calibrated_first_costed_column_sector, ``ProfileEscape.first_unmarked_cover_count_le,
    ``ProfileEscape.first_unmarked_generator_card, ``ProfileEscape.first_generated_excess_weight_le_unmarked,
    ``ProfileEscape.first_excess_outside_costed_has_generator, ``ProfileEscape.calibrated_first_excess_of_generated_matching_weight,
    ``ProfileEscape.calibrated_first_excess_of_generated_total, ``ProfileEscape.calibrated_first_excess_of_unmarked_total,
    ``ProfileEscape.calibrated_first_unmarked_total_of_matchings, ``seven_fourths_of_unmarked_excess_total,
    ``seven_fourths_of_unmarked_excess_matchings, ``ShortCollision.first_boundary_mates_of_confined_column,
    ``ShortCollision.first_seam_mates_of_confined_column, ``ShortCollision.first_wick_nonroot_pair_addresses,
    ``ShortCollision.first_row_extensions_from_five, ``ProfileEscape.calibrated_first_higher_excess_circle_transfer,
    ``ProfileEscape.calibrated_first_four_interface_circle_transfer,
    ``ProfileEscape.calibrated_first_unmarked_of_address_counts, ``seven_fourths_of_unmarked_address_counts,
    ``ProfileEscape.first_admits_ideal_iff_refines, ``ProfileEscape.first_ideal_coarsenings_card,
    ``ProfileEscape.calibrated_first_ideal_refinements,
    ``ProfileEscape.first_unmarked_contact_copies_le, ``ProfileEscape.first_positive_unmarked_rank_one,
    ``ProfileEscape.first_ideal_wick_quotients_card, ``ProfileEscape.first_unmarked_cover_count_le_positive,
    ``ProfileEscape.first_unmarked_weight_le_positive, ``ProfileEscape.first_ideal_wick_generators_card,
    ``ProfileEscape.calibrated_first_excess_ideal_wick_descendants, ``ProfileEscape.calibrated_first_unmarked_total_le_positive,
    ``ProfileEscape.first_unmarked_address_count_of_positive, ``seven_fourths_of_positive_unmarked_total,
    ``seven_fourths_of_positive_unmarked_address_counts,
    ``ProfileEscape.retained_vertex_weighted_mass, ``ProfileEscape.calibrated_vertex_count_fixed_deficit,
    ``ProfileEscape.calibrated_vertex_count_collision, ``ProfileEscape.calibrated_seven_fourths_vertex_remainder,
    ``ProfileEscape.calibrated_stem_density_fixed_deficit, ``ProfileEscape.stemDensityPrice_le_one,
    ``ProfileEscape.calibrated_stem_density_deficit_tail, ``ProfileEscape.calibrated_stem_rich_tail,
    ``ShortCollision.first_excess_root_row_budget, ``ShortCollision.first_middle_rows_add_nonroots,
    ``ShortCollision.first_wick_root_pair_addresses, ``ShortCollision.first_excess_patterns_le_root_pair_column_count,
    ``ShortCollision.first_root_pair_extensions_per_deficit, ``ShortCollision.first_surviving_excess_patterns_le_circle_count,
    ``ShortCollision.first_unpaid_excess_middle, ``ShortCollision.first_surviving_excess_extensions_per_deficit,
    ``ProfileEscape.calibrated_first_excess_root_pair_circle_transfer, ``ProfileEscape.calibrated_first_surviving_excess_circle_transfer,
    ``ShortCollision.first_paired_at_most_one_split, ``ShortCollision.first_paired_tree_masks_card,
    ``ShortCollision.first_paired_tree_masks_cover, ``ShortCollision.first_paired_split_cut_at_row,
    ``ShortCollision.first_mutual_tree_masks_card, ``ShortCollision.first_mutual_tree_masks_cover,
    ``ShortCollision.first_minimum_two_linear_assignments, ``ShortCollision.first_mutual_induced_shape,
    ``ShortCollision.first_mutual_shape_codes_card, ``ShortCollision.first_mutual_shape_codes_cover,
    ``ShortCollision.first_minimum_two_shape_codes, ``ShortCollision.first_shape_code_iso,
    ``ProfileEscape.first_partner_orbit_sum_le_cost_moment, ``ProfileEscape.calibrated_first_partner_orbit_sum,
    ``ShortCollision.first_code_orbit_mass, ``ShortCollision.first_mutual_shape_orbit_mass,
    ``VerticalPolynomial.rowDistance_comm, ``VerticalPolynomial.word_path_cross_moment_zero_of_tables,
    ``VerticalPolynomial.native_piece_cross_moment_zero_of_tables, ``VerticalPolynomial.nativeBandSum_eq_table_sum,
    ``VerticalPolynomial.nativeTablesCompatible_leaf_band, ``VerticalPolynomial.raw_eq_prefix_add_deep,
    ``VerticalPolynomial.deep_stem_energy, ``VerticalPolynomial.calibrated_deep_stem_energy,
    ``VerticalPolynomial.deep_stem_frob_good, ``VerticalPolynomial.deep_stem_pairing_good,
    ``VerticalPolynomial.reference_short_stem_error_good, ``VerticalPolynomial.normalized_path_frob_good,
    ``VerticalPolynomial.native_short_scalar_error_good, ``VerticalPolynomial.native_path_of_short_scalar,
    ``VerticalPolynomial.selected_second_moment_le_cell_energy, ``VerticalPolynomial.nativeBandSum_le_cellEnergy,
    ``VerticalPolynomial.nativeCellScore_mean_zero, ``VerticalPolynomial.native_band_power_of_cell_energy,
    ``VerticalPolynomial.native_path_of_short_cell_power, ``ProfileEscape.calibrated_first_root_row_matching_columns,
    ``ProfileEscape.first_root_row_excess_powers_at_201_100, ``seven_fourths_of_root_row_matching_and_native_path,
    ``seven_fourths_of_root_row_matching_and_native_band, ``seven_fourths_of_root_row_matching_and_short_cells,
    ``ProfileEscape.calibrated_discounted_l1_exponential, ``ProfileEscape.binary_decorations_discounted_l1, ``ProfileEscape.binaryDecorationStemSum_gt_nine,
    ``ProfileEscape.calibrated_binary_coefficients, ``ProfileEscape.geometric_deficit_tail, ``ProfileEscape.bounded_branching_collision_geometric_tail,
    ``ProfileEscape.bounded_branching_discounted_coefficients, ``ProfileEscape.calibrated_bounded_branching_fixed_deficit,
    ``ProfileEscape.calibrated_first_paired_interior_excess_removal, ``ProfileEscape.calibrated_first_paid_matching_columns_removal,
    ``ProfileEscape.calibrated_first_matching_columns_residual_count, ``ProfileEscape.calibrated_first_matching_columns_residual_circles,
    ``seven_fourths_of_joint_circles_and_native_path, ``VerticalPolynomial.native_pair_error_good,
    ``VerticalPolynomial.raw_graph_variance, ``VerticalPolynomial.native_polynomial_transfer_good,
    ``VerticalPolynomial.reference_pairing_of_native_path, ``VerticalPolynomial.native_level_path_mean_zero,
    ``ShortCollision.first_single_branch_pair_separation, ``ShortCollision.first_no_row_disjoint_minimum_of_distinct_costs,
    ``ProfileEscape.first_ordered_excess_powers_at_201_100, ``ShortCollision.first_wrapped_column_order_obstruction,
    ``ShortCollision.first_minimum_copy_restrictions_card, ``ShortCollision.first_minimum_copy_interface_le_two,
    ``ShortCollision.first_minimum_two_copy_peels, ``ShortCollision.first_partial_row_masks_card,
    ``VerticalPolynomial.reference_pairing_of_signed_path, ``VerticalPolynomial.signedPathScalar_eq_row_test,
    ``VerticalPolynomial.word_centered_path_mean_zero, ``VerticalPolynomial.word_path_cross_moment_zero,
    ``ShortCollision.first_minimum_two_mutual_partners, ``ProfileEscape.first_matched_ordered_column_count,
    ``ProfileEscape.calibrated_first_matched_ordered_excess_removal, ``ProfileEscape.calibrated_growing_branching_collision,
    ``ProfileEscape.calibrated_bounded_branching_collision, ``ProfileEscape.calibrated_bounded_branching_subsum, ``ProfileEscape.calibrated_branching_remainder,
    ``ProfileEscape.centered_head_tail_row_pin, ``ProfileEscape.live_tailNeighborExponent_of_head_payment,
    ``ProfileEscape.calibrated_volume_fourth_of_head_payment, ``ProfileEscape.calibrated_anchored_deficit_summable,
    ``ProfileEscape.calibrated_anchored_of_unpaid_neighbor, ``criticalWindow_of_two_unpaid_anchored_deficits,
    ``ProfileEscape.calibrated_early_escape_of_head_payment,
    ``FirstFluctuation.calibrated_two_row_occupied_energy, ``FirstFluctuation.calibrated_first_two_row_tail,
    ``FirstFluctuation.occupied_hidden_label_choices,
    ``FirstFluctuation.calibrated_first_contacts_after_two_rows, ``criticalWindow_of_contacts_after_two_rows,
    ``simultaneousLowGood_of_first_and_later_contacts, ``criticalWindow_of_contacts_and_two_unpaid_deficits,
    ``VerticalPolynomial.frozen_pairing_majorant_moment, ``VerticalPolynomial.angular_pairing_change_sub_source_tail,
    ``VerticalPolynomial.deleted_angular_quadratic_tail, ``VerticalPolynomial.calibrated_angular_interaction_cost,
    ``VerticalPolynomial.calibrated_frozen_source_cost,
    ``VerticalPolynomial.angular_mixed_row_moment, ``VerticalPolynomial.angular_mixed_row_tail,
    ``VerticalPolynomial.summed_angular_mixed_cost,
    ``ChainEnergy.row_increment_quartic, ``ChainEnergy.row_increment_fourth, ``ChainEnergy.deleted_fourth_on_small_energy,
    ``ChainEnergy.dual_nonlinear_upper_of_remaining_row_cost,
    ``ProfileEscape.calibrated_signed_minimum_words_of_head_payment, ``ProfileEscape.calibrated_positive_random_escape_of_head_payment,
    ``ProfileEscape.calibrated_retained_edge_of_head_payment,
    ``ProfileEscape.calibrated_quarter_absolute_word_sum_le,
    ``ProfileEscape.calibrated_quarter_pattern_sum_le, ``ProfileEscape.calibrated_quarter_pattern_sum_summable,
    ``ProfileEscape.quarterNeighborWordMass_eq_zero, ``ProfileEscape.calibrated_quarter_random_escape,
    ``ProfileEscape.calibrated_quarter_pattern_aspect_error, ``ProfileEscape.calibrated_quarter_pattern_aspect_error_summable,
    ``ProfileEscape.uncentered_head_surplus_paid, ``ProfileEscape.uncentered_tailNeighborExponent_le,
    ``EllipsoidFitting.Graph.OriginalEstimatesProof.fixed_head_partner_ne_own_tail,
    ``EllipsoidFitting.Graph.OriginalEstimatesProof.fixed_head_nonfresh_column_four,
    ``ProfileEscape.calibrated_quarter_long_tail_error, ``ProfileEscape.calibrated_subcritical_signed_minimum_words,
    ``ProfileEscape.minimum_paired_fourier_coordinate, ``ProfileEscape.minimum_wick_factorial,
    ``ProfileEscape.paired_degree_contraction_count, ``ProfileEscape.minimum_fourth_eq_pattern_sum,
    ``ProfileEscape.quarterWordPatternMass_nonneg, ``ProfileEscape.quarterIncidenceHorizonStratum_eq_pattern_sum, ``ProfileEscape.calibrated_quarter_escape_of_pattern_sum,
    ``ProfileEscape.multiTailAnchorExponent_eq_inner_sub_outer, ``ProfileEscape.upper_minimum_outer_seams,
    ``ProfileEscape.multi_anchor_sector_cover_of_budget, ``ProfileEscape.sorted_multi_volume_sum,
    ``EllipsoidFitting.Graph.HorizontalPins.two_exterior_word_volume_square,
    ``ProfileEscape.calibrated_quarter_outer_join_subrange, ``ProfileEscape.calibrated_quarter_double_endpoint_subrange, ``ProfileEscape.fourthCenteredSectors_three_card,
    ``ShortCollision.survivor_copy_middle, ``ShortCollision.twice_order_le_survivor_middleStepCount,
    ``ShortCollision.minimum_survivor_saturated, ``ShortCollision.centered_pair_same_active,
    ``ShortCollision.centered_count_add_middle_le_twice_deficit, ``ShortCollision.centered_count_le_twice_excess,
    ``ShortCollision.minimum_sector_eq_false, ``ProfileEscape.minimum_fourth_masked_eq_uncentered,
    ``ProfileEscape.anchoredDenseStratum_quarter_eq_uncentered,
    ``ProfileEscape.calibrated_quarter_escape_of_late_uncentered_minimum,
    ``ProfileEscape.calibrated_quarter_incidence_decay, ``ProfileEscape.calibrated_quarter_escape_of_incidence_horizons,
    ``ProfileEscape.live_tailAnchorExponent_le_of_outer_joins,
    ``EllipsoidFitting.Graph.OriginalEstimatesProof.physical_tail_outer_join,
    ``EllipsoidFitting.Graph.OriginalEstimatesProof.shared_outer_join_pins,
    ``EllipsoidFitting.Graph.OriginalEstimatesProof.sorted_cover_with_tail_endpoints,
    ``calibrated_retained_opposite_signs_at_cost_five,
    ``criticalWindow_of_three_sector_anchored_deficits,
    ``criticalWindow_of_three_anchored_deficits, ``ProfileEscape.quarter_anchor_budget_iff,
    ``ProfileEscape.calibrated_anchored_sparse_volume_fourth,
    ``ProfileEscape.anchor_sector_cover_of_budget, ``ProfileEscape.live_tailAnchorExponent_le,
    ``ProfileEscape.sparse_anchor_stratum_fourth,
    ``ProfileEscape.calibrated_positive_random_escape_of_tail_anchors,
    ``ProfileEscape.calibrated_retained_edge_of_tail_anchors,
    ``criticalWindow_of_three_head_deficits, ``calibrated_escape_of_remaining_anchored_deficits,
    ``ProfileEscape.calibrated_fifth_volume_fourth_endpoint, ``ProfileEscape.calibrated_fifth_volume_fourth_roots,
    ``ProfileEscape.calibrated_volume_stratum_fourth_with_tail_anchors, ``ProfileEscape.volume_stratum_fourth_with_tail_anchors,
    ``ProfileEscape.anchor_sector_cover, ``ProfileEscape.sorted_anchor_volume_sum,
    ``EllipsoidFitting.Graph.HorizontalPins.anchored_word_volume_square,
    ``EllipsoidFitting.Graph.OriginalEstimatesProof.sorted_cover_with_tail_joins,
    ``EllipsoidFitting.Graph.OriginalEstimatesProof.physical_tail_join_unit,
    ``ProfileEscape.live_incidence_bound_with_tail_anchors, ``ProfileEscape.high_fifth_tail_anchors,
    ``ProfileEscape.live_fifth_fifteen_quartet, ``ProfileEscape.calibrated_suffix_cost_sum_of_degree,
    ``criticalWindow_of_four_head_deficits, ``criticalWindow_of_adaptive_marked_deficits,
    ``criticalWindow_of_random_escape_tasks, ``calibrated_escape_of_remaining_head_deficits,
    ``calibrated_escape_of_adaptive_marked_deficits, ``remaining_head_deficits_of_separate,
    ``suffix_task_of_remaining_head_deficits, ``ProfileEscape.above_paidIncidenceCutoff_iff,
    ``ProfileEscape.unpaid_at_deficit_five, ``ProfileEscape.live_fifth_column_inventory,
    ``ProfileEscape.head_dense_fifth_eq_column_sums, ``ProfileEscape.calibrated_fifth_fifteen_fourth_roots,
    ``ProfileEscape.high_fifth_paired_fourier_rows, ``ProfileEscape.high_fifth_wick_factorial,
    ``ProfileEscape.calibrated_escape_of_small_marked_suffix, ``ProfileEscape.suffix_remainder_fourth_eq_marked_wick,
    ``ProfileEscape.calibrated_short_suffix_escape, ``ProfileEscape.calibrated_short_suffix_cost_sum,
    ``ProfileEscape.calibrated_head_sparse_volume_fourth, ``ProfileEscape.sparse_volume_fourth_bound_with_heads,
    ``ProfileEscape.calibrated_volume_stratum_fourth_roots, ``ProfileEscape.calibrated_sixth_volume_fourth,
    ``ProfileEscape.calibrated_sixth_volume_fourth_roots, ``ProfileEscape.live_top_paired_inventory,
    ``ProfileEscape.live_paired_effective_incidences_le, ``EllipsoidFitting.Graph.OriginalEstimatesProof.native_group_has_pin,
    ``ProfileEscape.calibrated_retained_edge_of_pins, ``ProfileEscape.calibrated_positive_random_escape_of_pins,
    ``ProfileEscape.calibrated_quarter_early_escape_of_compulsory_pins,
    ``ProfileEscape.calibrated_quarter_escape_of_late_dense_minimum_from_pinned_cutoff,
    ``criticalWindow_of_dense_suffix_tasks, ``criticalWindow_of_suffix_deficit_tasks,
    ``dense_task_of_separate_strata, ``ProfileEscape.dense_suffix_eq_five,
    ``ProfileEscape.dense_six_wick_inventory, ``ProfileEscape.sparse_volume_fourth_bound,
    ``ProfileEscape.calibrated_sparse_volume_fourth,
    ``ProfileEscape.suffix_task_of_dense, ``ProfileEscape.calibrated_escape_of_suffix_below_threshold,
    ``ProfileEscape.calibrated_volume_fourth_from, ``ProfileEscape.calibrated_escape_of_suffix_bounded_deficits,
    ``ProfileEscape.calibrated_volume_large_fourth, ``ProfileEscape.volume_sorted_geometric_from,
    ``ProfileEscape.suffix_fourth_eq_wick, ``ProfileEscape.calibrated_suffix_cost_sum,
    ``ProfileEscape.volume_wick_stratum_le_sorted, ``ProfileEscape.signed_word_price_of_volume,
    ``ProfileEscape.calibrated_quarter_sparse_minimum_fourth_with_head_moments,
    ``ProfileEscape.calibrated_quarter_escape_of_late_dense_minimum_with_head_moments,
    ``ProfileEscape.calibrated_quarter_early_escape_of_minimum,
    ``ProfileEscape.calibrated_quarter_early_minimum_deficit, ``ProfileEscape.calibrated_higher_deficit_fourth,
    ``ProfileEscape.calibrated_escape_of_minimum_marked,
    ``EllipsoidFitting.Graph.HorizontalPins.native_fourth_filtered_of_strata,
    ``EllipsoidFitting.Graph.HorizontalPins.recovered_placement_mass_bound_by_deficit,
    ``EllipsoidFitting.Graph.HorizontalPins.higher_escape_strata_bound,
    ``EllipsoidFitting.Graph.HorizontalPins.word_cost_power_of_tenth_moment,
    ``ShortCollision.saturated_coordinate_exactly_two, ``ShortCollision.minimum_arc_identity,
    ``ProfileEscape.calibrated_third_cost, ``ProfileEscape.calibrated_third_cost_lower,
    ``ProfileEscape.calibrated_discarded_cost_moments, ``ProfileEscape.calibrated_discarded_mass_inverse_cube,
    ``ProfileEscape.remainder_fourth_eq_marked_wick_sum, ``ProfileEscape.marked_four_copy_mass_le_discarded,
    ``ProfileEscape.marked_wick_fourth_of_profiles, ``ProfileEscape.calibrated_escape_of_marked_moments,
    ``EllipsoidFitting.Graph.HorizontalPins.marked_signed_word_price,
    ``EllipsoidFitting.Graph.HorizontalPins.marked_profile_placement_price,
    ``EllipsoidFitting.Graph.HorizontalPins.sum_marked_choice_factors,
    ``EllipsoidFitting.Graph.HorizontalPins.deficit_two_third_moment_power,
    ``EllipsoidFitting.Graph.HorizontalPins.cubic_deficit_two_placement_mass,
    ``EllipsoidFitting.Graph.HorizontalPins.cubic_early_fourth_bound,
    ``ProfileEscape.calibrated_word_filter_approximation, ``ProfileEscape.calibrated_early_signed_remainder,
    ``ProfileEscape.calibrated_escape_frequency_band_sum, ``ProfileEscape.calibrated_escape_of_frequency_band_remainder,
    ``ProfileEscape.calibrated_truncated_full_escape_at, ``ProfileEscape.calibrated_early_all_tree_escape,
    ``ProfileEscape.calibrated_quarter_early_escape, ``ProfileEscape.calibrated_escape_of_late_band_remainder,
    ``ProfileEscape.calibrated_quarter_escape_of_late_band,
    ``EllipsoidFitting.Graph.HorizontalPins.native_fourth_of_strata,
    ``EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical.native_sector_le_sorted_profiles,
    ``EllipsoidFitting.Graph.HorizontalPins.profile_placement_sum_le_dimension,
    ``EllipsoidFitting.Graph.HorizontalPins.fixed_profile_cost_moment_bound,
    ``EllipsoidFitting.Graph.HorizontalPins.recovered_placement_mass_bound,
    ``EllipsoidFitting.Graph.HorizontalPins.bounded_deficit_placement_mass,
    ``EllipsoidFitting.Graph.HorizontalPins.recovered_native_fourth_bound,
    ``EllipsoidFitting.Graph.HorizontalPins.recovered_tilted_fourth_bound,
    ``ProfileEscape.escape_failure_le_fourth, ``ProfileEscape.recovered_fourth_on_schedule,
    ``ProfileEscape.calibrated_positive_random_escape, ``ProfileEscape.calibrated_escape_random_tail_of_degree,
    ``ProfileEscape.calibrated_backtrack_escape_of_degree, ``ProfileEscape.calibrated_retained_edge_of_degree,
    ``ProfileEscape.calibrated_random_collision_level_rate, ``ProfileEscape.calibrated_discarded_coefficient_mass,
    ``ProfileEscape.calibrated_polynomial_core_escape, ``ProfileEscape.calibrated_truncated_full_escape,
    ``ProfileEscape.calibrated_escape_of_polynomial_remainder, ``Backtrack.unrestricted_backtrack_counterexample,
    ``not_backtrack_correction_near_optimal, ``criticalWindow_of_proved_exponent,
    ``NextExponent.radial_tail_at_seventieth, ``NextExponent.collision_sum_at_seventieth,
    ``NextExponent.direct_mean_with_horizon, ``HorizontalPair.first_random_pair,
    ``HorizontalPair.simultaneous_tail, ``HorizontalPair.retained_column_energy_le,
    ``HorizontalPair.opposite_row_energy, ``FreshDiagonal.mixedConditionalTrace_centered_eq,
    ``FreshDiagonal.mixedTrace_fresh_sum, ``FreshDiagonal.mixedTrace_clipped_one_column,
    ``mixed_collision_trace_moment_of_first_column, ``ChainEnergy.row_alignment_mean_zero,
    ``ChainEnergy.row_alignment_parseval, ``ChainEnergy.deletedSquareCost_le_alignment,
    ``VerticalPolynomial.capped_rank_one_diagonal_trace_moment,
    ``VerticalPolynomial.vertical_estimate_of_offdiag_path, ``VerticalPolynomial.vertical_estimate_of_split_traces, ``RidgeMoment.integral_scaled_even, ``RidgeMoment.integral_scaled_diag_even,
    ``AngularProjection.clippedPath_all_even_moments, ``AngularProjection.angular_projection_rate,
    ``EllipsoidFitting.Graph.RemainingScaffold.seed_collision_response_log_cap_rate, ``SeedIdentity.seed_identity_lift, ``SeedTracefree.seed_tracefree_lift,
    ``near_finite_forcing, ``projected_trial_near_optimal, ``feedback_coefficient_near_optimal,
    ``restoredCollisionResidual_eq, ``vertical_near_optimal_of_restored_collision,
    ``calibrated_first_bias_inverse_dimension, ``calibrated_backtrack_escape,
    ``retained_edge_of_collision_sum, ``firstCollisionPropagator_edge,
    ``laterCollisionSum_square_bound, ``laterCollisionSum_harmonic_bound,
    ``FreshDiagonal.fluctuation_max_subpower, ``FreshDiagonal.mixedTrace_subpower, ``AngularProjection.clippedPath_operator_tail,
    ``calibrated_deleted_source_energy, ``nonlinear_gram_mean, ``dual_nonlinear_upper_of_row_deletions,
    ``VerticalPolynomial.polynomialResidual_poly, ``VerticalPolynomial.vertical_estimate_of_polynomial,
    ``VerticalPolynomial.vertical_estimate_of_clipped_trace,
    ``calibrated_dual_trace_small, ``dual_trace_near_optimal, ``dual_refutation_of_control_and_energies,
    ``ShortCollision.survivor_deficit, ``ShortCollision.trace_moment,
    ``ShortCollision.short_operator_tail, ``ShortCollision.short_escape_tail, ``ShortCollision.first_split,
    ``ShortCollision.short_first_tail, ``ShortCollision.retained_short_energy, ``calibrated_first_random_of_long,
    ``ShortCollision.label_factor_at_order, ``ShortCollision.paid_mass_of_cost_fibers,
    ``CriticalGram.scores_of_collision_energy, ``dual_empirical_energies_of_collision_energy,
    ``collision_energy_of_later_levels, ``collision_energy_of_long_random, ``MixedLeaf.dual_weighted_fresh_leaf_second_moment,
    ``MixedLeaf.mixed_collision_trace_moment_of_leaf_complement,
    ``VerticalPolynomial.mean_angular_difference_at, ``VerticalPolynomial.vertical_estimate_of_identity_line,
    ``VerticalPolynomial.independent_source_projection_second_moment,
    ``VerticalPolynomial.projPerp_deleted_row, ``VerticalPolynomial.angular_pairing_increment,
    ``VerticalPolynomial.frozen_row_angular_drift,
    ``criticalWindow_of_four_tasks, ``collision_energy_of_uniform_operator,
    ``HorizontalTasks.levelTail_of_blocks, ``HorizontalTasks.witness_control,
    ``HorizontalTasks.first_long_good, ``HorizontalTasks.escape_random_good, ``HorizontalTasks.later_good,
    ``VerticalPolynomial.schur_pairing_good_at, ``VerticalPolynomial.vertical_of_tasks,
    ``ShortCollision.trace_eq_signed_terms, ``ShortCollision.trace_sub_unpaid_sums_le,
    ``ShortCollision.first_tail_of_signed_bounds, ``long_collision_frob_eq_two_entries,
    ``dualLongCollisionEnergy_of_entry_tasks,
    ``ShortCollision.paidCostFiberBound, ``ShortCollision.minimum_survivor_address_bound,
    ``ShortCollision.minimumDeficitSum_eq_fibers, ``ShortCollision.minimumDeficitSum_le_of_fiber_budget,
    ``ShortCollision.minimum_wick_count_le, ``ShortCollision.circle_only_wick_count,
    ``ShortCollision.unpaid_cost_gt, ``ShortCollision.trace_sub_residual_le,
    ``ShortCollision.sqrt_log_le_replicatedCostBudget, ``ShortCollision.logarithmic_short_tail,
    ``ShortCollision.marked_trace_moment, ``ShortCollision.marked_operator_tail,
    ``ShortCollision.marked_tail_at_polynomial_levels, ``ShortCollision.calibrated_polynomial_levels,
    ``ShortCollision.marked_base_exceeds_dimension_at_degree,
    ``HorizontalTasks.calibrated_tree_replacement, ``HorizontalTasks.lowLevelTail_of_remaining,
    ``Backtrack.calibrated_centered_backtrack, ``Backtrack.polynomial_level_energy,
    ``Backtrack.calibrated_cubic_backtrack,
    ``HorizontalTasks.calibrated_word_mass, ``HorizontalTasks.calibrated_remainder_cost_tail,
    ``HorizontalTasks.matched_word_cost_le, ``HorizontalTasks.product_sub_matchedForward,
    ``HorizontalTasks.calibrated_matched_remainder, ``HorizontalTasks.matchedRemainder_eq_collision,
    ``HorizontalTasks.nonfresh_word_mean, ``HorizontalTasks.remainingLowCollision_mean,
    ``HorizontalTasks.calibrated_first_remainder_mean_bound, ``HorizontalTasks.matchedRemainder_eq_remaining_initial,
    ``HorizontalTasks.matched_mean_eq_first_bias, ``HorizontalTasks.lowLevelTail_of_centered_matched,
    ``ShortCollision.first_minimum_fiber_eq_allowed_sectors, ``ShortCollision.first_circle_fiber_eq_pattern_count,
    ``Backtrack.calibrated_cost_polynomial_tail, ``Backtrack.calibrated_affine_backtrack_block,
    ``Backtrack.cost_mark_eq_sum_deleted, ``Backtrack.cost_mark_norm_of_forcing, ``Backtrack.ordinary_affine_part_on_escape,
    ``HorizontalPair.calibrated_activation_double, ``HorizontalPair.propagator_double_abs,
    ``ShortCollision.high_arity_sum_linear, ``ShortCollision.calibrated_high_arity_mass_linear,
    ``ShortCollision.calibrated_short_collision_all, ``HorizontalTasks.few_letters_mass,
    ``HorizontalTasks.many_letters_mass, ``HorizontalTasks.centered_sub_contribution,
    ``HorizontalTasks.calibrated_sparse_collision_tail, ``HorizontalTasks.calibrated_frequency_subsector,
    ``HorizontalTasks.calibrated_frequency_remainder, ``HorizontalPair.calibrated_propagated_column_remainder,
    ``HorizontalPair.calibrated_propagated_column_tail, ``FirstFluctuation.calibrated_filtered_backtrack_second,
    ``ShortCollision.calibrated_high_arity_mass_upper, ``RepeatCount.weighted_noIsolated_le,
    ``FirstFluctuation.first_centered_split, ``FirstFluctuation.rootedSquare_twelfth,
    ``FirstFluctuation.calibrated_filtered_twelfth_of_root, ``FirstFluctuation.calibrated_cost_weighted_twelfth_of_root,
    ``FirstFluctuation.calibrated_backtrack_seven_twelfths, ``FirstFluctuation.calibrated_backtrack_three_quarters,
    ``HorizontalTasks.frequencyRemainder_eq_signed,
    ``HorizontalTasks.calibrated_first_nonbacktracking_remainder, ``HorizontalTasks.calibrated_low_residual_error,
    ``HorizontalTasks.lowLevelTail_of_lowResidual,
    ``ShortCollision.word_deficit_diagram_card, ``ShortCollision.linearExcess_mass,
    ``ShortCollision.calibrated_linearExcess_mass, ``ShortCollision.calibrated_dense_trace_error,
    ``ShortCollision.calibrated_first_trace_mask, ``ShortCollision.calibrated_first_nonzero_cost,
    ``ShortCollision.first_nonbacktracking_trace, ``ShortCollision.controlled_diagrams_polynomial,
    ``ShortCollision.calibrated_first_linear_excess, ``ShortCollision.calibrated_first_residual_trace_error,
    ``ShortCollision.first_nonbacktracking_of_signed_trace, ``ShortCollision.lowLevelTail_of_first_trace_and_later,
    ``FirstFluctuation.calibrated_sharedRow_self_pairs, ``FirstFluctuation.twoFiber_orbitPrice_sum_le,
    ``FirstFluctuation.calibrated_first_deep_remainder, ``FirstFluctuation.calibrated_first_cell_remainder,
    ``FirstFluctuation.calibrated_centered_first_remaining, ``FirstFluctuation.cell_contacts_orbit_sum_le_32,
    ``FirstFluctuation.disjoint_weights_orthogonal_repeats, ``FirstFluctuation.cell_exact_contact_energy_32,
    ``FirstFluctuation.calibrated_first_joint_contacts, ``FirstFluctuation.calibrated_first_paid_contacts,
    ``HorizontalTasks.contact_core_disjoint_counts, ``HorizontalTasks.lowLevelTail_of_contact_core_and_later,
    ``FirstFluctuation.single_glue_overlap, ``FirstFluctuation.glue_branch_energies,
    ``FirstFluctuation.remaining_contacts_glue_expansion, ``FirstFluctuation.glue_expansion_entry_energy,
    ``FirstFluctuation.single_glue_source_index, ``FirstFluctuation.contracted_orbit_contribution,
    ``FirstFluctuation.cell_one_row_contact_energy, ``FirstFluctuation.cell_cost_energy_two_rows,
    ``FirstFluctuation.cell_cost_energy_five_columns, ``FirstFluctuation.calibrated_glue_orbit_fraction,
    ``FirstFluctuation.contracted_glue_field_sum, ``FirstFluctuation.remaining_contacts_canonical_expansion,
    ``FirstFluctuation.remaining_contacts_four_fields, ``FirstFluctuation.lowLevelTail_of_four_contact_fields,
    ``FirstFluctuation.glue_contacts_orbit_sum_le, ``FirstFluctuation.glue_quadratic_orbit_sum_le,
    ``FirstFluctuation.canonical_glue_orbit_sum_le, ``FirstFluctuation.glue_root_label_count,
    ``FirstFluctuation.glue_pinned_label_count, ``FirstFluctuation.calibrated_contracted_three_energy_fourth,
    ``FirstFluctuation.calibrated_quadratic_high_tail, ``FirstFluctuation.calibrated_contracted_two_log_remainder,
    ``FirstFluctuation.calibrated_unit_contracted_two, ``FirstFluctuation.homogeneous_sample_moment,
    ``FirstFluctuation.glueIndex_degree, ``FirstFluctuation.lowCost_glue_tail,
    ``FirstFluctuation.calibrated_contracted_log_tail, ``FirstFluctuation.calibrated_quadratic_log_tail,
    ``FirstFluctuation.clean_glue_block_reconstruction, ``FirstFluctuation.single_root_clean_block_average,
    ``FirstFluctuation.glueSector_entry_energy_eq, ``FirstFluctuation.calibrated_contracted_kernel_row_energy,
    ``FirstFluctuation.contracted_root_degree, ``FirstFluctuation.glueRootKernel_energy_tail,
    ``FirstFluctuation.calibrated_root_kernel_uniform_tail_split, ``FirstFluctuation.clean_glue_block_bernstein,
    ``FirstFluctuation.calibrated_glue_cost_clean_block_tail_of_order, ``FirstFluctuation.reconstructed_block_tail,
    ``FirstFluctuation.calibrated_single_root_of_block_tails, ``FirstFluctuation.calibrated_single_root_log_tail_of_order,
    ``FirstFluctuation.calibrated_reduced_contacts, ``FirstFluctuation.final_glue_counts,
    ``FirstFluctuation.calibrated_final_contacts, ``FirstFluctuation.lowLevelTail_of_final_contact_fields,
    ``FirstFluctuation.single_root_cost_range, ``FirstFluctuation.quarter_single_root_cost_witness,
    ``FirstFluctuation.calibrated_final_contacts_of_order, ``FirstFluctuation.lowLevelTail_of_explicit_contact_fields,
    ``FirstFluctuation.glueRootKernel_row_quartic, ``FirstFluctuation.glueRootKernel_row_moment,
    ``FirstFluctuation.clean_row_block_coefficients_eq, ``FirstFluctuation.glueRootKernel_block_max_log,
    ``FirstFluctuation.calibrated_clean_row_block_max_one_cost_energy, ``FirstFluctuation.calibrated_contracted_balanced_kernel_energy,
    ``FirstFluctuation.calibrated_glue_exact_panel_energy, ``FirstFluctuation.hollowGram_energy,
    ``FirstFluctuation.clean_glue_operator_energy, ``FirstFluctuation.calibrated_double_clean_energy,
    ``FirstFluctuation.glue_full_mean_square_projected, ``FirstFluctuation.calibrated_two_row_power_cost_tail,
    ``FirstFluctuation.calibrated_one_row_power_cost_tail, ``FirstFluctuation.calibrated_one_row_polynomial_uniform_tail,
    ``FirstFluctuation.calibrated_two_row_polynomial_tail, ``FirstFluctuation.lowLevelTail_of_polynomial_contact_fields,
    ``FirstFluctuation.calibrated_contracted_two_full_decay, ``FirstFluctuation.calibrated_high_product_glue_tail,
    ``HorizontalTasks.common_good_of_first_and_later, ``HorizontalTasks.calibrated_collision_core_error,
    ``HorizontalTasks.calibrated_later_collision_of_frequency_tail, ``FirstFluctuation.calibrated_first_collision_polynomial_good,
    ``criticalWindow_of_polynomial_contact_tasks, ``FirstFluctuation.clean_glue_bin_reconstruction,
    ``FirstFluctuation.clean_glue_bin_column_mean_square, ``FirstFluctuation.calibrated_root_kernel_band_max,
    ``FirstFluctuation.panel_net_at_width, ``FirstFluctuation.calibrated_one_row_band_energy,
    ``FirstFluctuation.one_row_full_energy_of_bands, ``FirstFluctuation.calibrated_one_row_full_energy,
    ``FirstFluctuation.calibrated_full_one_row_good, ``FirstFluctuation.calibrated_disjoint_secondary_bin_energy,
    ``FirstFluctuation.calibrated_first_disjoint_single_good, ``FirstFluctuation.calibrated_first_residual_contacts,
    ``criticalWindow_of_residual_contact_tasks, ``FirstFluctuation.calibrated_paid_full_contact_good,
    ``FirstFluctuation.occupied_leading_orbit_fiber]
  for name in checked do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on disallowed axiom {ax}"
  logInfo m!"The certificate-to-window implication and {checked.length - 1} proved estimates use only standard axioms."
  for ax in ← collectAxioms assembled do
    unless allowed.contains ax || ax == ``sorryAx do
      throwError "{assembled} depends on disallowed axiom {ax}"
  let full ← directlyAdmitted env assembled
  let lower ← directlyAdmitted env ``primal_construction
  let upper ← directlyAdmitted env ``dual_refutation_near_optimal
  let energyRoute ← directlyAdmitted env ``criticalWindow_of_long_random_energy
  unless energyRoute.all lower.contains && lower.all energyRoute.contains do
    throwError "The upper collision-energy route should depend only on the shared construction estimates."
  logInfo m!"The conditional collision-energy route reaches the {energyRoute.size} shared construction admissions."
  unless full.all (fun n => lower.contains n || upper.contains n) &&
      lower.all full.contains && upper.all full.contains do
    throwError "The two calibrated certificates do not account for the full endpoint dependency list."
  if full.isEmpty && (← collectAxioms assembled).contains ``sorryAx then
    throwError "The assembled theorem depends on sorryAx, but no direct occurrence was found."
  logInfo m!"{assembled} reaches {full.size} directly admitted declarations. The fitting direction reaches {lower.size} and the refutation direction reaches {upper.size}."
  for name in full do
    let side := if lower.contains name then
      (if upper.contains name then "both" else "fitting") else "refutation"
    logInfo m!"  [{side}] {(privateToUserName? name).getD name}"
