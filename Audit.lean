import ATI.Models

-- The pre-reconstruction controller and root-only closure are outside this build.
#check_failure ATI.T19Interface
#check_failure ATI.Dominance.Frame
#check_failure ATI.FiniteClosure.successful_root_history_closure

#print axioms ATI.Calling.supported_has_finite_root_chain
#print axioms ATI.Calling.rootless_configuration_has_no_support
#print axioms ATI.Calling.closed_gate_deactivates
#print axioms ATI.Calling.failed_target_keeps_authorized_status
#print axioms ATI.Coverage.complete_cover_preserves_history
#print axioms ATI.Coverage.complete_cover_preserves_total
#print axioms ATI.Interaction.overlap_symmetric
#print axioms ATI.Interaction.actual_endpoints_do_not_overlap
#print axioms ATI.Interaction.relational_level_implies_ontic_level
#print axioms ATI.Interaction.constructible_nonmanifesting_system_is_ontic
#print axioms ATI.Interaction.inconstructible_level_is_excluded
#print axioms ATI.Interaction.interacts_symmetric
#print axioms ATI.Interaction.no_self_interaction
#print axioms ATI.Interaction.nested_wholes_do_not_interact
#print axioms ATI.Interaction.actual_event_has_relational_endpoint
#print axioms ATI.Interaction.endpoint_interaction_implies_ExR
#print axioms ATI.Interaction.internal_interaction_implies_ExR
#print axioms ATI.Interaction.event_composite_has_ExR
#print axioms ATI.Interaction.event_composite_contains_distinct_parts
#print axioms ATI.Interaction.relational_implies_ontic
#print axioms ATI.Magnitude.le_refl
#print axioms ATI.Magnitude.le_trans
#print axioms ATI.Magnitude.le_antisymm
#print axioms ATI.Magnitude.grows_by_positive
#print axioms ATI.Magnitude.total_append
#print axioms ATI.Magnitude.total_flatten
#print axioms ATI.Magnitude.total_perm
#print axioms ATI.Magnitude.total_map
#print axioms ATI.Magnitude.cumulative_eq_history_total
#print axioms ATI.Magnitude.cumulative_step
#print axioms ATI.Magnitude.cumulative_strict
#print axioms ATI.Magnitude.cumulative_monotone
#print axioms ATI.Magnitude.history_values_comparable
#print axioms ATI.Magnitude.cumulative_injective
#print axioms ATI.Magnitude.cumulative_strict_until
#print axioms ATI.Magnitude.finite_terminal_dominates
#print axioms ATI.Magnitude.cumulative_order_iff_index_order
#print axioms ATI.Magnitude.terminal_dominates_prefix
#print axioms ATI.Models.positive_magnitudes_need_not_be_globally_comparable
#print axioms ATI.Models.chain_is_comparable_in_non_total_carrier
#print axioms ATI.Models.different_histories_same_total
#print axioms ATI.Models.failed_purpose_does_not_erase_seven_units
#print axioms ATI.Models.successful_history_counts_seven_units
#print axioms ATI.Models.overlapping_cover_counts_events_once
#print axioms ATI.Models.failed_instrumental_target_still_supported
#print axioms ATI.Models.inactive_gate_has_no_local_authority
#print axioms ATI.Models.rootless_cycle_has_no_supported_purpose
#print axioms ATI.Models.false_target_never_reached
#print axioms ATI.Models.impossible_idp_with_nonzero_physical_history
#print axioms ATI.Models.ontic_does_not_force_relational
#print axioms ATI.Quantity.failure_zero
#print axioms ATI.Quantity.success_full_history
#print axioms ATI.Quantity.accounting_unique
#print axioms ATI.Quantity.failed_with_positive_history
#print axioms ATI.Quantity.successful_prefix_strict
#print axioms ATI.Quantity.failed_prefix_always_zero
#print axioms ATI.Quantity.successful_finite_window_strict
#print axioms ATI.Quantity.successful_accounting_partition
#print axioms ATI.TargetHistory.impossible_iff_not_possible
#print axioms ATI.TargetHistory.achieved_is_possible
#print axioms ATI.TargetHistory.actual_target_is_achieved
#print axioms ATI.TargetHistory.classification_exhaustive
#print axioms ATI.TargetHistory.impossible_excludes_achieved
#print axioms ATI.TargetHistory.impossible_excludes_unachieved
#print axioms ATI.TargetHistory.achieved_excludes_unachieved
#print axioms ATI.TargetHistory.possible_outcome
#print axioms ATI.TargetHistory.impossible_outcome
#print axioms ATI.TargetHistory.impossible_quantity_zero
#print axioms ATI.TargetHistory.possible_quantity_full
