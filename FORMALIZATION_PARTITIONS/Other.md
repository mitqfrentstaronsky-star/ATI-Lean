# 其他

126 条现行定理。结构字段列出接口条件，定理签名列出其显式输入。定义给出建模含义。


## ATI.Calling

直接导入：ATI.Quantity

- structure [Frame](../ATI/Calling.lean#L12)
- def [Active](../ATI/Calling.lean#L20)
- inductive [Supported](../ATI/Calling.lean#L23)
- inductive [Chain](../ATI/Calling.lean#L28)
- theorem [supported_has_finite_root_chain](../ATI/Calling.lean#L33)
- theorem [rootless_configuration_has_no_support](../ATI/Calling.lean#L42)
- theorem [closed_gate_deactivates](../ATI/Calling.lean#L49)
- theorem [failed_target_keeps_authorized_status](../ATI/Calling.lean#L56)

## ATI.Coverage

直接导入：ATI.Magnitude

- def [covered](../ATI/Coverage.lean#L13)
- def [coveredHistory](../ATI/Coverage.lean#L16)
- theorem [complete_cover_preserves_history](../ATI/Coverage.lean#L21)
- theorem [complete_cover_preserves_total](../ATI/Coverage.lean#L36)

## ATI.Dominance

直接导入：ATI.Purpose

- structure [Frame](../ATI/Dominance.lean#L18)
- def [Faithful](../ATI/Dominance.lean#L29)
- def [Purpose](../ATI/Dominance.lean#L32)
- def [Root](../ATI/Dominance.lean#L36)
- def [Incompatible](../ATI/Dominance.lean#L40)
- def [signature](../ATI/Dominance.lean#L43)
- theorem [purpose_requires_faithful_selection](../ATI/Dominance.lean#L50)
- theorem [incompatible_fidelity_impossible](../ATI/Dominance.lean#L54)
- theorem [constitutiveLaws](../ATI/Dominance.lean#L64)
- theorem [no_selection_no_purpose](../ATI/Dominance.lean#L71)
- theorem [missing_model_excludes_purpose](../ATI/Dominance.lean#L79)
- theorem [missing_evaluation_excludes_purpose](../ATI/Dominance.lean#L84)
- theorem [missing_direction_excludes_purpose](../ATI/Dominance.lean#L89)
- theorem [selected_unfaithful_excludes_purpose](../ATI/Dominance.lean#L94)
- theorem [incompatible_roots_excluded](../ATI/Dominance.lean#L103)

## ATI.FiniteClosure

直接导入：ATI.RootCoverage

- def [historyPrefix](../ATI/FiniteClosure.lean#L13)
- theorem [prefix_total](../ATI/FiniteClosure.lean#L15)
- theorem [successful_root_history_closure](../ATI/FiniteClosure.lean#L23)

## ATI.Interaction

直接导入：Init

- structure [Frame](../ATI/Interaction.lean#L13)
- def [Overlap](../ATI/Interaction.lean#L29)
- theorem [overlap_symmetric](../ATI/Interaction.lean#L33)
- theorem [actual_endpoints_do_not_overlap](../ATI/Interaction.lean#L47)
- def [Interacts](../ATI/Interaction.lean#L56)
- def [InHistory](../ATI/Interaction.lean#L61)
- def [HasEndpointInteraction](../ATI/Interaction.lean#L67)
- def [ExR](../ATI/Interaction.lean#L72)
- def [ExO](../ATI/Interaction.lean#L76)
- def [ConstructiblePosit](../ATI/Interaction.lean#L82)
- def [InconstructibleCandidate](../ATI/Interaction.lean#L83)
- structure [ThreeLevelExistence](../ATI/Interaction.lean#L85)
- def [OnticLevel](../ATI/Interaction.lean#L93)
- def [RelationalLevel](../ATI/Interaction.lean#L95)
- def [ConstructibleLevel](../ATI/Interaction.lean#L98)
- def [InconstructibleLevel](../ATI/Interaction.lean#L102)
- theorem [relational_level_implies_ontic_level](../ATI/Interaction.lean#L106)
- theorem [constructible_nonmanifesting_system_is_ontic](../ATI/Interaction.lean#L112)
- theorem [inconstructible_level_is_excluded](../ATI/Interaction.lean#L120)
- theorem [interacts_symmetric](../ATI/Interaction.lean#L126)
- theorem [no_self_interaction](../ATI/Interaction.lean#L131)
- theorem [nested_wholes_do_not_interact](../ATI/Interaction.lean#L139)
- theorem [actual_event_has_relational_endpoint](../ATI/Interaction.lean#L153)
- theorem [endpoint_interaction_implies_ExR](../ATI/Interaction.lean#L158)
- theorem [internal_interaction_implies_ExR](../ATI/Interaction.lean#L165)
- theorem [event_composite_has_ExR](../ATI/Interaction.lean#L171)
- theorem [event_composite_contains_distinct_parts](../ATI/Interaction.lean#L176)
- theorem [relational_implies_ontic](../ATI/Interaction.lean#L185)

## ATI.Magnitude

直接导入：Init

- structure [Carrier](../ATI/Magnitude.lean#L11)
- def [LE](../ATI/Magnitude.lean#L25)
- theorem [le_refl](../ATI/Magnitude.lean#L27)
- theorem [le_trans](../ATI/Magnitude.lean#L29)
- theorem [le_antisymm](../ATI/Magnitude.lean#L38)
- theorem [grows_by_positive](../ATI/Magnitude.lean#L47)
- def [total](../ATI/Magnitude.lean#L53)
- theorem [total_append](../ATI/Magnitude.lean#L57)
- theorem [total_flatten](../ATI/Magnitude.lean#L67)
- theorem [total_perm](../ATI/Magnitude.lean#L77)
- theorem [total_map](../ATI/Magnitude.lean#L88)
- def [cumulative](../ATI/Magnitude.lean#L96)
- theorem [cumulative_eq_history_total](../ATI/Magnitude.lean#L100)
- theorem [cumulative_step](../ATI/Magnitude.lean#L110)
- theorem [cumulative_strict](../ATI/Magnitude.lean#L115)
- theorem [cumulative_monotone](../ATI/Magnitude.lean#L126)
- theorem [history_values_comparable](../ATI/Magnitude.lean#L134)
- theorem [cumulative_injective](../ATI/Magnitude.lean#L142)
- theorem [cumulative_strict_until](../ATI/Magnitude.lean#L159)
- theorem [finite_terminal_dominates](../ATI/Magnitude.lean#L173)
- theorem [cumulative_order_iff_index_order](../ATI/Magnitude.lean#L182)
- theorem [terminal_dominates_prefix](../ATI/Magnitude.lean#L196)

## ATI.Models

直接导入：ATI.Dominance, ATI.Reflection, ATI.Calling, ATI.Coverage, ATI.TargetHistory, ATI.Interaction, ATI.FiniteClosure

- def [natCarrier](../ATI/Models.lean#L15)
- def [pairCarrier](../ATI/Models.lean#L28)
- theorem [positive_magnitudes_need_not_be_globally_comparable](../ATI/Models.lean#L42)
- theorem [chain_is_comparable_in_non_total_carrier](../ATI/Models.lean#L52)
- theorem [different_histories_same_total](../ATI/Models.lean#L62)
- theorem [failed_purpose_does_not_erase_seven_units](../ATI/Models.lean#L67)
- theorem [successful_history_counts_seven_units](../ATI/Models.lean#L71)
- theorem [overlapping_cover_counts_events_once](../ATI/Models.lean#L75)
- inductive [ControlState](../ATI/Models.lean#L79)
- def [controller](../ATI/Models.lean#L85)
- def [executed](../ATI/Models.lean#L97)
- theorem [effective_root_witness](../ATI/Models.lean#L99)
- theorem [representation_with_no_selection_is_not_purpose](../ATI/Models.lean#L102)
- theorem [external_block_does_not_erase_formed_purpose](../ATI/Models.lean#L107)
- theorem [controller_conflict](../ATI/Models.lean#L116)
- theorem [conflicting_controller_root_is_not_effective](../ATI/Models.lean#L121)
- def [controllerT19](../ATI/Models.lean#L128)
- theorem [refined_interface_excludes_rival](../ATI/Models.lean#L133)
- def [calling](../ATI/Models.lean#L138)
- theorem [failed_instrumental_target_still_supported](../ATI/Models.lean#L144)
- theorem [inactive_gate_has_no_local_authority](../ATI/Models.lean#L150)
- def [rootlessCycle](../ATI/Models.lean#L155)
- theorem [rootless_cycle_has_no_supported_purpose](../ATI/Models.lean#L161)
- def [realizedHistory](../ATI/Models.lean#L170)
- theorem [false_target_never_reached](../ATI/Models.lean#L174)
- theorem [impossible_idp_with_nonzero_physical_history](../ATI/Models.lean#L178)
- def [eventless](../ATI/Models.lean#L188)
- theorem [ontic_does_not_force_relational](../ATI/Models.lean#L201)
- theorem [finite_closure_example](../ATI/Models.lean#L209)

## ATI.Purpose

直接导入：无显式导入

- structure [PurposeSignature](../ATI/Purpose.lean#L11)
- structure [ConstitutiveLaws](../ATI/Purpose.lean#L19)
- theorem [no_purpose_without_fidelity](../ATI/Purpose.lean#L32)
- theorem [represented_without_fidelity_is_not_purpose](../ATI/Purpose.lean#L37)
- theorem [incompatible_purposes_cannot_cohold](../ATI/Purpose.lean#L41)
- theorem [incompatible_roots_cannot_cohold](../ATI/Purpose.lean#L48)
- theorem [root_excludes_incompatible_root](../ATI/Purpose.lean#L54)
- def [PurposeBearing](../ATI/Purpose.lean#L60)
- theorem [no_fidelity_means_no_purpose_bearing](../ATI/Purpose.lean#L62)

## ATI.Quantity

直接导入：ATI.Magnitude

- inductive [Outcome](../ATI/Quantity.lean#L13)
- def [attributed](../ATI/Quantity.lean#L20)
- def [Q](../ATI/Quantity.lean#L25)
- theorem [failure_zero](../ATI/Quantity.lean#L28)
- theorem [success_full_history](../ATI/Quantity.lean#L31)
- theorem [accounting_unique](../ATI/Quantity.lean#L35)
- theorem [failed_with_positive_history](../ATI/Quantity.lean#L43)
- def [prefixQ](../ATI/Quantity.lean#L48)
- theorem [successful_prefix_strict](../ATI/Quantity.lean#L52)
- theorem [failed_prefix_always_zero](../ATI/Quantity.lean#L57)
- theorem [successful_finite_window_strict](../ATI/Quantity.lean#L60)
- theorem [successful_accounting_partition](../ATI/Quantity.lean#L66)

## ATI.Reconstruction.GoalProgress

直接导入：ATI.Reconstruction.TerminalDecision, ATI.PaperI.FiniteMeasure

- structure [Representation](../ATI/Reconstruction/GoalProgress.lean#L16)
- def [full](../ATI/Reconstruction/GoalProgress.lean#L33)
- theorem [target_iff_full](../ATI/Reconstruction/GoalProgress.lean#L35)
- theorem [unfinished_is_strictly_below_full](../ATI/Reconstruction/GoalProgress.lean#L47)
- theorem [goal_obligation_is_full_progress_obligation](../ATI/Reconstruction/GoalProgress.lean#L64)
- theorem [completed_results_have_same_magnitude](../ATI/Reconstruction/GoalProgress.lean#L72)
- theorem [different_successful_magnitudes_block_representation](../ATI/Reconstruction/GoalProgress.lean#L76)
- def [MaximalRepresented](../ATI/Reconstruction/GoalProgress.lean#L82)
- theorem [target_iff_maximal_represented](../ATI/Reconstruction/GoalProgress.lean#L89)
- theorem [terminal_goal_direction_yields_maximality](../ATI/Reconstruction/GoalProgress.lean#L113)

## ATI.Reconstruction.MinimalArgmax

直接导入：ATI.Reconstruction.GoalProgress, ATI.Reconstruction.Models

- def [Maximal](../ATI/Reconstruction/MinimalArgmax.lean#L9)
- structure [Conditions](../ATI/Reconstruction/MinimalArgmax.lean#L14)
- theorem [target_iff_maximal](../ATI/Reconstruction/MinimalArgmax.lean#L21)
- theorem [conditions_iff_equivalence](../ATI/Reconstruction/MinimalArgmax.lean#L43)
- theorem [conditions_from_representation](../ATI/Reconstruction/MinimalArgmax.lean#L71)
- theorem [calibrated_target_iff_maximal](../ATI/Reconstruction/MinimalArgmax.lean#L87)
- theorem [selected_is_maximal](../ATI/Reconstruction/MinimalArgmax.lean#L102)
- theorem [lower_than_complete_is_incomplete](../ATI/Reconstruction/MinimalArgmax.lean#L111)
- def [candidates](../ATI/Reconstruction/MinimalArgmax.lean#L122)
- def [unequal](../ATI/Reconstruction/MinimalArgmax.lean#L123)
- theorem [no_complete_candidate](../ATI/Reconstruction/MinimalArgmax.lean#L125)
- theorem [unequal_successes](../ATI/Reconstruction/MinimalArgmax.lean#L134)
- theorem [failure_ties_success](../ATI/Reconstruction/MinimalArgmax.lean#L144)

## ATI.Reconstruction.NumericClosure

直接导入：无显式导入

- structure [Closure](../ATI/Reconstruction/NumericClosure.lean#L11)
- def [Target](../ATI/Reconstruction/NumericClosure.lean#L18)
- def [Argmax](../ATI/Reconstruction/NumericClosure.lean#L21)
- theorem [target_iff_argmax](../ATI/Reconstruction/NumericClosure.lean#L24)
- theorem [different_valid_realizations_can_share_target](../ATI/Reconstruction/NumericClosure.lean#L40)
- theorem [lower_valid_realization_is_incomplete](../ATI/Reconstruction/NumericClosure.lean#L48)

## ATI.Reconstruction.UniqueClosure

直接导入：ATI.Reconstruction.GoalProgress

- structure [ClosureIdentity](../ATI/Reconstruction/UniqueClosure.lean#L13)
- def [SameClosure](../ATI/Reconstruction/UniqueClosure.lean#L16)
- theorem [same_closure_has_same_target](../ATI/Reconstruction/UniqueClosure.lean#L24)

## ATI.Reconstruction.WeightNormalization

直接导入：ATI.Reconstruction.FullInformationAudit

- structure [Fraction](../ATI/Reconstruction/WeightNormalization.lean#L6)
- def [LE](../ATI/Reconstruction/WeightNormalization.lean#L11)
- def [normalize](../ATI/Reconstruction/WeightNormalization.lean#L14)
- theorem [normalization_preserves_and_reflects_order](../ATI/Reconstruction/WeightNormalization.lean#L17)
- def [FractionArgmax](../ATI/Reconstruction/WeightNormalization.lean#L24)
- theorem [normalization_preserves_argmax](../ATI/Reconstruction/WeightNormalization.lean#L27)
- theorem [normalization_preserves_ratio](../ATI/Reconstruction/WeightNormalization.lean#L39)
- theorem [zero_total_cannot_be_normalized](../ATI/Reconstruction/WeightNormalization.lean#L49)

## ATI.Reflection

直接导入：ATI.Purpose

- structure [T19Interface](../ATI/Reflection.lean#L12)
- theorem [eligible_excludes_incompatible_root](../ATI/Reflection.lean#L24)
- theorem [no_conflicting_root_configuration](../ATI/Reflection.lean#L29)
- theorem [eligible_has_effective_star](../ATI/Reflection.lean#L36)
- inductive [Reach](../ATI/Reflection.lean#L44)
- theorem [eligible_preserved_on_reach](../ATI/Reflection.lean#L55)
- theorem [star_preserved_on_reach](../ATI/Reflection.lean#L62)
- theorem [star_absence_excludes_eligibility](../ATI/Reflection.lean#L68)

## ATI.RootCoverage

直接导入：ATI.Calling, ATI.Coverage

- theorem [governed_event_reaches_root](../ATI/RootCoverage.lean#L16)
- theorem [successful_roots_cover](../ATI/RootCoverage.lean#L27)
- theorem [root_cover_preserves_total](../ATI/RootCoverage.lean#L44)

## ATI.TargetHistory

直接导入：ATI.Quantity

- structure [Frame](../ATI/TargetHistory.lean#L12)
- def [Possible](../ATI/TargetHistory.lean#L18)
- abbrev [FactuallyEventuallyAchieved](../ATI/TargetHistory.lean#L26)
- def [Impossible](../ATI/TargetHistory.lean#L29)
- def [Achieved](../ATI/TargetHistory.lean#L32)
- def [Unachieved](../ATI/TargetHistory.lean#L35)
- theorem [impossible_iff_not_possible](../ATI/TargetHistory.lean#L38)
- theorem [achieved_is_possible](../ATI/TargetHistory.lean#L48)
- theorem [actual_target_is_achieved](../ATI/TargetHistory.lean#L51)
- theorem [classification_exhaustive](../ATI/TargetHistory.lean#L54)
- theorem [impossible_excludes_achieved](../ATI/TargetHistory.lean#L63)
- theorem [impossible_excludes_unachieved](../ATI/TargetHistory.lean#L68)
- theorem [achieved_excludes_unachieved](../ATI/TargetHistory.lean#L73)
- def [outcome](../ATI/TargetHistory.lean#L78)
- theorem [possible_outcome](../ATI/TargetHistory.lean#L82)
- theorem [impossible_outcome](../ATI/TargetHistory.lean#L87)
- def [Q](../ATI/TargetHistory.lean#L92)
- theorem [impossible_quantity_zero](../ATI/TargetHistory.lean#L96)
- theorem [possible_quantity_full](../ATI/TargetHistory.lean#L103)
