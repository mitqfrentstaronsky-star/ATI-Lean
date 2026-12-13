# Paper II 事实与非前瞻规范

248 条现行定理。结构字段列出接口条件，定理签名列出其显式输入。定义给出建模含义。


## ATI.Reconstruction.Achievement

直接导入：ATI.Reconstruction.D16

- structure [Span](../ATI/Reconstruction/Achievement.lean#L18)
- def [Realized](../ATI/Reconstruction/Achievement.lean#L22)
- theorem [realized_implies_possible](../ATI/Reconstruction/Achievement.lean#L26)
- theorem [realization_preserved_by_history_extension](../ATI/Reconstruction/Achievement.lean#L32)
- def [RootAchievementNorm](../ATI/Reconstruction/Achievement.lean#L42)
- def [JointRealization](../ATI/Reconstruction/Achievement.lean#L46)
- theorem [joint_realization_iff_separate_witnesses](../ATI/Reconstruction/Achievement.lean#L50)
- theorem [joint_realization_cons](../ATI/Reconstruction/Achievement.lean#L57)
- theorem [finite_joint_of_individual_obligations](../ATI/Reconstruction/Achievement.lean#L71)
- theorem [roots_require_joint_realization](../ATI/Reconstruction/Achievement.lean#L95)

## ATI.Reconstruction.AchievementModels

直接导入：ATI.Reconstruction.Achievement

- inductive [Stage](../ATI/Reconstruction/AchievementModels.lean#L10)
- def [history](../ATI/Reconstruction/AchievementModels.lean#L13)
- def [span](../ATI/Reconstruction/AchievementModels.lean#L17)
- def [agent](../ATI/Reconstruction/AchievementModels.lean#L24)
- def [norms](../ATI/Reconstruction/AchievementModels.lean#L36)
- theorem [conjunction_rule_holds](../ATI/Reconstruction/AchievementModels.lean#L39)
- theorem [root_achievement_norm](../ATI/Reconstruction/AchievementModels.lean#L42)
- theorem [initially_current_root](../ATI/Reconstruction/AchievementModels.lean#L45)
- theorem [completed_goals_are_past](../ATI/Reconstruction/AchievementModels.lean#L49)
- theorem [joint_obligation_does_not_assert_current_success](../ATI/Reconstruction/AchievementModels.lean#L53)
- theorem [joint_success_does_not_require_simultaneous_targets](../ATI/Reconstruction/AchievementModels.lean#L64)
- theorem [achievement_norms_do_not_require_false](../ATI/Reconstruction/AchievementModels.lean#L75)

## ATI.Reconstruction.ClosureDichotomy

直接导入：ATI.Reconstruction.DirectGeneration

- theorem [not_all_iff_missing](../ATI/Reconstruction/ClosureDichotomy.lean#L14)
- theorem [selected_amount_incomplete_iff](../ATI/Reconstruction/ClosureDichotomy.lean#L28)
- theorem [selected_roots_complete_at_terminal](../ATI/Reconstruction/ClosureDichotomy.lean#L47)
- theorem [terminal_failure_has_impossible_root](../ATI/Reconstruction/ClosureDichotomy.lean#L61)
- def [OriginalJoint](../ATI/Reconstruction/ClosureDichotomy.lean#L81)
- theorem [possible_original_closure_is_amount](../ATI/Reconstruction/ClosureDichotomy.lean#L87)
- theorem [original_closure_dichotomy](../ATI/Reconstruction/ClosureDichotomy.lean#L110)
- theorem [o0_regime_has_unique_closure_content](../ATI/Reconstruction/ClosureDichotomy.lean#L132)

## ATI.Reconstruction.ContentConvergence

直接导入：ATI.Reconstruction.FixedPoint

- def [CurrentJoint](../ATI/Reconstruction/ContentConvergence.lean#L14)
- theorem [completed_stage_content](../ATI/Reconstruction/ContentConvergence.lean#L21)
- theorem [content_stable_after_first_revision](../ATI/Reconstruction/ContentConvergence.lean#L52)
- theorem [finite_run_content_stable](../ATI/Reconstruction/ContentConvergence.lean#L80)

## ATI.Reconstruction.ContentReflection

直接导入：ATI.Reconstruction.HistoricalClosure

- structure [Reflection](../ATI/Reconstruction/ContentReflection.lean#L16)
- def [Ready](../ATI/Reconstruction/ContentReflection.lean#L21)
- def [Completed](../ATI/Reconstruction/ContentReflection.lean#L27)
- theorem [completed_adoption_activates_target_purpose](../ATI/Reconstruction/ContentReflection.lean#L31)
- theorem [historical_closure_adopted_as_purpose](../ATI/Reconstruction/ContentReflection.lean#L41)

## ATI.Reconstruction.D16

直接导入：ATI.Reconstruction.Facts, ATI.Reconstruction.Normative

- def [RootConformance](../ATI/Reconstruction/D16.lean#L19)
- def [RootPossibilityNorm](../ATI/Reconstruction/D16.lean#L23)
- def [NoImpossibleRoot](../ATI/Reconstruction/D16.lean#L26)
- theorem [conformance_iff_no_impossible_root](../ATI/Reconstruction/D16.lean#L29)
- theorem [root_norm_iff_ought_no_impossible_root](../ATI/Reconstruction/D16.lean#L38)
- def [Pursuit](../ATI/Reconstruction/D16.lean#L44)
- def [ShouldPursue](../ATI/Reconstruction/D16.lean#L47)
- structure [Reflection](../ATI/Reconstruction/D16.lean#L50)
- def [Ready](../ATI/Reconstruction/D16.lean#L54)
- def [GenerationCapacity](../ATI/Reconstruction/D16.lean#L59)
- def [CompletedReflection](../ATI/Reconstruction/D16.lean#L64)
- theorem [completed_reflection_has_capacity](../ATI/Reconstruction/D16.lean#L68)
- theorem [completed_reflection_operationalizes_norm](../ATI/Reconstruction/D16.lean#L74)
- theorem [absent_ready_purpose_excludes_completed_fixed_point](../ATI/Reconstruction/D16.lean#L80)
- theorem [operative_independent_is_root](../ATI/Reconstruction/D16.lean#L88)
- theorem [completed_independent_purpose_excludes_conflicting_root](../ATI/Reconstruction/D16.lean#L92)
- structure [ClausesAt](../ATI/Reconstruction/D16.lean#L102)
- def [ClausesOn](../ATI/Reconstruction/D16.lean#L112)

## ATI.Reconstruction.D16WindowCoverage

直接导入：ATI.Reconstruction.HistoricalClosure, ATI.Reconstruction.D16, ATI.Reconstruction.WindowCoverage

- theorem [d16_time_coverage](../ATI/Reconstruction/D16WindowCoverage.lean#L11)
- def [HorizonEvents](../ATI/Reconstruction/D16WindowCoverage.lean#L32)
- theorem [d16_event_coverage](../ATI/Reconstruction/D16WindowCoverage.lean#L38)
- theorem [horizon_record_eq_covered](../ATI/Reconstruction/D16WindowCoverage.lean#L53)

## ATI.Reconstruction.DirectGeneration

直接导入：ATI.Reconstruction.T19

- def [Rule](../ATI/Reconstruction/DirectGeneration.lean#L15)
- theorem [t19_enters_directly](../ATI/Reconstruction/DirectGeneration.lean#L19)
- theorem [joint_iff_amount](../ATI/Reconstruction/DirectGeneration.lean#L38)
- theorem [singleton_self_root_possible](../ATI/Reconstruction/DirectGeneration.lean#L61)
- theorem [singleton_bootstrap](../ATI/Reconstruction/DirectGeneration.lean#L84)
- theorem [same_closure_unique_content](../ATI/Reconstruction/DirectGeneration.lean#L125)

## ATI.Reconstruction.Facts

直接导入：ATI.TargetHistory

- structure [Frame](../ATI/Reconstruction/Facts.lean#L13)
- def [Possible](../ATI/Reconstruction/Facts.lean#L30)
- def [Impossible](../ATI/Reconstruction/Facts.lean#L33)
- theorem [possible_has_target_occurrence](../ATI/Reconstruction/Facts.lean#L35)
- def [PurposeBearing](../ATI/Reconstruction/Facts.lean#L40)
- theorem [root_is_operative](../ATI/Reconstruction/Facts.lean#L43)
- theorem [incompatible_roots_excluded](../ATI/Reconstruction/Facts.lean#L46)

## ATI.Reconstruction.FactualPurposeQuantity

直接导入：ATI.Reconstruction.PurposeLifecycle

- structure [Realization](../ATI/Reconstruction/FactualPurposeQuantity.lean#L18)
- def [x](../ATI/Reconstruction/FactualPurposeQuantity.lean#L27)
- def [Q](../ATI/Reconstruction/FactualPurposeQuantity.lean#L32)
- theorem [impossible_has_zero_quantity](../ATI/Reconstruction/FactualPurposeQuantity.lean#L39)
- theorem [realization_is_possible](../ATI/Reconstruction/FactualPurposeQuantity.lean#L48)
- theorem [possible_indicator_one](../ATI/Reconstruction/FactualPurposeQuantity.lean#L51)
- def [realizedMeaning](../ATI/Reconstruction/FactualPurposeQuantity.lean#L54)
- theorem [quantity_formula](../ATI/Reconstruction/FactualPurposeQuantity.lean#L57)
- theorem [achieved_quantity_fixed](../ATI/Reconstruction/FactualPurposeQuantity.lean#L63)
- theorem [unachieved_quantity_strictly_lower](../ATI/Reconstruction/FactualPurposeQuantity.lean#L71)
- def [Peak](../ATI/Reconstruction/FactualPurposeQuantity.lean#L83)
- theorem [realized_meaning_is_peak](../ATI/Reconstruction/FactualPurposeQuantity.lean#L88)
- theorem [peak_unique](../ATI/Reconstruction/FactualPurposeQuantity.lean#L97)
- theorem [quantity_at_peak_iff_achieved](../ATI/Reconstruction/FactualPurposeQuantity.lean#L109)

## ATI.Reconstruction.FiniteClosureContent

直接导入：ATI.Reconstruction.HistoricalRoots

- structure [Frame](../ATI/Reconstruction/FiniteClosureContent.lean#L20)
- def [achievementSpan](../ATI/Reconstruction/FiniteClosureContent.lean#L38)
- def [AllAchieved](../ATI/Reconstruction/FiniteClosureContent.lean#L42)
- def [UniverseWindow](../ATI/Reconstruction/FiniteClosureContent.lean#L45)
- def [present](../ATI/Reconstruction/FiniteClosureContent.lean#L49)
- theorem [present_iff](../ATI/Reconstruction/FiniteClosureContent.lean#L53)
- theorem [achieved_iff_endpoint_reached](../ATI/Reconstruction/FiniteClosureContent.lean#L58)
- theorem [all_achieved_iff_window_present](../ATI/Reconstruction/FiniteClosureContent.lean#L70)
- def [FullAmountReached](../ATI/Reconstruction/FiniteClosureContent.lean#L86)
- theorem [all_achieved_iff_full_amount](../ATI/Reconstruction/FiniteClosureContent.lean#L94)
- theorem [finite_root_obligations_require_full_amount](../ATI/Reconstruction/FiniteClosureContent.lean#L114)

## ATI.Reconstruction.FiniteClosureModels

直接导入：ATI.Reconstruction.FiniteClosureContent, ATI.Reconstruction.Models

- inductive [Event](../ATI/Reconstruction/FiniteClosureModels.lean#L8)
- def [endpoint](../ATI/Reconstruction/FiniteClosureModels.lean#L12)
- def [frame](../ATI/Reconstruction/FiniteClosureModels.lean#L14)
- theorem [all_events_in_selected_window](../ATI/Reconstruction/FiniteClosureModels.lean#L34)
- def [events](../ATI/Reconstruction/FiniteClosureModels.lean#L41)
- def [norms](../ATI/Reconstruction/FiniteClosureModels.lean#L50)
- theorem [roots_required](../ATI/Reconstruction/FiniteClosureModels.lean#L53)
- theorem [partial_window_has_smaller_amount](../ATI/Reconstruction/FiniteClosureModels.lean#L58)
- theorem [numeric_obligation_does_not_assert_present_completion](../ATI/Reconstruction/FiniteClosureModels.lean#L65)

## ATI.Reconstruction.FiniteResolution

直接导入：ATI.Reconstruction.HistoricalRoots

- theorem [least_of_candidates](../ATI/Reconstruction/FiniteResolution.lean#L11)
- def [PossibleAfter](../ATI/Reconstruction/FiniteResolution.lean#L51)
- theorem [possible_after_is_possible](../ATI/Reconstruction/FiniteResolution.lean#L55)
- def [resolve](../ATI/Reconstruction/FiniteResolution.lean#L63)
- theorem [resolution_iff_possible_after](../ATI/Reconstruction/FiniteResolution.lean#L82)
- theorem [eligible_has_resolution](../ATI/Reconstruction/FiniteResolution.lean#L95)

## ATI.Reconstruction.FixedPoint

直接导入：ATI.Reconstruction.ClosureDichotomy

- abbrev [RetainedContext](../ATI/Reconstruction/FixedPoint.lean#L18)
- theorem [snapshot_roots_iff](../ATI/Reconstruction/FixedPoint.lean#L22)
- def [RootStable](../ATI/Reconstruction/FixedPoint.lean#L27)
- def [RetainedJoint](../ATI/Reconstruction/FixedPoint.lean#L30)
- theorem [stable_inherits_o0](../ATI/Reconstruction/FixedPoint.lean#L34)
- theorem [impossible_root_forces_change](../ATI/Reconstruction/FixedPoint.lean#L39)
- theorem [retained_closure_is_amount](../ATI/Reconstruction/FixedPoint.lean#L47)
- theorem [retained_list_nonempty](../ATI/Reconstruction/FixedPoint.lean#L71)
- theorem [fixed_configuration_contains_unique_closure](../ATI/Reconstruction/FixedPoint.lean#L88)
- theorem [regeneration_forces_change](../ATI/Reconstruction/FixedPoint.lean#L125)

## ATI.Reconstruction.FixedPointModels

直接导入：ATI.Reconstruction.FixedPoint, ATI.Reconstruction.HistoricalRootsModels

- theorem [abandoned_impossible_root_stays_in_history](../ATI/Reconstruction/FixedPointModels.lean#L10)
- theorem [retained_configuration_conforms_despite_past_failure](../ATI/Reconstruction/FixedPointModels.lean#L22)
- theorem [repairing_impossible_root_changes_root_configuration](../ATI/Reconstruction/FixedPointModels.lean#L29)

## ATI.Reconstruction.FullAmountChain

直接导入：ATI.Reconstruction.FirstOrderPolicy, Mathlib.Algebra.Order.Field.Basic, Mathlib.Data.Finset.Max

- structure [ActualHistory](../ATI/Reconstruction/FullAmountChain.lean#L87)
- def [factualFull](../ATI/Reconstruction/FullAmountChain.lean#L92)
- theorem [factual_full_unique](../ATI/Reconstruction/FullAmountChain.lean#L95)
- theorem [actual_stages_below_final](../ATI/Reconstruction/FullAmountChain.lean#L99)
- theorem [actual_peak_always_reached](../ATI/Reconstruction/FullAmountChain.lean#L104)
- def [progress](../ATI/Reconstruction/FullAmountChain.lean#L339)
- theorem [progress_start](../ATI/Reconstruction/FullAmountChain.lean#L342)
- theorem [progress_end](../ATI/Reconstruction/FullAmountChain.lean#L346)
- theorem [progress_monotone](../ATI/Reconstruction/FullAmountChain.lean#L352)
- theorem [progress_strict](../ATI/Reconstruction/FullAmountChain.lean#L357)
- theorem [progress_bounds](../ATI/Reconstruction/FullAmountChain.lean#L362)
- theorem [progress_eq_one_iff](../ATI/Reconstruction/FullAmountChain.lean#L372)

## ATI.Reconstruction.HistoricalClosure

直接导入：ATI.Reconstruction.FiniteClosureContent

- abbrev [Selected](../ATI/Reconstruction/HistoricalClosure.lean#L15)
- structure [Context](../ATI/Reconstruction/HistoricalClosure.lean#L18)
- def [closureFrame](../ATI/Reconstruction/HistoricalClosure.lean#L40)
- def [achievementSpan](../ATI/Reconstruction/HistoricalClosure.lean#L60)
- theorem [selected_achievement_equivalent](../ATI/Reconstruction/HistoricalClosure.lean#L65)
- theorem [finite_historical_norm_requires_universe_closure](../ATI/Reconstruction/HistoricalClosure.lean#L79)

## ATI.Reconstruction.HistoricalRoots

直接导入：ATI.Reconstruction.Lifecycle

- def [Eligible](../ATI/Reconstruction/HistoricalRoots.lean#L19)
- theorem [held_later_possible_root_is_eligible](../ATI/Reconstruction/HistoricalRoots.lean#L23)
- theorem [impossible_root_excluded](../ATI/Reconstruction/HistoricalRoots.lean#L30)
- theorem [token_impossible_root_excluded](../ATI/Reconstruction/HistoricalRoots.lean#L36)
- def [EachRequired](../ATI/Reconstruction/HistoricalRoots.lean#L43)
- def [JointRealization](../ATI/Reconstruction/HistoricalRoots.lean#L48)
- theorem [finite_historical_roots_jointly_required](../ATI/Reconstruction/HistoricalRoots.lean#L53)
- theorem [finite_complete_history_jointly_required](../ATI/Reconstruction/HistoricalRoots.lean#L66)

## ATI.Reconstruction.HistoricalRootsModels

直接导入：ATI.Reconstruction.HistoricalRoots

- inductive [Goal](../ATI/Reconstruction/HistoricalRootsModels.lean#L10)
- def [history](../ATI/Reconstruction/HistoricalRootsModels.lean#L14)
- def [current](../ATI/Reconstruction/HistoricalRootsModels.lean#L20)
- def [agent](../ATI/Reconstruction/HistoricalRootsModels.lean#L23)
- def [horizon](../ATI/Reconstruction/HistoricalRootsModels.lean#L37)
- theorem [impossible_target](../ATI/Reconstruction/HistoricalRootsModels.lean#L39)
- theorem [later_possible](../ATI/Reconstruction/HistoricalRootsModels.lean#L44)
- theorem [later_root_selected_while_not_current](../ATI/Reconstruction/HistoricalRootsModels.lean#L46)
- theorem [current_roots_can_all_be_excluded](../ATI/Reconstruction/HistoricalRootsModels.lean#L52)
- def [window](../ATI/Reconstruction/HistoricalRootsModels.lean#L61)
- def [earlyEvent](../ATI/Reconstruction/HistoricalRootsModels.lean#L66)
- theorem [earlier_event_not_covered_by_possible_root_windows](../ATI/Reconstruction/HistoricalRootsModels.lean#L68)
- def [pastOnly](../ATI/Reconstruction/HistoricalRootsModels.lean#L83)
- theorem [prebirth_occurrence_does_not_make_token_possible](../ATI/Reconstruction/HistoricalRootsModels.lean#L95)

## ATI.Reconstruction.IntegrationAudit

直接导入：ATI.Reconstruction.ContentConvergence

- theorem [realized_is_past](../ATI/Reconstruction/IntegrationAudit.lean#L14)
- theorem [satisfied_content_cannot_generate_active_root](../ATI/Reconstruction/IntegrationAudit.lean#L28)
- theorem [universal_generation_conflicts_with_lifecycle](../ATI/Reconstruction/IntegrationAudit.lean#L44)

## ATI.Reconstruction.Lifecycle

直接导入：ATI.Reconstruction.Achievement, ATI.Reconstruction.WindowCoverage

- structure [Timeline](../ATI/Reconstruction/Lifecycle.lean#L19)
- def [Past](../ATI/Reconstruction/Lifecycle.lean#L25)
- theorem [past_persists](../ATI/Reconstruction/Lifecycle.lean#L29)
- structure [Resolution](../ATI/Reconstruction/Lifecycle.lean#L38)
- def [Window](../ATI/Reconstruction/Lifecycle.lean#L45)
- theorem [past_iff_endpoint_reached](../ATI/Reconstruction/Lifecycle.lean#L49)
- structure [Laws](../ATI/Reconstruction/Lifecycle.lean#L61)
- theorem [operative_target_unmet](../ATI/Reconstruction/Lifecycle.lean#L69)
- theorem [operative_root_resolves_from_unmet_to_met](../ATI/Reconstruction/Lifecycle.lean#L80)
- theorem [operative_within_resolution_window](../ATI/Reconstruction/Lifecycle.lean#L91)
- theorem [resolved_purpose_is_not_current_root](../ATI/Reconstruction/Lifecycle.lean#L104)
- inductive [Rooted](../ATI/Reconstruction/Lifecycle.lean#L114)
- theorem [rooted_has_current_root](../ATI/Reconstruction/Lifecycle.lean#L120)
- def [RootsOn](../ATI/Reconstruction/Lifecycle.lean#L127)
- theorem [successful_root_windows_cover](../ATI/Reconstruction/Lifecycle.lean#L133)
- theorem [successful_roots_cover_universe_history](../ATI/Reconstruction/Lifecycle.lean#L152)

## ATI.Reconstruction.LifecycleModel

直接导入：ATI.Reconstruction.IntegrationAudit, ATI.Reconstruction.Models

- def [timeline](../ATI/Reconstruction/LifecycleModel.lean#L10)
- def [agent](../ATI/Reconstruction/LifecycleModel.lean#L16)
- def [horizon](../ATI/Reconstruction/LifecycleModel.lean#L28)
- theorem [possible](../ATI/Reconstruction/LifecycleModel.lean#L30)
- theorem [conforms](../ATI/Reconstruction/LifecycleModel.lean#L32)
- def [laws](../ATI/Reconstruction/LifecycleModel.lean#L34)
- def [context](../ATI/Reconstruction/LifecycleModel.lean#L44)
- theorem [eligible](../ATI/Reconstruction/LifecycleModel.lean#L65)
- def [roots](../ATI/Reconstruction/LifecycleModel.lean#L68)
- theorem [roots_complete](../ATI/Reconstruction/LifecycleModel.lean#L70)
- theorem [event_in_window](../ATI/Reconstruction/LifecycleModel.lean#L74)
- def [events](../ATI/Reconstruction/LifecycleModel.lean#L80)
- theorem [active_then_past](../ATI/Reconstruction/LifecycleModel.lean#L90)
- theorem [generated_numeric_norm](../ATI/Reconstruction/LifecycleModel.lean#L93)
- theorem [old_generation_fails_in_nonempty_core](../ATI/Reconstruction/LifecycleModel.lean#L103)

## ATI.Reconstruction.Models

直接导入：ATI.Reconstruction.D16

- inductive [Config](../ATI/Reconstruction/Models.lean#L13)
- inductive [Goal](../ATI/Reconstruction/Models.lean#L17)
- def [held](../ATI/Reconstruction/Models.lean#L21)
- def [agent](../ATI/Reconstruction/Models.lean#L26)
- theorem [root_iff_held](../ATI/Reconstruction/Models.lean#L48)
- theorem [operative_iff_held](../ATI/Reconstruction/Models.lean#L51)
- theorem [good_possible](../ATI/Reconstruction/Models.lean#L54)
- theorem [other_possible](../ATI/Reconstruction/Models.lean#L56)
- theorem [impossible_target](../ATI/Reconstruction/Models.lean#L58)
- theorem [aligned_conforms](../ATI/Reconstruction/Models.lean#L62)
- theorem [enriched_conforms](../ATI/Reconstruction/Models.lean#L68)
- def [norms](../ATI/Reconstruction/Models.lean#L75)
- theorem [root_norm_holds](../ATI/Reconstruction/Models.lean#L78)
- theorem [normative_interface_is_nonvacuous](../ATI/Reconstruction/Models.lean#L81)
- theorem [ought_does_not_imply_actual_root_conformity](../ATI/Reconstruction/Models.lean#L86)
- theorem [should_pursue_iff_good](../ATI/Reconstruction/Models.lean#L95)
- theorem [not_every_possible_purpose_is_held_or_required](../ATI/Reconstruction/Models.lean#L104)
- def [review](../ATI/Reconstruction/Models.lean#L117)
- def [reflection](../ATI/Reconstruction/Models.lean#L122)
- theorem [review_completes](../ATI/Reconstruction/Models.lean#L126)
- theorem [capacity_does_not_imply_present_uptake](../ATI/Reconstruction/Models.lean#L138)
- theorem [before_is_not_a_completed_fixed_point](../ATI/Reconstruction/Models.lean#L148)
- theorem [pointwise_clauses_do_not_assert_actual_compliance](../ATI/Reconstruction/Models.lean#L153)
- theorem [compliant_roots_can_be_retained_without_inventing_a_conflict](../ATI/Reconstruction/Models.lean#L167)
- def [natCarrier](../ATI/Reconstruction/Models.lean#L173)
- theorem [failure_has_zero_Q_not_zero_M_or_no_purpose](../ATI/Reconstruction/Models.lean#L185)

## ATI.Reconstruction.Normative

直接导入：无显式导入

- abbrev [Claim](../ATI/Reconstruction/Normative.lean#L13)
- structure [Layer](../ATI/Reconstruction/Normative.lean#L15)
- def [Equivalent](../ATI/Reconstruction/Normative.lean#L21)
- theorem [equivalent_claims_equal](../ATI/Reconstruction/Normative.lean#L23)
- theorem [ought_equivalent](../ATI/Reconstruction/Normative.lean#L27)
- def [CompliesWith](../ATI/Reconstruction/Normative.lean#L32)
- def [ConjunctionClosed](../ATI/Reconstruction/Normative.lean#L38)

## ATI.Reconstruction.NormativePurpose

直接导入：ATI.Reconstruction.PurposeStructure, ATI.Reconstruction.ContentReflection

- theorem [recognized_norm_becomes_operative_purpose](../ATI/Reconstruction/NormativePurpose.lean#L40)

## ATI.Reconstruction.PStarCompatibleModel

直接导入：ATI.Reconstruction.RootUpdateProspective

- theorem [good_possible](../ATI/Reconstruction/PStarCompatibleModel.lean#L49)
- theorem [other_possible](../ATI/Reconstruction/PStarCompatibleModel.lean#L52)
- theorem [impossible_not_possible](../ATI/Reconstruction/PStarCompatibleModel.lean#L55)
- theorem [eligible_good](../ATI/Reconstruction/PStarCompatibleModel.lean#L60)
- theorem [eligible_other](../ATI/Reconstruction/PStarCompatibleModel.lean#L63)
- theorem [roots_nonempty](../ATI/Reconstruction/PStarCompatibleModel.lean#L126)
- theorem [roots_complete](../ATI/Reconstruction/PStarCompatibleModel.lean#L130)
- theorem [event_in_window](../ATI/Reconstruction/PStarCompatibleModel.lean#L142)
- theorem [positive](../ATI/Reconstruction/PStarCompatibleModel.lean#L167)
- theorem [sourceRules](../ATI/Reconstruction/PStarCompatibleModel.lean#L178)
- theorem [highest](../ATI/Reconstruction/PStarCompatibleModel.lean#L188)
- theorem [recognized](../ATI/Reconstruction/PStarCompatibleModel.lean#L202)
- theorem [completed](../ATI/Reconstruction/PStarCompatibleModel.lean#L204)
- theorem [other_root_content_derived](../ATI/Reconstruction/PStarCompatibleModel.lean#L217)

## ATI.Reconstruction.PStarFactQuantity

直接导入：ATI.Reconstruction.PStarFrontierEndpoint

- structure [Frame](../ATI/Reconstruction/PStarFactQuantity.lean#L6)
- def [FactQuantity](../ATI/Reconstruction/PStarFactQuantity.lean#L11)
- def [InPStarWindow](../ATI/Reconstruction/PStarFactQuantity.lean#L17)
- theorem [in_pstar_window_of_bounds](../ATI/Reconstruction/PStarFactQuantity.lean#L21)
- structure [FiniteFrame](../ATI/Reconstruction/PStarFactQuantity.lean#L29)
- def [FiniteFrame.toFrame](../ATI/Reconstruction/PStarFactQuantity.lean#L34)
- theorem [finite_fact_quantity_eq_max_frontier](../ATI/Reconstruction/PStarFactQuantity.lean#L40)
- theorem [fact_quantity_uses_pstar_endpoint](../ATI/Reconstruction/PStarFactQuantity.lean#L47)

## ATI.Reconstruction.PStarFrontierEndpoint

直接导入：ATI.Reconstruction.HistoricalFrontier

- def [maxFrontierOf](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L6)
- def [maxDirectOf](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L14)
- def [earlyDirect](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L24)
- theorem [historical_max_ne_direct_max_on_later_pstar_time](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L26)
- structure [Frame](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L34)
- structure [FiniteFrame](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L43)
- def [FiniteFrame.toFrame](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L47)
- def [BearsPStar](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L54)
- theorem [frontier_at_pstar_time_le_finite_max](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L57)
- theorem [maxFrontierOf_attained](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L70)
- def [PStarEndpoint](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L85)
- theorem [pstar_frontier_upper](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L88)
- theorem [pstar_endpoint_bridge](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L99)
- theorem [pstar_endpoint_attained](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L104)
- theorem [finite_endpoint_eq_max_frontier](../ATI/Reconstruction/PStarFrontierEndpoint.lean#L114)

## ATI.Reconstruction.PhysicalQuantityBridge

直接导入：ATI.Reconstruction.FactualPurposeQuantity, ATI.PaperI.ManifestationChain

- structure [AlignedWindow](../ATI/Reconstruction/PhysicalQuantityBridge.lean#L20)
- def [windowEvents](../ATI/Reconstruction/PhysicalQuantityBridge.lean#L32)
- theorem [window_event_is_actual](../ATI/Reconstruction/PhysicalQuantityBridge.lean#L37)
- def [toRealization](../ATI/Reconstruction/PhysicalQuantityBridge.lean#L53)
- theorem [realized_meaning_is_actual_window_M](../ATI/Reconstruction/PhysicalQuantityBridge.lean#L69)
- theorem [achieved_Q_is_actual_window_M](../ATI/Reconstruction/PhysicalQuantityBridge.lean#L82)
- def [ordered](../ATI/Reconstruction/PhysicalQuantityBridge.lean#L99)
- def [aligned](../ATI/Reconstruction/PhysicalQuantityBridge.lean#L111)
- theorem [pair_internal_event_gives_positive_purpose_Q](../ATI/Reconstruction/PhysicalQuantityBridge.lean#L138)

## ATI.Reconstruction.PurposeLifecycle

直接导入：ATI.Reconstruction.PurposeStructure, ATI.Reconstruction.GoalProgress, ATI.PaperI.History

- structure [Episode](../ATI/Reconstruction/PurposeLifecycle.lean#L12)
- def [Possible](../ATI/Reconstruction/PurposeLifecycle.lean#L20)
- def [Impossible](../ATI/Reconstruction/PurposeLifecycle.lean#L23)
- def [AchievedBy](../ATI/Reconstruction/PurposeLifecycle.lean#L26)
- def [Pending](../ATI/Reconstruction/PurposeLifecycle.lean#L29)
- theorem [achieved_is_possible](../ATI/Reconstruction/PurposeLifecycle.lean#L32)
- theorem [classification](../ATI/Reconstruction/PurposeLifecycle.lean#L37)
- theorem [achievement_persists](../ATI/Reconstruction/PurposeLifecycle.lean#L46)
- structure [AutonomousPursuit](../ATI/Reconstruction/PurposeLifecycle.lean#L54)
- theorem [pending_held_purpose_governs](../ATI/Reconstruction/PurposeLifecycle.lean#L59)
- theorem [pending_selection_preserves_presupposition](../ATI/Reconstruction/PurposeLifecycle.lean#L63)
- structure [Resolution](../ATI/Reconstruction/PurposeLifecycle.lean#L71)
- theorem [achieved_iff_endpoint_reached](../ATI/Reconstruction/PurposeLifecycle.lean#L77)
- def [windowQuantity](../ATI/Reconstruction/PurposeLifecycle.lean#L91)
- theorem [achieved_quantity_is_fixed](../ATI/Reconstruction/PurposeLifecycle.lean#L95)
- def [factualQuantity](../ATI/Reconstruction/PurposeLifecycle.lean#L102)
- theorem [impossible_quantity_zero](../ATI/Reconstruction/PurposeLifecycle.lean#L106)
- theorem [peak_now_realizes_target](../ATI/Reconstruction/PurposeLifecycle.lean#L113)
- theorem [window_peak_iff_achieved](../ATI/Reconstruction/PurposeLifecycle.lean#L120)
- theorem [L_NS_constituent_cannot_be_erased](../ATI/Reconstruction/PurposeLifecycle.lean#L143)
- def [model](../ATI/Reconstruction/PurposeLifecycle.lean#L149)
- def [purpose](../ATI/Reconstruction/PurposeLifecycle.lean#L155)
- def [history](../ATI/Reconstruction/PurposeLifecycle.lean#L162)
- theorem [future_success_is_not_present_achievement](../ATI/Reconstruction/PurposeLifecycle.lean#L164)

## ATI.Reconstruction.RootUpdateProspective

直接导入：ATI.Reconstruction.FixedPoint, ATI.Reconstruction.ProspectiveDominance, ATI.Reconstruction.Models

- theorem [incompatible_old_root_is_removed](../ATI/Reconstruction/RootUpdateProspective.lean#L41)
- theorem [held_pstar_updates_root_set](../ATI/Reconstruction/RootUpdateProspective.lean#L54)
- theorem [t19_reflection_updates_conflicting_root](../ATI/Reconstruction/RootUpdateProspective.lean#L69)
- theorem [genuine_meta_rival_removed](../ATI/Reconstruction/RootUpdateProspective.lean#L118)
- theorem [compatible_distinct_root_survives_completed_review](../ATI/Reconstruction/RootUpdateProspective.lean#L179)
- theorem [all_possible_historical_roots_ought_iff_pstar](../ATI/Reconstruction/RootUpdateProspective.lean#L273)
- theorem [posterior_Q_agrees](../ATI/Reconstruction/RootUpdateProspective.lean#L303)
- theorem [all_roots_ought_iff_pstar_ought](../ATI/Reconstruction/RootUpdateProspective.lean#L317)

## ATI.Reconstruction.SelfClosure

直接导入：ATI.Reconstruction.Normative

- def [Possible](../ATI/Reconstruction/SelfClosure.lean#L16)
- def [Expand](../ATI/Reconstruction/SelfClosure.lean#L18)
- def [Fixed](../ATI/Reconstruction/SelfClosure.lean#L21)
- theorem [impossible_expands_to_true](../ATI/Reconstruction/SelfClosure.lean#L24)
- theorem [fixed_iff_possible](../ATI/Reconstruction/SelfClosure.lean#L31)
- theorem [expansion_is_possible](../ATI/Reconstruction/SelfClosure.lean#L46)
- theorem [expansion_idempotent](../ATI/Reconstruction/SelfClosure.lean#L53)
- theorem [distinct_fixed_points](../ATI/Reconstruction/SelfClosure.lean#L59)
- theorem [fixed_does_not_mean_already_achieved](../ATI/Reconstruction/SelfClosure.lean#L69)

## ATI.Reconstruction.StandingModel

直接导入：ATI.Reconstruction.StandingNorms, ATI.Reconstruction.Models

- inductive [Event](../ATI/Reconstruction/StandingModel.lean#L12)
- def [timeline](../ATI/Reconstruction/StandingModel.lean#L14)
- def [agent](../ATI/Reconstruction/StandingModel.lean#L17)
- def [horizon](../ATI/Reconstruction/StandingModel.lean#L29)
- theorem [possible](../ATI/Reconstruction/StandingModel.lean#L31)
- theorem [conforms](../ATI/Reconstruction/StandingModel.lean#L32)
- def [laws](../ATI/Reconstruction/StandingModel.lean#L34)
- def [context](../ATI/Reconstruction/StandingModel.lean#L44)
- theorem [eligible](../ATI/Reconstruction/StandingModel.lean#L65)
- def [roots](../ATI/Reconstruction/StandingModel.lean#L68)
- theorem [roots_complete](../ATI/Reconstruction/StandingModel.lean#L70)
- theorem [event_in_window](../ATI/Reconstruction/StandingModel.lean#L74)
- def [events](../ATI/Reconstruction/StandingModel.lean#L82)
- def [goalContent](../ATI/Reconstruction/StandingModel.lean#L92)
- theorem [goal_content](../ATI/Reconstruction/StandingModel.lean#L95)
- theorem [goal_derivable](../ATI/Reconstruction/StandingModel.lean#L99)
- theorem [derived_content_classification](../ATI/Reconstruction/StandingModel.lean#L103)
- def [norms](../ATI/Reconstruction/StandingModel.lean#L126)
- def [continuation](../ATI/Reconstruction/StandingModel.lean#L130)
- theorem [authorized](../ATI/Reconstruction/StandingModel.lean#L135)
- theorem [response](../ATI/Reconstruction/StandingModel.lean#L141)
- def [system](../ATI/Reconstruction/StandingModel.lean#L155)
- theorem [unified_system_is_nonempty](../ATI/Reconstruction/StandingModel.lean#L176)
- theorem [t19_numeric_norm](../ATI/Reconstruction/StandingModel.lean#L178)
- theorem [de_represented_but_still_pursued](../ATI/Reconstruction/StandingModel.lean#L185)
- theorem [completed_token_is_past_but_norm_remains](../ATI/Reconstruction/StandingModel.lean#L197)
- theorem [highest_norm_is_binding_without_an_active_task](../ATI/Reconstruction/StandingModel.lean#L202)
- theorem [norm_persists](../ATI/Reconstruction/StandingModel.lean#L206)
- theorem [goal_is_self_closure](../ATI/Reconstruction/StandingModel.lean#L210)
- theorem [goal_is_numeric_closure](../ATI/Reconstruction/StandingModel.lean#L220)
- theorem [standing_joint_content](../ATI/Reconstruction/StandingModel.lean#L230)
- theorem [physical_amount_is_nonzero](../ATI/Reconstruction/StandingModel.lean#L241)
- theorem [numeric_completion_survives_derepresentation](../ATI/Reconstruction/StandingModel.lean#L244)

## ATI.Reconstruction.StandingNorms

直接导入：ATI.Reconstruction.IntegrationAudit

- structure [Layer](../ATI/Reconstruction/StandingNorms.lean#L12)
- def [Demands](../ATI/Reconstruction/StandingNorms.lean#L16)
- def [Uptake](../ATI/Reconstruction/StandingNorms.lean#L19)
- structure [Continuation](../ATI/Reconstruction/StandingNorms.lean#L22)
- def [Supported](../ATI/Reconstruction/StandingNorms.lean#L27)
- def [Authorized](../ATI/Reconstruction/StandingNorms.lean#L31)
- def [Response](../ATI/Reconstruction/StandingNorms.lean#L36)
- theorem [satisfied_is_dormant](../ATI/Reconstruction/StandingNorms.lean#L41)
- theorem [violation_reactivates](../ATI/Reconstruction/StandingNorms.lean#L44)
- theorem [derepresentation_can_preserve_response](../ATI/Reconstruction/StandingNorms.lean#L49)
- structure [System](../ATI/Reconstruction/StandingNorms.lean#L63)
- theorem [t19_standing_norm](../ATI/Reconstruction/StandingNorms.lean#L83)
- theorem [binding_persists_along_run](../ATI/Reconstruction/StandingNorms.lean#L100)

## ATI.Reconstruction.StandingRecurrenceModel

直接导入：ATI.Reconstruction.StandingNorms

- def [condition](../ATI/Reconstruction/StandingRecurrenceModel.lean#L10)
- def [active](../ATI/Reconstruction/StandingRecurrenceModel.lean#L12)
- def [birth](../ATI/Reconstruction/StandingRecurrenceModel.lean#L14)
- def [timeline](../ATI/Reconstruction/StandingRecurrenceModel.lean#L16)
- def [agent](../ATI/Reconstruction/StandingRecurrenceModel.lean#L18)
- def [laws](../ATI/Reconstruction/StandingRecurrenceModel.lean#L30)
- def [norms](../ATI/Reconstruction/StandingRecurrenceModel.lean#L40)
- def [continuation](../ATI/Reconstruction/StandingRecurrenceModel.lean#L44)
- def [serves](../ATI/Reconstruction/StandingRecurrenceModel.lean#L49)
- theorem [restoration_sound](../ATI/Reconstruction/StandingRecurrenceModel.lean#L51)
- theorem [response](../ATI/Reconstruction/StandingRecurrenceModel.lean#L56)
- theorem [dormant_then_active_then_dormant_then_active](../ATI/Reconstruction/StandingRecurrenceModel.lean#L67)
- theorem [new_task_without_reviving_old_token](../ATI/Reconstruction/StandingRecurrenceModel.lean#L75)

## ATI.Reconstruction.T19

直接导入：ATI.Reconstruction.ContentReflection

- inductive [Derives](../ATI/Reconstruction/T19.lean#L23)
- structure [SourceRules](../ATI/Reconstruction/T19.lean#L37)
- theorem [derivation_sound](../ATI/Reconstruction/T19.lean#L44)
- def [derivationLayer](../ATI/Reconstruction/T19.lean#L55)
- theorem [derive_universe_closure](../ATI/Reconstruction/T19.lean#L61)
- def [CompletedIndependentReflection](../ATI/Reconstruction/T19.lean#L83)
- theorem [t19_after_completed_independent_reflection](../ATI/Reconstruction/T19.lean#L93)

## ATI.Reconstruction.T19Cases

直接导入：ATI.Reconstruction.T19

- inductive [DerivesWithout](../ATI/Reconstruction/T19Cases.lean#L12)
- theorem [forget](../ATI/Reconstruction/T19Cases.lean#L25)
- def [withoutLayer](../ATI/Reconstruction/T19Cases.lean#L36)
- theorem [derive_without_self_seed](../ATI/Reconstruction/T19Cases.lean#L41)
- theorem [historical_cases](../ATI/Reconstruction/T19Cases.lean#L66)
- theorem [closure_absorbs_equivalent_purpose](../ATI/Reconstruction/T19Cases.lean#L87)

## ATI.Reconstruction.T19Chain

直接导入：ATI.Reconstruction.T19, ATI.Reconstruction.D16, ATI.Reconstruction.PStarRealizationDegree, ATI.Reconstruction.GeneratedPStarClosure, ATI.Reconstruction.DirectGeneration, Mathlib.Algebra.Order.BigOperators.Group.Finset

- def [ratCarrier](../ATI/Reconstruction/T19Chain.lean#L83)
- abbrev [Win](../ATI/Reconstruction/T19Chain.lean#L96)
- theorem [t19_ought_full_amount](../ATI/Reconstruction/T19Chain.lean#L103)
- def [t19FullAmount](../ATI/Reconstruction/T19Chain.lean#L123)
- theorem [endpoint_in_window](../ATI/Reconstruction/T19Chain.lean#L130)
- theorem [window_nonempty_of_roots](../ATI/Reconstruction/T19Chain.lean#L139)
- theorem [t19_amount_positive](../ATI/Reconstruction/T19Chain.lean#L153)
- theorem [total_rat_eq_sum](../ATI/Reconstruction/T19Chain.lean#L175)
- theorem [filter_sum_mono](../ATI/Reconstruction/T19Chain.lean#L184)
- theorem [stage_le](../ATI/Reconstruction/T19Chain.lean#L203)
- theorem [factualFull_of_stages](../ATI/Reconstruction/T19Chain.lean#L241)
- theorem [factualFull_of_achieved](../ATI/Reconstruction/T19Chain.lean#L254)
- theorem [t19_factualFull_eq](../ATI/Reconstruction/T19Chain.lean#L270)
- theorem [t19_progress_end](../ATI/Reconstruction/T19Chain.lean#L289)
- theorem [actual_contentRule_eq_amount](../ATI/Reconstruction/T19Chain.lean#L311)

## ATI.Reconstruction.TemporalFact

直接导入：无显式导入

- structure [Fact](../ATI/Reconstruction/TemporalFact.lean#L10)
- def [StateAt](../ATI/Reconstruction/TemporalFact.lean#L15)
- theorem [stateAt_holds](../ATI/Reconstruction/TemporalFact.lean#L18)
- theorem [stateAt_implies_fact](../ATI/Reconstruction/TemporalFact.lean#L22)

## ATI.Reconstruction.WindowCoverage

直接导入：ATI.PaperI.FiniteMeasure

- def [During](../ATI/Reconstruction/WindowCoverage.lean#L19)
- def [RootCovered](../ATI/Reconstruction/WindowCoverage.lean#L23)
- theorem [event_in_window](../ATI/Reconstruction/WindowCoverage.lean#L29)
- theorem [root_covered_in_span](../ATI/Reconstruction/WindowCoverage.lean#L33)
- theorem [root_windows_cover_universe_events](../ATI/Reconstruction/WindowCoverage.lean#L41)
- theorem [governance_gives_window_cover](../ATI/Reconstruction/WindowCoverage.lean#L54)
- theorem [finite_covered_amount_eq_universe_amount](../ATI/Reconstruction/WindowCoverage.lean#L66)
