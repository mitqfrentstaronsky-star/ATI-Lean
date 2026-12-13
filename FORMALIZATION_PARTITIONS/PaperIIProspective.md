# Paper II 前瞻

685 条现行定理。结构字段列出接口条件，定理签名列出其显式输入。定义给出建模含义。


## ATI.Reconstruction.ATIEvalFixedPoint

直接导入：ATI.Reconstruction.T19Chain, Mathlib.Algebra.Order.Field.Basic, Mathlib.Data.Finset.Max, Mathlib.Algebra.BigOperators.Field, Mathlib.Data.Fintype.Powerset

- def [V](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L118)
- def [Picks](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L121)
- def [joint](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L125)
- def [SameRanking](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L129)
- theorem [picks_exists](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L133)
- theorem [V_sameRanking](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L142)
- theorem [joint_isMax](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L149)
- theorem [joint_eq](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L155)
- theorem [joint_tie](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L160)
- theorem [joint_pos](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L165)
- theorem [joined_evaluation_same](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L172)
- theorem [joint_iterate](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L178)
- theorem [joint_fixed_iff](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L184)
- theorem [joint_fixed_unique](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L199)
- theorem [indexed_not_same](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L207)
- def [Solution](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L219)
- theorem [solution_iterate](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L222)
- def [RankOnly](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L231)
- def [Jm](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L235)
- theorem [Jm_const](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L240)
- theorem [Jm_solution_max](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L245)
- theorem [Jm_existsUnique](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L254)
- def [qB](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L272)
- def [binEval](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L277)
- def [GB](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L281)
- theorem [GB_rankOnly](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L283)
- def [JB](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L292)
- theorem [binary_two_solutions](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L295)
- theorem [binary_ranking_changes](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L300)
- def [qOf](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L312)
- def [origF](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L316)
- theorem [origF_eq](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L318)
- theorem [origF_const](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L327)
- def [JointEq](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L332)
- theorem [EF_not_vary](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L339)
- theorem [origF_one_denominator](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L345)
- theorem [EF_max](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L354)
- theorem [jointEq_exists](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L367)
- theorem [indexed_not_joint](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L380)
- structure [Dyn](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L395)
- def [Dyn.M](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L403)
- def [PicksOn](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L407)
- def [Dyn.systemPath](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L412)
- def [JointEqD](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L417)
- theorem [jointEqD_iff](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L421)
- theorem [EFD_not_vary](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L428)
- theorem [chosen_feasible](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L433)
- theorem [EFD_max](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L438)
- theorem [EFD_attained](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L451)
- theorem [picksOn_value](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L458)
- theorem [jointEqD_exists](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L470)
- def [Allowed](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L498)
- theorem [picksOn_iff_allowed](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L503)
- theorem [allowed_tie](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L509)
- structure [MechSet](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L518)
- def [MechGoverned](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L526)
- theorem [picksOn_of_mechGoverned](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L531)
- theorem [mechGoverned_of_picksOn](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L539)
- theorem [EF_of_mechGoverned](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L549)
- theorem [not_jointEqD_of_varies](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L567)
- theorem [EF_two_values_contra](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L576)
- def [SolPair](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L594)
- def [SysSol](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L600)
- theorem [sysSol_unique](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L605)
- theorem [sysSol_F_contra](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L617)
- theorem [sysSol_exists](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L625)
- theorem [SolPair_F_unique](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L640)
- def [M2](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L657)
- def [read2](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L664)
- theorem [read2_flips](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L668)
- theorem [read2_ranking_changes](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L673)
- theorem [read2_no_solution](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L679)
- def [E2](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L688)
- def [read1](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L691)
- theorem [read1_sameRanking](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L694)
- theorem [read1_solution](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L698)
- def [OnePath](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L708)
- def [pickOf](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L712)
- theorem [pickOf_spec](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L716)
- theorem [pickOf_unique](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L721)
- theorem [allowed_not_onePath](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L726)
- theorem [picksOn_of_onePath](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L733)
- theorem [EF_of_onePath](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L743)
- def [OnePathP](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L760)
- def [pickRel](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L764)
- theorem [onePath_of_onePathP](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L769)
- theorem [EF_of_onePath_mech](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L782)
- def [Exclusive](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L798)
- def [SomePick](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L802)
- theorem [onePath_of_exclusive](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L806)
- theorem [exclusive_of_onePath](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L813)
- def [comboRel](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L828)
- theorem [comboRel_onePath](../ATI/Reconstruction/ATIEvalFixedPoint.lean#L833)

## ATI.Reconstruction.ATIT19Estimate

直接导入：ATI.Reconstruction.ATIEvalFixedPoint

- def [EstimateDominance](../ATI/Reconstruction/ATIT19Estimate.lean#L41)
- theorem [estimate_lt_iff](../ATI/Reconstruction/ATIT19Estimate.lean#L48)
- theorem [estimateDominance_indep](../ATI/Reconstruction/ATIT19Estimate.lean#L56)
- theorem [hdom_of_estimate](../ATI/Reconstruction/ATIT19Estimate.lean#L70)
- def [d7Final](../ATI/Reconstruction/ATIT19Estimate.lean#L82)
- theorem [d7Final_dominance](../ATI/Reconstruction/ATIT19Estimate.lean#L88)
- def [pstarChoiceOfEstimate](../ATI/Reconstruction/ATIT19Estimate.lean#L96)
- theorem [main_of_estimate](../ATI/Reconstruction/ATIT19Estimate.lean#L114)
- theorem [exists_jointSolution](../ATI/Reconstruction/ATIT19Estimate.lean#L127)
- theorem [main_of_jointSolution](../ATI/Reconstruction/ATIT19Estimate.lean#L134)

## ATI.Reconstruction.BeliefModel

直接导入：ATI.Reconstruction.ObjectiveAlignment

- structure [State](../ATI/Reconstruction/BeliefModel.lean#L10)
- def [posterior](../ATI/Reconstruction/BeliefModel.lean#L15)
- def [update](../ATI/Reconstruction/BeliefModel.lean#L22)
- theorem [update_preserves_cases](../ATI/Reconstruction/BeliefModel.lean#L26)
- def [AlignedAt](../ATI/Reconstruction/BeliefModel.lean#L30)
- theorem [aligned_update_yields_objective_argmax](../ATI/Reconstruction/BeliefModel.lean#L36)

## ATI.Reconstruction.BeliefReasoning

直接导入：ATI.Reconstruction.PurposeT19

- inductive [Formula](../ATI/Reconstruction/BeliefReasoning.lean#L6)
- def [Holds](../ATI/Reconstruction/BeliefReasoning.lean#L12)
- inductive [Derives](../ATI/Reconstruction/BeliefReasoning.lean#L20)
- theorem [inference_preserves_truth](../ATI/Reconstruction/BeliefReasoning.lean#L27)
- structure [Beliefs](../ATI/Reconstruction/BeliefReasoning.lean#L38)
- structure [ReasoningStep](../ATI/Reconstruction/BeliefReasoning.lean#L43)
- def [incorporate](../ATI/Reconstruction/BeliefReasoning.lean#L47)
- theorem [recorded_inference_is_a_belief](../ATI/Reconstruction/BeliefReasoning.lean#L50)
- theorem [true_beliefs_remain_true_after_inference](../ATI/Reconstruction/BeliefReasoning.lean#L54)
- theorem [false_belief_is_representable](../ATI/Reconstruction/BeliefReasoning.lean#L64)
- theorem [derived_prerequisite_violation_excludes_selection](../ATI/Reconstruction/BeliefReasoning.lean#L71)

## ATI.Reconstruction.ChoiceFeedbackAudit

直接导入：ATI.Reconstruction.D7Action

- def [outcome](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L18)
- def [succeeds](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L20)
- theorem [succeeds_iff](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L23)
- def [jointTarget](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L33)
- theorem [joint_target_iff](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L36)
- def [selectFor](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L47)
- theorem [selector_attains_when_represented_target_exists](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L51)
- def [Consistent](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L63)
- structure [Solution](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L67)
- theorem [feedback_equation](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L72)
- def [sixSolution](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L88)
- def [nineSolution](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L89)
- theorem [each_solution_has_exactly_one_successful_path](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L91)
- def [feedbackGoal](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L96)
- theorem [solution_respects_goal](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L103)
- theorem [six_solution_checks](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L109)
- theorem [feedback_changes_target_content](../ATI/Reconstruction/ChoiceFeedbackAudit.lean#L123)

## ATI.Reconstruction.ConservativeReflection

直接导入：ATI.Reconstruction.FrontierSafeCertificate

- structure [ContinuationTrace](../ATI/Reconstruction/ConservativeReflection.lean#L21)
- def [traceAmount](../ATI/Reconstruction/ConservativeReflection.lean#L25)
- theorem [list_sum_append](../ATI/Reconstruction/ConservativeReflection.lean#L29)
- structure [ContinuationEmbedding](../ATI/Reconstruction/ConservativeReflection.lean#L35)
- theorem [continuation_embedding_nonloss](../ATI/Reconstruction/ConservativeReflection.lean#L48)
- structure [StrictExtension](../ATI/Reconstruction/ConservativeReflection.lean#L67)
- theorem [strict_extension_gain](../ATI/Reconstruction/ConservativeReflection.lean#L81)
- structure [ConservativeReflection](../ATI/Reconstruction/ConservativeReflection.lean#L102)
- structure [CommonPrefix](../ATI/Reconstruction/ConservativeReflection.lean#L125)
- structure [BranchTrace](../ATI/Reconstruction/ConservativeReflection.lean#L128)
- def [branchAmount](../ATI/Reconstruction/ConservativeReflection.lean#L132)
- theorem [common_prefix_equal_amount](../ATI/Reconstruction/ConservativeReflection.lean#L136)
- theorem [branch_embedding_weak_dominance](../ATI/Reconstruction/ConservativeReflection.lean#L141)
- theorem [branch_strict_extension_dominance](../ATI/Reconstruction/ConservativeReflection.lean#L155)
- structure [StructuralConservativeReflection](../ATI/Reconstruction/ConservativeReflection.lean#L171)
- theorem [structural_continuation_nonloss](../ATI/Reconstruction/ConservativeReflection.lean#L184)
- theorem [structural_common_prefix_equal](../ATI/Reconstruction/ConservativeReflection.lean#L192)
- def [StructuralConservativeReflection.toConservativeReflection](../ATI/Reconstruction/ConservativeReflection.lean#L198)
- def [PStarWeakPreference](../ATI/Reconstruction/ConservativeReflection.lean#L221)
- def [PStarStrictPreference](../ATI/Reconstruction/ConservativeReflection.lean#L224)
- theorem [conservative_reflection_weakly_sound](../ATI/Reconstruction/ConservativeReflection.lean#L227)
- theorem [structural_conservative_reflection_weakly_sound](../ATI/Reconstruction/ConservativeReflection.lean#L236)
- theorem [conservative_reflection_strictly_sound](../ATI/Reconstruction/ConservativeReflection.lean#L258)
- def [conservativeReflectionRule](../ATI/Reconstruction/ConservativeReflection.lean#L270)
- theorem [conservativeReflectionRule_sound](../ATI/Reconstruction/ConservativeReflection.lean#L278)

## ATI.Reconstruction.D7Action

直接导入：ATI.Reconstruction.Facts, ATI.Reconstruction.TargetContentAudit

- structure [Goal](../ATI/Reconstruction/D7Action.lean#L16)
- structure [Decision](../ATI/Reconstruction/D7Action.lean#L21)
- def [Destroys](../ATI/Reconstruction/D7Action.lean#L30)
- def [Respects](../ATI/Reconstruction/D7Action.lean#L37)
- structure [PurposeDominance](../ATI/Reconstruction/D7Action.lean#L45)
- theorem [lower_means_not_selected_under_d7](../ATI/Reconstruction/D7Action.lean#L53)
- def [permissiveGoal](../ATI/Reconstruction/D7Action.lean#L65)
- theorem [all_decisions_respect_trivial_presupposition](../ATI/Reconstruction/D7Action.lean#L70)
- theorem [destroying_means_cannot_be_selected](../ATI/Reconstruction/D7Action.lean#L74)
- theorem [selected_condition_holds_if_prediction_correct](../ATI/Reconstruction/D7Action.lean#L80)
- structure [Interpretation](../ATI/Reconstruction/D7Action.lean#L88)
- theorem [root_cannot_select_destroyer](../ATI/Reconstruction/D7Action.lean#L95)
- theorem [predicted_achievement_prevents_destruction](../ATI/Reconstruction/D7Action.lean#L107)
- def [paths](../ATI/Reconstruction/D7Action.lean#L112)
- def [reachNine](../ATI/Reconstruction/D7Action.lean#L121)
- theorem [reach_nine_excludes_six](../ATI/Reconstruction/D7Action.lean#L126)
- theorem [reach_nine_has_a_witness](../ATI/Reconstruction/D7Action.lean#L131)
- def [diagnosticInterpretation](../ATI/Reconstruction/D7Action.lean#L135)
- def [closureGoal](../ATI/Reconstruction/D7Action.lean#L142)
- theorem [closure_allows_six_under_means_constraint](../ATI/Reconstruction/D7Action.lean#L147)
- theorem [no_necessary_condition_of_old_target_can_reject_six](../ATI/Reconstruction/D7Action.lean#L150)
- def [unfinishedGoal](../ATI/Reconstruction/D7Action.lean#L157)
- def [unfinishedDecision](../ATI/Reconstruction/D7Action.lean#L162)
- theorem [means_constraint_does_not_force_success](../ATI/Reconstruction/D7Action.lean#L169)

## ATI.Reconstruction.DecisionTimePossibility

直接导入：ATI.Reconstruction.PurposeStructure

- structure [DecisionEvent](../ATI/Reconstruction/DecisionTimePossibility.lean#L17)
- def [ObjectivePossibleAt](../ATI/Reconstruction/DecisionTimePossibility.lean#L23)
- def [DecisionRootFamily](../ATI/Reconstruction/DecisionTimePossibility.lean#L27)
- def [RepresentedRootFamily](../ATI/Reconstruction/DecisionTimePossibility.lean#L36)
- def [CompleteRootRepresentation](../ATI/Reconstruction/DecisionTimePossibility.lean#L40)
- structure [DecisionAssessment](../ATI/Reconstruction/DecisionTimePossibility.lean#L45)
- def [ObjectiveRoots](../ATI/Reconstruction/DecisionTimePossibility.lean#L50)
- def [RepresentedRoots](../ATI/Reconstruction/DecisionTimePossibility.lean#L56)
- def [FrozenRootFamily](../ATI/Reconstruction/DecisionTimePossibility.lean#L62)
- theorem [frozen_root_family_ignores_post_choice](../ATI/Reconstruction/DecisionTimePossibility.lean#L68)
- theorem [complete_representation_agrees](../ATI/Reconstruction/DecisionTimePossibility.lean#L73)
- def [ActualContinuation](../ATI/Reconstruction/DecisionTimePossibility.lean#L79)
- structure [PostChoiceHistory](../ATI/Reconstruction/DecisionTimePossibility.lean#L83)
- def [TargetAchieved](../ATI/Reconstruction/DecisionTimePossibility.lean#L89)
- theorem [post_choice_does_not_rewrite_frozen_roots](../ATI/Reconstruction/DecisionTimePossibility.lean#L94)
- def [PhysicalImpossible](../ATI/Reconstruction/DecisionTimePossibility.lean#L100)
- def [NormativelyIncompatible](../ATI/Reconstruction/DecisionTimePossibility.lean#L107)
- structure [ExplicitContradiction](../ATI/Reconstruction/DecisionTimePossibility.lean#L110)
- theorem [normative_incompatibility_does_not_imply_physical_impossibility](../ATI/Reconstruction/DecisionTimePossibility.lean#L117)
- theorem [decision_root_family_choice_invariant](../ATI/Reconstruction/DecisionTimePossibility.lean#L125)
- theorem [objective_possible_does_not_assert_actual_achievement](../ATI/Reconstruction/DecisionTimePossibility.lean#L130)
- theorem [mutually_exclusive_actual_choice](../ATI/Reconstruction/DecisionTimePossibility.lean#L138)

## ATI.Reconstruction.EvidenceUpdate

直接导入：ATI.Reconstruction.WeightNormalization

- def [posterior](../ATI/Reconstruction/EvidenceUpdate.lean#L6)
- def [mass](../ATI/Reconstruction/EvidenceUpdate.lean#L9)
- def [probability](../ATI/Reconstruction/EvidenceUpdate.lean#L12)
- theorem [zero_likelihood_excluded](../ATI/Reconstruction/EvidenceUpdate.lean#L16)
- theorem [supported_evidence_survives](../ATI/Reconstruction/EvidenceUpdate.lean#L20)
- theorem [sequential_evidence_commutes](../ATI/Reconstruction/EvidenceUpdate.lean#L24)
- theorem [uninformative_evidence_preserves_weights](../ATI/Reconstruction/EvidenceUpdate.lean#L30)
- theorem [equal_support_is_one_half](../ATI/Reconstruction/EvidenceUpdate.lean#L36)

## ATI.Reconstruction.FactResponsiveProspective

直接导入：ATI.Reconstruction.ProspectiveDominance, ATI.Reconstruction.BeliefModel, ATI.Reconstruction.EvidenceUpdate

- structure [BinaryOpenSupport](../ATI/Reconstruction/FactResponsiveProspective.lean#L16)
- def [binaryProbability](../ATI/Reconstruction/FactResponsiveProspective.lean#L22)
- theorem [binaryProbability_positive](../ATI/Reconstruction/FactResponsiveProspective.lean#L28)
- theorem [binaryProbability_below_one](../ATI/Reconstruction/FactResponsiveProspective.lean#L32)
- structure [BinaryLikelihood](../ATI/Reconstruction/FactResponsiveProspective.lean#L38)
- def [updateBinary](../ATI/Reconstruction/FactResponsiveProspective.lean#L44)
- theorem [updateBinary_preserves_open_support](../ATI/Reconstruction/FactResponsiveProspective.lean#L51)
- structure [UpdateState](../ATI/Reconstruction/FactResponsiveProspective.lean#L57)
- def [posterior](../ATI/Reconstruction/FactResponsiveProspective.lean#L64)
- def [advance](../ATI/Reconstruction/FactResponsiveProspective.lean#L68)
- theorem [posterior_preserves_case_domain](../ATI/Reconstruction/FactResponsiveProspective.lean#L71)
- theorem [posterior_preserves_root_purpose](../ATI/Reconstruction/FactResponsiveProspective.lean#L75)
- theorem [positive_support_survives_update](../ATI/Reconstruction/FactResponsiveProspective.lean#L78)
- theorem [sequential_updates_commute](../ATI/Reconstruction/FactResponsiveProspective.lean#L86)

## ATI.Reconstruction.FaithfulPursuit

直接导入：ATI.Reconstruction.InformationConvergence, ATI.Reconstruction.SubjectiveEvaluation

- structure [PurposeIdentity](../ATI/Reconstruction/FaithfulPursuit.lean#L9)
- structure [Pursuit](../ATI/Reconstruction/FaithfulPursuit.lean#L12)
- def [FaithfulDuring](../ATI/Reconstruction/FaithfulPursuit.lean#L22)
- theorem [probability_does_not_change_target](../ATI/Reconstruction/FaithfulPursuit.lean#L30)
- theorem [corrected_prediction_persists](../ATI/Reconstruction/FaithfulPursuit.lean#L36)
- theorem [corrected_argmax_persists](../ATI/Reconstruction/FaithfulPursuit.lean#L47)
- def [amount](../ATI/Reconstruction/FaithfulPursuit.lean#L63)
- def [accurate](../ATI/Reconstruction/FaithfulPursuit.lean#L65)
- def [pursuit](../ATI/Reconstruction/FaithfulPursuit.lean#L70)
- theorem [faithful_and_fully_correct](../ATI/Reconstruction/FaithfulPursuit.lean#L78)
- theorem [faithful_predicate_does_not_constrain_amount_order](../ATI/Reconstruction/FaithfulPursuit.lean#L90)

## ATI.Reconstruction.FiniteProbabilityQ

直接导入：Mathlib.Tactic.Ring

- structure [Mixture](../ATI/Reconstruction/FiniteProbabilityQ.lean#L9)
- def [expected](../ATI/Reconstruction/FiniteProbabilityQ.lean#L12)
- theorem [foldl_add_zero](../ATI/Reconstruction/FiniteProbabilityQ.lean#L15)
- structure [PureEvaluator](../ATI/Reconstruction/FiniteProbabilityQ.lean#L37)
- theorem [evaluator_eq_expected_list](../ATI/Reconstruction/FiniteProbabilityQ.lean#L43)
- theorem [evaluator_eq_expected](../ATI/Reconstruction/FiniteProbabilityQ.lean#L55)
- theorem [expected_empty](../ATI/Reconstruction/FiniteProbabilityQ.lean#L59)
- theorem [expected_cons](../ATI/Reconstruction/FiniteProbabilityQ.lean#L63)
- theorem [expected_append](../ATI/Reconstruction/FiniteProbabilityQ.lean#L70)
- theorem [deterministic_expected](../ATI/Reconstruction/FiniteProbabilityQ.lean#L88)

## ATI.Reconstruction.FirstOrderPolicy

直接导入：ATI.Reconstruction.ProspectiveDominance, Mathlib.Data.Rat.BigOperators, Mathlib.Algebra.BigOperators.Group.Finset.Basic, Mathlib.Data.Fintype.BigOperators, Mathlib.Tactic.Linarith, Mathlib.Tactic.Ring, Mathlib.Tactic.NormNum

- structure [PropositionProbability](../ATI/Reconstruction/FirstOrderPolicy.lean#L23)
- structure [OutcomeModel](../ATI/Reconstruction/FirstOrderPolicy.lean#L29)
- structure [OpenEpistemicSupport](../ATI/Reconstruction/FirstOrderPolicy.lean#L36)
- structure [FactualCorrigibility](../ATI/Reconstruction/FirstOrderPolicy.lean#L47)
- structure [PureQEvaluator](../ATI/Reconstruction/FirstOrderPolicy.lean#L58)
- theorem [pureQEvaluator_eq_expectation](../ATI/Reconstruction/FirstOrderPolicy.lean#L71)
- def [qhat](../ATI/Reconstruction/FirstOrderPolicy.lean#L84)
- theorem [qhat_eq_conditional_expectedQ](../ATI/Reconstruction/FirstOrderPolicy.lean#L87)
- structure [PStarCompleteEstimate](../ATI/Reconstruction/FirstOrderPolicy.lean#L94)
- def [StrictlyBetter](../ATI/Reconstruction/FirstOrderPolicy.lean#L100)
- structure [ChoicePolicy](../ATI/Reconstruction/FirstOrderPolicy.lean#L104)
- def [Supported](../ATI/Reconstruction/FirstOrderPolicy.lean#L109)
- def [transferWeight](../ATI/Reconstruction/FirstOrderPolicy.lean#L113)
- theorem [transfer_weight_sum](../ATI/Reconstruction/FirstOrderPolicy.lean#L117)
- structure [PolicyAdjustability](../ATI/Reconstruction/FirstOrderPolicy.lean#L124)
- def [policyValue](../ATI/Reconstruction/FirstOrderPolicy.lean#L133)
- theorem [policy_value_eq_pureQ_mixture](../ATI/Reconstruction/FirstOrderPolicy.lean#L137)
- theorem [transfer_policy_value](../ATI/Reconstruction/FirstOrderPolicy.lean#L144)
- theorem [transfer_to_strictly_better_increases_policy_value](../ATI/Reconstruction/FirstOrderPolicy.lean#L154)
- structure [PolicyDominance](../ATI/Reconstruction/FirstOrderPolicy.lean#L166)
- structure [PolicyValueFidelity](../ATI/Reconstruction/FirstOrderPolicy.lean#L175)
- theorem [governed_policy_no_inferior_mass](../ATI/Reconstruction/FirstOrderPolicy.lean#L184)
- def [MaximalMeans](../ATI/Reconstruction/FirstOrderPolicy.lean#L206)
- theorem [governed_policy_support_subset_argmax](../ATI/Reconstruction/FirstOrderPolicy.lean#L209)
- theorem [governed_policy_unique_max_probability_one](../ATI/Reconstruction/FirstOrderPolicy.lean#L225)
- def [sixNineOutcomeModel](../ATI/Reconstruction/FirstOrderPolicy.lean#L253)
- theorem [six_nine_conditional_values](../ATI/Reconstruction/FirstOrderPolicy.lean#L262)
- theorem [six_nine_pstar_policy_selects_nine_with_probability_one](../ATI/Reconstruction/FirstOrderPolicy.lean#L270)
- theorem [conditional_model_alone_allows_inferior_policy_mass](../ATI/Reconstruction/FirstOrderPolicy.lean#L300)
- theorem [coherent_prediction_can_be_factually_wrong](../ATI/Reconstruction/FirstOrderPolicy.lean#L317)
- theorem [epistemic_open_support_with_deterministic_policy](../ATI/Reconstruction/FirstOrderPolicy.lean#L325)
- theorem [tied_maxima_allow_mixed_policy](../ATI/Reconstruction/FirstOrderPolicy.lean#L344)

## ATI.Reconstruction.FirstOrderPolicyD7

直接导入：ATI.Reconstruction.FirstOrderPolicy, ATI.Reconstruction.PurposeStructure

- structure [PolicyDecisionRepresentation](../ATI/Reconstruction/FirstOrderPolicyD7.lean#L18)
- def [full_d7_of_governs](../ATI/Reconstruction/FirstOrderPolicyD7.lean#L40)
- def [policyDominanceOfGoverns](../ATI/Reconstruction/FirstOrderPolicyD7.lean#L56)
- theorem [governed_policy_support_subset_argmax](../ATI/Reconstruction/FirstOrderPolicyD7.lean#L77)
- theorem [governed_unique_max_probability_one](../ATI/Reconstruction/FirstOrderPolicyD7.lean#L89)
- def [bareModel](../ATI/Reconstruction/FirstOrderPolicyD7.lean#L108)
- def [barePurpose](../ATI/Reconstruction/FirstOrderPolicyD7.lean#L114)
- theorem [governs_but_inferior_policy_mass_is_possible](../ATI/Reconstruction/FirstOrderPolicyD7.lean#L121)

## ATI.Reconstruction.FixedPurposeSemantics

直接导入：ATI.Reconstruction.D7Action

- structure [Target](../ATI/Reconstruction/FixedPurposeSemantics.lean#L17)
- def [Recorded](../ATI/Reconstruction/FixedPurposeSemantics.lean#L20)
- def [SameTarget](../ATI/Reconstruction/FixedPurposeSemantics.lean#L24)
- theorem [same_target_preserves_record](../ATI/Reconstruction/FixedPurposeSemantics.lean#L27)
- theorem [record_equivalence_recovers_target_with_coverage](../ATI/Reconstruction/FixedPurposeSemantics.lean#L35)
- def [atLeastSix](../ATI/Reconstruction/FixedPurposeSemantics.lean#L45)
- def [atLeastNine](../ATI/Reconstruction/FixedPurposeSemantics.lean#L46)
- def [observedPrefix](../ATI/Reconstruction/FixedPurposeSemantics.lean#L49)
- theorem [same_record_does_not_mean_same_target](../ATI/Reconstruction/FixedPurposeSemantics.lean#L51)
- theorem [zero_nine_record_loses_distinction](../ATI/Reconstruction/FixedPurposeSemantics.lean#L66)
- theorem [no_recovery_from_record_alone](../ATI/Reconstruction/FixedPurposeSemantics.lean#L76)
- structure [Established](../ATI/Reconstruction/FixedPurposeSemantics.lean#L92)
- structure [Governed](../ATI/Reconstruction/FixedPurposeSemantics.lean#L102)
- theorem [established_is_required](../ATI/Reconstruction/FixedPurposeSemantics.lean#L113)
- theorem [fixed_purpose_excludes_action](../ATI/Reconstruction/FixedPurposeSemantics.lean#L124)
- def [standingConclusion](../ATI/Reconstruction/FixedPurposeSemantics.lean#L136)

## ATI.Reconstruction.FrontierNonAnticipation

直接导入：ATI.Reconstruction.HistoricalFrontier

- structure [Frame](../ATI/Reconstruction/FrontierNonAnticipation.lean#L6)
- theorem [object_disc_le_frontier](../ATI/Reconstruction/FrontierNonAnticipation.lean#L12)
- theorem [cannot_be_outside_frontier](../ATI/Reconstruction/FrontierNonAnticipation.lean#L19)

## ATI.Reconstruction.FrontierSafeCertificate

直接导入：ATI.Reconstruction.FrontierNonAnticipation

- structure [SafeEvidence](../ATI/Reconstruction/FrontierSafeCertificate.lean#L9)
- def [FrontierSafeAt](../ATI/Reconstruction/FrontierSafeCertificate.lean#L19)
- inductive [CertificateConclusion](../ATI/Reconstruction/FrontierSafeCertificate.lean#L24)
- structure [ReflectionCertificate](../ATI/Reconstruction/FrontierSafeCertificate.lean#L29)
- def [CertificatePrefers](../ATI/Reconstruction/FrontierSafeCertificate.lean#L34)
- def [CertificateUnresolved](../ATI/Reconstruction/FrontierSafeCertificate.lean#L42)
- structure [CertificateRule](../ATI/Reconstruction/FrontierSafeCertificate.lean#L47)
- def [Applies](../ATI/Reconstruction/FrontierSafeCertificate.lean#L51)
- def [PStarPreference](../ATI/Reconstruction/FrontierSafeCertificate.lean#L57)
- def [SoundForPStar](../ATI/Reconstruction/FrontierSafeCertificate.lean#L59)
- theorem [sound_rule_yields_pstar_preference](../ATI/Reconstruction/FrontierSafeCertificate.lean#L69)
- theorem [sound_rule_yields_act_preference](../ATI/Reconstruction/FrontierSafeCertificate.lean#L80)
- theorem [safe_evidence_outside_frontier_not_object_prediction](../ATI/Reconstruction/FrontierSafeCertificate.lean#L91)
- theorem [object_prediction_breaks_frontier_safety](../ATI/Reconstruction/FrontierSafeCertificate.lean#L99)
- theorem [unresolved_has_no_certificate_preference](../ATI/Reconstruction/FrontierSafeCertificate.lean#L108)

## ATI.Reconstruction.FrontierSafeProspectiveEvaluation

直接导入：无显式导入

- structure [Frame](../ATI/Reconstruction/FrontierSafeProspectiveEvaluation.lean#L10)
- def [Prefers](../ATI/Reconstruction/FrontierSafeProspectiveEvaluation.lean#L16)
- structure [Safety](../ATI/Reconstruction/FrontierSafeProspectiveEvaluation.lean#L19)
- theorem [certificate_does_not_create_object_prediction](../ATI/Reconstruction/FrontierSafeProspectiveEvaluation.lean#L25)
- theorem [strict_certificate_preference](../ATI/Reconstruction/FrontierSafeProspectiveEvaluation.lean#L32)

## ATI.Reconstruction.FullAmountChain

直接导入：ATI.Reconstruction.FirstOrderPolicy, Mathlib.Algebra.Order.Field.Basic, Mathlib.Data.Finset.Max

- def [RefersToActual](../ATI/Reconstruction/FullAmountChain.lean#L111)
- def [OneReality](../ATI/Reconstruction/FullAmountChain.lean#L117)
- theorem [refersToActual_of_one_reality](../ATI/Reconstruction/FullAmountChain.lean#L129)
- theorem [means_invariance](../ATI/Reconstruction/FullAmountChain.lean#L135)
- theorem [varying_reading_not_actual](../ATI/Reconstruction/FullAmountChain.lean#L142)
- theorem [weak_reading_not_actual](../ATI/Reconstruction/FullAmountChain.lean#L147)
- theorem [weak_reading_faithful_iff](../ATI/Reconstruction/FullAmountChain.lean#L160)
- theorem [station_ties_although_M_differs](../ATI/Reconstruction/FullAmountChain.lean#L175)
- theorem [sum_map_mul_const](../ATI/Reconstruction/FullAmountChain.lean#L185)
- theorem [estimate_of_constant](../ATI/Reconstruction/FullAmountChain.lean#L193)
- theorem [ratio_ranking_eq_qhat_ranking](../ATI/Reconstruction/FullAmountChain.lean#L204)
- theorem [six_nine_ratio_ranks_nine](../ATI/Reconstruction/FullAmountChain.lean#L211)
- def [Reaches](../ATI/Reconstruction/FullAmountChain.lean#L223)
- def [BinarySelfConsistent](../ATI/Reconstruction/FullAmountChain.lean#L227)
- theorem [binary_two_fixed_points](../ATI/Reconstruction/FullAmountChain.lean#L235)
- def [RatioSelfConsistent](../ATI/Reconstruction/FullAmountChain.lean#L244)
- theorem [ratio_self_consistent_unique](../ATI/Reconstruction/FullAmountChain.lean#L247)
- theorem [ratio_self_consistent_iff_max](../ATI/Reconstruction/FullAmountChain.lean#L261)
- theorem [ratio_self_consistent_exists](../ATI/Reconstruction/FullAmountChain.lean#L279)
- theorem [six_not_ratio_self_consistent](../ATI/Reconstruction/FullAmountChain.lean#L285)
- def [PassesPeakTest](../ATI/Reconstruction/FullAmountChain.lean#L302)
- theorem [positive_passes_peak_test](../ATI/Reconstruction/FullAmountChain.lean#L306)
- theorem [reverse_fails_peak_test](../ATI/Reconstruction/FullAmountChain.lean#L312)
- def [exactBinary](../ATI/Reconstruction/FullAmountChain.lean#L395)
- theorem [exact_binary_not_F_invariant](../ATI/Reconstruction/FullAmountChain.lean#L400)
- theorem [ratio_F_invariant](../ATI/Reconstruction/FullAmountChain.lean#L411)
- theorem [reversed_ratio_F_invariant](../ATI/Reconstruction/FullAmountChain.lean#L417)
- theorem [window_amount_eq_total](../ATI/Reconstruction/FullAmountChain.lean#L466)
- def [contentRule](../ATI/Reconstruction/FullAmountChain.lean#L473)
- def [SameRule](../ATI/Reconstruction/FullAmountChain.lean#L479)
- theorem [pstar_qhat_eq_expected_window_M](../ATI/Reconstruction/FullAmountChain.lean#L483)
- theorem [pstar_qhat_eq_expected_M](../ATI/Reconstruction/FullAmountChain.lean#L491)
- def [expectedM](../ATI/Reconstruction/FullAmountChain.lean#L540)
- def [expectedChiM](../ATI/Reconstruction/FullAmountChain.lean#L543)
- theorem [expectedChiM_le](../ATI/Reconstruction/FullAmountChain.lean#L546)
- theorem [expectedChiM_eq_expectedM_iff](../ATI/Reconstruction/FullAmountChain.lean#L564)
- theorem [expectedChiM_eq_of_certain_success](../ATI/Reconstruction/FullAmountChain.lean#L610)

## ATI.Reconstruction.FullInformationAudit

直接导入：ATI.Reconstruction.SubjectiveEvaluation

- structure [ActualWeightRule](../ATI/Reconstruction/FullInformationAudit.lean#L7)
- def [weightedSum](../ATI/Reconstruction/FullInformationAudit.lean#L11)
- theorem [actual_plus_remaining](../ATI/Reconstruction/FullInformationAudit.lean#L15)
- theorem [equals_actual_iff_remaining_zero](../ATI/Reconstruction/FullInformationAudit.lean#L24)
- theorem [approved_A_characterization](../ATI/Reconstruction/FullInformationAudit.lean#L32)
- theorem [actual_weight_one_alone_insufficient](../ATI/Reconstruction/FullInformationAudit.lean#L41)
- theorem [known_failure_has_zero_purpose_amount](../ATI/Reconstruction/FullInformationAudit.lean#L47)
- structure [FullInformationWeights](../ATI/Reconstruction/FullInformationAudit.lean#L52)
- def [scenarioList](../ATI/Reconstruction/FullInformationAudit.lean#L59)
- theorem [remaining_contribution_zero](../ATI/Reconstruction/FullInformationAudit.lean#L63)
- theorem [full_information_expectation_eq_actual](../ATI/Reconstruction/FullInformationAudit.lean#L79)
- theorem [full_information_purpose_expectation](../ATI/Reconstruction/FullInformationAudit.lean#L91)
- theorem [subjectiveValue_of_canonical_full_information](../ATI/Reconstruction/FullInformationAudit.lean#L104)

## ATI.Reconstruction.GeneratedPStarClosure

直接导入：ATI.Reconstruction.PurposeT19, ATI.Reconstruction.FactualPurposeQuantity

- theorem [numeric_target_iff_joint_realization](../ATI/Reconstruction/GeneratedPStarClosure.lean#L22)
- theorem [numeric_target_of_common_terminal](../ATI/Reconstruction/GeneratedPStarClosure.lean#L38)
- inductive [GeneratedGoal](../ATI/Reconstruction/GeneratedPStarClosure.lean#L71)
- def [pStarPurpose](../ATI/Reconstruction/GeneratedPStarClosure.lean#L86)
- theorem [pStarPurpose_identity](../ATI/Reconstruction/GeneratedPStarClosure.lean#L89)
- def [generatedGoalPurpose](../ATI/Reconstruction/GeneratedPStarClosure.lean#L95)
- theorem [pStar_goal_denotes_numericPurpose](../ATI/Reconstruction/GeneratedPStarClosure.lean#L99)
- def [pStarEpisode](../ATI/Reconstruction/GeneratedPStarClosure.lean#L106)
- def [UpdatedRoot](../ATI/Reconstruction/GeneratedPStarClosure.lean#L111)
- theorem [pStar_in_updated_roots](../ATI/Reconstruction/GeneratedPStarClosure.lean#L115)
- def [UpdatedEligible](../ATI/Reconstruction/GeneratedPStarClosure.lean#L120)
- theorem [updated_eligible_iff_root_and_possible](../ATI/Reconstruction/GeneratedPStarClosure.lean#L128)
- def [UpdatedJoint](../ATI/Reconstruction/GeneratedPStarClosure.lean#L142)
- theorem [updated_joint_iff_old_and_conditional_star](../ATI/Reconstruction/GeneratedPStarClosure.lean#L152)
- theorem [updated_joint_iff_original_target](../ATI/Reconstruction/GeneratedPStarClosure.lean#L174)
- theorem [updated_joint_iff_old_joint](../ATI/Reconstruction/GeneratedPStarClosure.lean#L191)
- theorem [pStar_possible_by_self_inclusion](../ATI/Reconstruction/GeneratedPStarClosure.lean#L205)
- theorem [member_le_foldr_max](../ATI/Reconstruction/GeneratedPStarClosure.lean#L220)
- theorem [base_le_foldr_max](../ATI/Reconstruction/GeneratedPStarClosure.lean#L229)
- def [finiteClosureCutoff](../ATI/Reconstruction/GeneratedPStarClosure.lean#L237)
- theorem [finite_old_closure_implies_pstar_possible](../ATI/Reconstruction/GeneratedPStarClosure.lean#L249)
- theorem [finite_old_closure_implies_pstar_indicator_one](../ATI/Reconstruction/GeneratedPStarClosure.lean#L283)
- theorem [pStar_eligible_of_finite_old_closure](../ATI/Reconstruction/GeneratedPStarClosure.lean#L309)
- theorem [updated_eligible_nonempty_of_finite_old_closure](../ATI/Reconstruction/GeneratedPStarClosure.lean#L335)

## ATI.Reconstruction.HistoricalFrontier

直接导入：ATI.Reconstruction.PredictionCut

- def [listMax](../ATI/Reconstruction/HistoricalFrontier.lean#L12)
- theorem [le_listMax](../ATI/Reconstruction/HistoricalFrontier.lean#L16)
- theorem [listMax_mem_of_ne_nil](../ATI/Reconstruction/HistoricalFrontier.lean#L28)
- def [maxPast](../ATI/Reconstruction/HistoricalFrontier.lean#L48)
- theorem [direct_le_maxPast](../ATI/Reconstruction/HistoricalFrontier.lean#L52)
- theorem [maxPast_monotone](../ATI/Reconstruction/HistoricalFrontier.lean#L59)
- structure [Frame](../ATI/Reconstruction/HistoricalFrontier.lean#L72)
- structure [FiniteRecord](../ATI/Reconstruction/HistoricalFrontier.lean#L82)
- def [FiniteRecord.toFrame](../ATI/Reconstruction/HistoricalFrontier.lean#L88)
- def [DirectFrontier](../ATI/Reconstruction/HistoricalFrontier.lean#L106)
- def [FiniteRecord.radius](../ATI/Reconstruction/HistoricalFrontier.lean#L111)
- theorem [FiniteRecord.direct_eq_time_add_radius](../ATI/Reconstruction/HistoricalFrontier.lean#L115)
- def [HistoricalFrontier](../ATI/Reconstruction/HistoricalFrontier.lean#L121)
- theorem [modeled_cut_le_frontier](../ATI/Reconstruction/HistoricalFrontier.lean#L124)
- theorem [modeled_cut_le_direct_frontier](../ATI/Reconstruction/HistoricalFrontier.lean#L131)
- theorem [direct_frontier_le_historical_frontier](../ATI/Reconstruction/HistoricalFrontier.lean#L137)
- theorem [frontier_monotone](../ATI/Reconstruction/HistoricalFrontier.lean#L142)

## ATI.Reconstruction.InformationConvergence

直接导入：无显式导入

- def [distance](../ATI/Reconstruction/InformationConvergence.lean#L10)
- structure [InformationModel](../ATI/Reconstruction/InformationConvergence.lean#L12)
- def [InformationSufficient](../ATI/Reconstruction/InformationConvergence.lean#L19)
- def [EventuallyEqual](../ATI/Reconstruction/InformationConvergence.lean#L23)
- theorem [distance_eq_zero_iff](../ATI/Reconstruction/InformationConvergence.lean#L26)
- theorem [sufficient_implies_exact](../ATI/Reconstruction/InformationConvergence.lean#L33)
- theorem [sufficient_persists](../ATI/Reconstruction/InformationConvergence.lean#L38)
- theorem [exact_at_sufficient_implies_eventual](../ATI/Reconstruction/InformationConvergence.lean#L62)
- theorem [information_error_is_zero_at_sufficient](../ATI/Reconstruction/InformationConvergence.lean#L72)
- structure [SubjectivePurposeAmount](../ATI/Reconstruction/InformationConvergence.lean#L80)
- def [PurposeInformationSufficient](../ATI/Reconstruction/InformationConvergence.lean#L87)
- theorem [seprob_equals_fact_at_sufficient](../ATI/Reconstruction/InformationConvergence.lean#L91)
- theorem [purpose_error_nonincreasing](../ATI/Reconstruction/InformationConvergence.lean#L96)

## ATI.Reconstruction.ModelToken

直接导入：无显式导入

- structure [Token](../ATI/Reconstruction/ModelToken.lean#L4)
- def [Models](../ATI/Reconstruction/ModelToken.lean#L11)
- theorem [models_realized](../ATI/Reconstruction/ModelToken.lean#L14)
- theorem [models_nontrivial](../ATI/Reconstruction/ModelToken.lean#L17)

## ATI.Reconstruction.NineSixCognition

直接导入：ATI.Reconstruction.PurposeSelfReference, ATI.Reconstruction.ProspectiveChoice, ATI.Reconstruction.TerminalDecision

- abbrev [Action](../ATI/Reconstruction/NineSixCognition.lean#L15)
- inductive [Stage](../ATI/Reconstruction/NineSixCognition.lean#L17)
- inductive [CognitiveToken](../ATI/Reconstruction/NineSixCognition.lean#L18)
- def [amount](../ATI/Reconstruction/NineSixCognition.lean#L23)
- structure [Snapshot](../ATI/Reconstruction/NineSixCognition.lean#L26)
- def [beforeChoice](../ATI/Reconstruction/NineSixCognition.lean#L31)
- def [atEvaluation](../ATI/Reconstruction/NineSixCognition.lean#L32)
- def [resultOf](../ATI/Reconstruction/NineSixCognition.lean#L33)
- def [tokenPresent](../ATI/Reconstruction/NineSixCognition.lean#L36)
- def [model](../ATI/Reconstruction/NineSixCognition.lean#L41)
- def [occurred](../ATI/Reconstruction/NineSixCognition.lean#L51)
- structure [ReferenceEvidence](../ATI/Reconstruction/NineSixCognition.lean#L56)
- theorem [first_step_references_own_purpose](../ATI/Reconstruction/NineSixCognition.lean#L61)
- theorem [same_purpose_read_before_either_conditional](../ATI/Reconstruction/NineSixCognition.lean#L64)
- theorem [no_selection_before_reference_finishes](../ATI/Reconstruction/NineSixCognition.lean#L71)
- theorem [d7_uses_the_actual_representation_stage](../ATI/Reconstruction/NineSixCognition.lean#L76)
- theorem [conditionals_are_cognitive_facts_not_occurrences](../ATI/Reconstruction/NineSixCognition.lean#L79)
- theorem [conditional_amount_is_correct](../ATI/Reconstruction/NineSixCognition.lean#L88)
- theorem [only_selected_referent_occurs](../ATI/Reconstruction/NineSixCognition.lean#L92)
- abbrev [BranchEvent](../ATI/Reconstruction/NineSixCognition.lean#L104)
- def [actualBranchHistory](../ATI/Reconstruction/NineSixCognition.lean#L106)
- def [BranchOccurs](../ATI/Reconstruction/NineSixCognition.lean#L110)
- theorem [actual_branch_event_has_selected_tag](../ATI/Reconstruction/NineSixCognition.lean#L113)
- theorem [single_choice_history_excludes_joint_branches](../ATI/Reconstruction/NineSixCognition.lean#L119)
- theorem [exclusive_paths_cannot_both_occur_in_one_history](../ATI/Reconstruction/NineSixCognition.lean#L129)
- theorem [nine_history_has_only_nine_branch](../ATI/Reconstruction/NineSixCognition.lean#L136)
- theorem [six_history_has_only_six_branch](../ATI/Reconstruction/NineSixCognition.lean#L147)
- theorem [cognitive_prefix_does_not_determine_choice](../ATI/Reconstruction/NineSixCognition.lean#L160)
- theorem [fixed_purpose_self_inference](../ATI/Reconstruction/NineSixCognition.lean#L168)
- theorem [normative_exclusion_then_factual_classification](../ATI/Reconstruction/NineSixCognition.lean#L182)
- theorem [terminal_goal_excludes_six](../ATI/Reconstruction/NineSixCognition.lean#L193)
- theorem [terminal_goal_determines_actual_choice](../ATI/Reconstruction/NineSixCognition.lean#L208)

## ATI.Reconstruction.NineSixDecisionTest

直接导入：ATI.Reconstruction.DecisionTimePossibility, ATI.Reconstruction.ReachabilityTruth, ATI.Reconstruction.GoalProgress, ATI.Reconstruction.Models, ATI.Reconstruction.NoExtraOutcomeOntology, ATI.Reconstruction.NumericClosure

- inductive [Action](../ATI/Reconstruction/NineSixDecisionTest.lean#L16)
- def [amount](../ATI/Reconstruction/NineSixDecisionTest.lean#L21)
- structure [ConditionalWindow](../ATI/Reconstruction/NineSixDecisionTest.lean#L27)
- def [branchWindow](../ATI/Reconstruction/NineSixDecisionTest.lean#L31)
- def [locallyComplete](../ATI/Reconstruction/NineSixDecisionTest.lean#L35)
- theorem [both_separate_windows_are_complete](../ATI/Reconstruction/NineSixDecisionTest.lean#L38)
- theorem [local_completion_does_not_exclude_six](../ATI/Reconstruction/NineSixDecisionTest.lean#L42)
- theorem [local_completion_does_not_compare_amounts](../ATI/Reconstruction/NineSixDecisionTest.lean#L47)
- def [legal](../ATI/Reconstruction/NineSixDecisionTest.lean#L51)
- def [fixedTarget](../ATI/Reconstruction/NineSixDecisionTest.lean#L53)
- def [decisionRoots](../ATI/Reconstruction/NineSixDecisionTest.lean#L55)
- def [actualOutcome](../ATI/Reconstruction/NineSixDecisionTest.lean#L57)
- def [actualAchieved](../ATI/Reconstruction/NineSixDecisionTest.lean#L60)
- theorem [nine_objectively_reachable](../ATI/Reconstruction/NineSixDecisionTest.lean#L63)
- theorem [six_objectively_reachable](../ATI/Reconstruction/NineSixDecisionTest.lean#L66)
- theorem [both_roots_are_fixed_at_decision](../ATI/Reconstruction/NineSixDecisionTest.lean#L69)
- theorem [fixed_target_accepts_nine](../ATI/Reconstruction/NineSixDecisionTest.lean#L73)
- theorem [fixed_target_rejects_six](../ATI/Reconstruction/NineSixDecisionTest.lean#L76)
- theorem [six_is_normatively_incompatible](../ATI/Reconstruction/NineSixDecisionTest.lean#L79)
- theorem [choosing_six_does_not_rewrite_decision_roots](../ATI/Reconstruction/NineSixDecisionTest.lean#L83)
- theorem [after_choosing_six_nine_is_not_actual](../ATI/Reconstruction/NineSixDecisionTest.lean#L87)
- theorem [after_choosing_six_nine_is_not_achieved](../ATI/Reconstruction/NineSixDecisionTest.lean#L91)
- def [terminallyCompliant](../ATI/Reconstruction/NineSixDecisionTest.lean#L97)
- theorem [terminal_compliance_excludes_six](../ATI/Reconstruction/NineSixDecisionTest.lean#L99)
- theorem [six_cannot_be_selected_under_fixed_target](../ATI/Reconstruction/NineSixDecisionTest.lean#L106)
- def [requiredEvent](../ATI/Reconstruction/NineSixDecisionTest.lean#L114)
- def [closureEvents](../ATI/Reconstruction/NineSixDecisionTest.lean#L116)
- def [closureDone](../ATI/Reconstruction/NineSixDecisionTest.lean#L124)
- def [closureRepresentation](../ATI/Reconstruction/NineSixDecisionTest.lean#L129)
- theorem [closure_representation_accepts_nine](../ATI/Reconstruction/NineSixDecisionTest.lean#L147)
- theorem [closure_representation_rejects_six](../ATI/Reconstruction/NineSixDecisionTest.lean#L152)
- theorem [closure_bridge_proves_nine_and_six](../ATI/Reconstruction/NineSixDecisionTest.lean#L164)
- def [choiceModel](../ATI/Reconstruction/NineSixDecisionTest.lean#L168)
- theorem [choice_model_has_unique_actual_selection](../ATI/Reconstruction/NineSixDecisionTest.lean#L176)
- theorem [target_iff_argmax_for_nine_six](../ATI/Reconstruction/NineSixDecisionTest.lean#L180)
- theorem [argmax_selects_nine](../ATI/Reconstruction/NineSixDecisionTest.lean#L186)
- theorem [argmax_rejects_six](../ATI/Reconstruction/NineSixDecisionTest.lean#L191)
- def [closedOutcomeDomain](../ATI/Reconstruction/NineSixDecisionTest.lean#L197)
- theorem [nine_six_have_no_extra_outcome_ontology](../ATI/Reconstruction/NineSixDecisionTest.lean#L209)
- def [numericClosure](../ATI/Reconstruction/NineSixDecisionTest.lean#L215)
- theorem [six_is_incomplete_under_numeric_closure](../ATI/Reconstruction/NineSixDecisionTest.lean#L224)
- theorem [numeric_closure_target_is_argmax](../ATI/Reconstruction/NineSixDecisionTest.lean#L229)
- def [nineEventRequired](../ATI/Reconstruction/NineSixDecisionTest.lean#L242)
- def [nineEventEnumeration](../ATI/Reconstruction/NineSixDecisionTest.lean#L244)
- def [nineEventDone](../ATI/Reconstruction/NineSixDecisionTest.lean#L252)
- def [nineEventCandidateAmount](../ATI/Reconstruction/NineSixDecisionTest.lean#L256)
- def [nineEventRepresentation](../ATI/Reconstruction/NineSixDecisionTest.lean#L260)
- theorem [candidate_amount_eq_t19_event_progress](../ATI/Reconstruction/NineSixDecisionTest.lean#L290)
- theorem [nine_event_candidate_amount_nine](../ATI/Reconstruction/NineSixDecisionTest.lean#L295)
- theorem [nine_event_candidate_amount_six](../ATI/Reconstruction/NineSixDecisionTest.lean#L299)
- theorem [nine_event_representation_accepts_nine_and_rejects_six](../ATI/Reconstruction/NineSixDecisionTest.lean#L303)

## ATI.Reconstruction.NineSixT19Source

直接导入：ATI.Reconstruction.NineSixCognition, ATI.Reconstruction.PurposeT19

- structure [Certified](../ATI/Reconstruction/NineSixT19Source.lean#L17)
- def [fromNumeric](../ATI/Reconstruction/NineSixT19Source.lean#L25)
- theorem [certified_terminal_choice](../ATI/Reconstruction/NineSixT19Source.lean#L44)

## ATI.Reconstruction.NoExtraOutcomeOntology

直接导入：ATI.Reconstruction.PurposeStructure

- structure [ClosedOutcomeDomain](../ATI/Reconstruction/NoExtraOutcomeOntology.lean#L17)
- def [SameDomainPredictions](../ATI/Reconstruction/NoExtraOutcomeOntology.lean#L26)
- theorem [predicted_results_have_no_extra_world](../ATI/Reconstruction/NoExtraOutcomeOntology.lean#L29)
- theorem [domain_objects_are_actual_or_predicted](../ATI/Reconstruction/NoExtraOutcomeOntology.lean#L34)

## ATI.Reconstruction.NonVacuity

直接导入：ATI.Reconstruction.WeakDominanceRegression

- structure [Family](../ATI/Reconstruction/NonVacuity.lean#L35)
- def [NonVacuous](../ATI/Reconstruction/NonVacuity.lean#L41)
- def [WeakEverywhere](../ATI/Reconstruction/NonVacuity.lean#L46)
- theorem [weak_not_nonvacuous](../ATI/Reconstruction/NonVacuity.lean#L51)
- theorem [nonvacuous_excludes_weak](../ATI/Reconstruction/NonVacuity.lean#L57)
- def [PreChoiceStandard](../ATI/Reconstruction/NonVacuity.lean#L64)
- theorem [standard_agrees_on_equal_context](../ATI/Reconstruction/NonVacuity.lean#L70)
- structure [D7NV](../ATI/Reconstruction/NonVacuity.lean#L79)
- structure [Terminal](../ATI/Reconstruction/NonVacuity.lean#L92)
- def [ownFull](../ATI/Reconstruction/NonVacuity.lean#L96)
- def [WeakPStarTarget](../ATI/Reconstruction/NonVacuity.lean#L99)
- theorem [weak_pstar_target_always](../ATI/Reconstruction/NonVacuity.lean#L101)
- theorem [weak_pstar_fails_nonvacuity](../ATI/Reconstruction/NonVacuity.lean#L106)
- theorem [no_d7nv_weak_pstar](../ATI/Reconstruction/NonVacuity.lean#L118)
- def [inertFamily](../ATI/Reconstruction/NonVacuity.lean#L128)
- theorem [inert_purpose_not_nonvacuous](../ATI/Reconstruction/NonVacuity.lean#L133)
- def [stationFamily](../ATI/Reconstruction/NonVacuity.lean#L138)
- theorem [station_nonvacuous](../ATI/Reconstruction/NonVacuity.lean#L145)
- def [stationD7NV](../ATI/Reconstruction/NonVacuity.lean#L149)
- theorem [station_d7nv_admits_both_routes](../ATI/Reconstruction/NonVacuity.lean#L154)
- def [thresholdFamily](../ATI/Reconstruction/NonVacuity.lean#L159)
- theorem [threshold_nonvacuous](../ATI/Reconstruction/NonVacuity.lean#L164)
- def [thresholdD7NV](../ATI/Reconstruction/NonVacuity.lean#L167)
- theorem [d7nv_does_not_force_maximum](../ATI/Reconstruction/NonVacuity.lean#L170)
- def [actualAmountFamily](../ATI/Reconstruction/NonVacuity.lean#L177)
- theorem [actual_amount_passes_nonvacuity](../ATI/Reconstruction/NonVacuity.lean#L184)
- theorem [actual_amount_accepts_actual_selection](../ATI/Reconstruction/NonVacuity.lean#L189)
- theorem [actual_amount_fails_prechoice](../ATI/Reconstruction/NonVacuity.lean#L194)

## ATI.Reconstruction.NormativePurpose

直接导入：ATI.Reconstruction.PurposeStructure, ATI.Reconstruction.ContentReflection

- structure [NormPurpose](../ATI/Reconstruction/NormativePurpose.lean#L14)
- def [ofRequired](../ATI/Reconstruction/NormativePurpose.lean#L17)
- theorem [conversion_preserves_target](../ATI/Reconstruction/NormativePurpose.lean#L21)
- theorem [conversion_preserves_direction](../ATI/Reconstruction/NormativePurpose.lean#L25)
- theorem [conversion_preserves_governance](../ATI/Reconstruction/NormativePurpose.lean#L29)
- def [reflection](../ATI/Reconstruction/NormativePurpose.lean#L34)

## ATI.Reconstruction.ObjectiveAlignment

直接导入：ATI.Reconstruction.EvidenceUpdate

- structure [Model](../ATI/Reconstruction/ObjectiveAlignment.lean#L10)
- def [expected](../ATI/Reconstruction/ObjectiveAlignment.lean#L17)
- def [Aligned](../ATI/Reconstruction/ObjectiveAlignment.lean#L21)
- theorem [aligned_expected_eq_objective](../ATI/Reconstruction/ObjectiveAlignment.lean#L25)
- def [SubjectiveOptimal](../ATI/Reconstruction/ObjectiveAlignment.lean#L36)
- def [ObjectiveOptimal](../ATI/Reconstruction/ObjectiveAlignment.lean#L40)
- theorem [aligned_subjective_o5_is_objective](../ATI/Reconstruction/ObjectiveAlignment.lean#L44)

## ATI.Reconstruction.PStarCompatibleModel

直接导入：ATI.Reconstruction.RootUpdateProspective

- abbrev [State](../ATI/Reconstruction/PStarCompatibleModel.lean#L10)
- abbrev [Goal](../ATI/Reconstruction/PStarCompatibleModel.lean#L11)
- def [active](../ATI/Reconstruction/PStarCompatibleModel.lean#L13)
- def [agent](../ATI/Reconstruction/PStarCompatibleModel.lean#L16)
- def [before](../ATI/Reconstruction/PStarCompatibleModel.lean#L40)
- def [after](../ATI/Reconstruction/PStarCompatibleModel.lean#L41)
- def [terminal](../ATI/Reconstruction/PStarCompatibleModel.lean#L42)
- def [stateAt](../ATI/Reconstruction/PStarCompatibleModel.lean#L43)
- def [horizon](../ATI/Reconstruction/PStarCompatibleModel.lean#L44)
- def [timeline](../ATI/Reconstruction/PStarCompatibleModel.lean#L46)
- def [resolution](../ATI/Reconstruction/PStarCompatibleModel.lean#L66)
- def [context](../ATI/Reconstruction/PStarCompatibleModel.lean#L94)
- def [goodRoot](../ATI/Reconstruction/PStarCompatibleModel.lean#L117)
- def [otherRoot](../ATI/Reconstruction/PStarCompatibleModel.lean#L120)
- def [roots](../ATI/Reconstruction/PStarCompatibleModel.lean#L123)
- def [events](../ATI/Reconstruction/PStarCompatibleModel.lean#L152)
- def [weight](../ATI/Reconstruction/PStarCompatibleModel.lean#L165)
- def [norms](../ATI/Reconstruction/PStarCompatibleModel.lean#L174)
- def [reflection](../ATI/Reconstruction/PStarCompatibleModel.lean#L191)
- theorem [derived_pstar_and_compatible_root](../ATI/Reconstruction/PStarCompatibleModel.lean#L222)
- theorem [both_roots_unmet_at_reflection](../ATI/Reconstruction/PStarCompatibleModel.lean#L239)
- theorem [both_targets_occur_later_on_one_history](../ATI/Reconstruction/PStarCompatibleModel.lean#L244)
- theorem [terminal_achieves_pstar](../ATI/Reconstruction/PStarCompatibleModel.lean#L249)
- theorem [terminal_achieves_compatible_root](../ATI/Reconstruction/PStarCompatibleModel.lean#L270)
- theorem [reflected_root_conformance](../ATI/Reconstruction/PStarCompatibleModel.lean#L280)

## ATI.Reconstruction.PStarFrontierModel

直接导入：ATI.Reconstruction.PStarFrontierEndpoint

- def [tokenAt](../ATI/Reconstruction/PStarFrontierModel.lean#L6)
- def [record](../ATI/Reconstruction/PStarFrontierModel.lean#L13)
- def [frame](../ATI/Reconstruction/PStarFrontierModel.lean#L34)
- theorem [endpoint_is_two](../ATI/Reconstruction/PStarFrontierModel.lean#L38)
- theorem [pstar_frontier_at_each_time_le_endpoint](../ATI/Reconstruction/PStarFrontierModel.lean#L42)

## ATI.Reconstruction.PStarRealization

直接导入：ATI.Reconstruction.ProspectiveChoice

- structure [BranchHistory](../ATI/Reconstruction/PStarRealization.lean#L11)
- def [PStarAchieves](../ATI/Reconstruction/PStarRealization.lean#L17)
- def [PStarCompliant](../ATI/Reconstruction/PStarRealization.lean#L20)
- theorem [decision_event_does_not_imply_PStar_compliance](../ATI/Reconstruction/PStarRealization.lean#L23)
- theorem [lower_terminal_M_cannot_achieve_fixed_PStar](../ATI/Reconstruction/PStarRealization.lean#L28)
- theorem [no_post_hoc_retargeting](../ATI/Reconstruction/PStarRealization.lean#L35)
- structure [SuccessBelief](../ATI/Reconstruction/PStarRealization.lean#L45)
- def [ExAnteSuccess](../ATI/Reconstruction/PStarRealization.lean#L52)
- def [ConditionalCertainty](../ATI/Reconstruction/PStarRealization.lean#L55)
- theorem [conditional_certainty_does_not_imply_ex_ante_certainty](../ATI/Reconstruction/PStarRealization.lean#L57)

## ATI.Reconstruction.PStarRealizationDegree

直接导入：ATI.Reconstruction.FullAmountChain, Mathlib.Algebra.BigOperators.Ring.Finset

- inductive [RealizationStructure](../ATI/Reconstruction/PStarRealizationDegree.lean#L41)
- def [realizationDegree](../ATI/Reconstruction/PStarRealizationDegree.lean#L51)
- def [pstarStructure](../ATI/Reconstruction/PStarRealizationDegree.lean#L56)
- structure [DegreeAdvancement](../ATI/Reconstruction/PStarRealizationDegree.lean#L62)
- theorem [policyValue_div'](../ATI/Reconstruction/PStarRealizationDegree.lean#L68)
- def [pstarDegree](../ATI/Reconstruction/PStarRealizationDegree.lean#L76)
- theorem [pstarDegree_eq](../ATI/Reconstruction/PStarRealizationDegree.lean#L80)
- def [pstarFidelity](../ATI/Reconstruction/PStarRealizationDegree.lean#L90)
- theorem [pstar_governed_support_maximal](../ATI/Reconstruction/PStarRealizationDegree.lean#L110)
- theorem [six_nine_pstar_selects_nine](../ATI/Reconstruction/PStarRealizationDegree.lean#L126)
- theorem [station_arrival_ranks_above_missing](../ATI/Reconstruction/PStarRealizationDegree.lean#L143)
- theorem [reverse_ratio_not_incremental_degree](../ATI/Reconstruction/PStarRealizationDegree.lean#L149)
- theorem [weak_reading_flattens_degree](../ATI/Reconstruction/PStarRealizationDegree.lean#L162)

## ATI.Reconstruction.PexCountermodel

直接导入：Mathlib.Algebra.Order.Field.Basic, Mathlib.Tactic.NormNum

- inductive [Goal](../ATI/Reconstruction/PexCountermodel.lean#L50)
- def [q](../ATI/Reconstruction/PexCountermodel.lean#L56)
- def [stationAchieved](../ATI/Reconstruction/PexCountermodel.lean#L59)
- def [held](../ATI/Reconstruction/PexCountermodel.lean#L62)
- def [achieved](../ATI/Reconstruction/PexCountermodel.lean#L66)
- def [Contradiction](../ATI/Reconstruction/PexCountermodel.lean#L71)
- theorem [achieved_all](../ATI/Reconstruction/PexCountermodel.lean#L73)
- theorem [d16_i](../ATI/Reconstruction/PexCountermodel.lean#L76)
- theorem [d16_iii](../ATI/Reconstruction/PexCountermodel.lean#L78)
- theorem [d16_iv](../ATI/Reconstruction/PexCountermodel.lean#L83)
- theorem [o2_closed](../ATI/Reconstruction/PexCountermodel.lean#L87)
- def [D7Admissible](../ATI/Reconstruction/PexCountermodel.lean#L91)
- def [weakDegree](../ATI/Reconstruction/PexCountermodel.lean#L95)
- def [commonDegree](../ATI/Reconstruction/PexCountermodel.lean#L98)
- theorem [weakDegree_eq_one](../ATI/Reconstruction/PexCountermodel.lean#L100)
- theorem [weak_admits_six](../ATI/Reconstruction/PexCountermodel.lean#L103)
- theorem [common_excludes_six](../ATI/Reconstruction/PexCountermodel.lean#L108)
- theorem [pex_countermodel](../ATI/Reconstruction/PexCountermodel.lean#L118)
- theorem [readings_decide](../ATI/Reconstruction/PexCountermodel.lean#L126)

## ATI.Reconstruction.PhenomenalHistory

直接导入：无显式导入

- structure [History](../ATI/Reconstruction/PhenomenalHistory.lean#L4)
- def [Complete](../ATI/Reconstruction/PhenomenalHistory.lean#L7)
- def [FactEquivalent](../ATI/Reconstruction/PhenomenalHistory.lean#L10)
- theorem [complete_history_unique](../ATI/Reconstruction/PhenomenalHistory.lean#L14)
- theorem [outside_history_is_null](../ATI/Reconstruction/PhenomenalHistory.lean#L20)
- structure [Execution](../ATI/Reconstruction/PhenomenalHistory.lean#L32)
- theorem [execution_need_not_succeed](../ATI/Reconstruction/PhenomenalHistory.lean#L37)

## ATI.Reconstruction.PreChoiceMechanism

直接导入：ATI.Reconstruction.WeakDominanceFoundation, ATI.Reconstruction.PurposeStructure

- structure [Selector](../ATI/Reconstruction/PreChoiceMechanism.lean#L16)
- def [selected](../ATI/Reconstruction/PreChoiceMechanism.lean#L20)
- theorem [selected_admitted](../ATI/Reconstruction/PreChoiceMechanism.lean#L24)
- def [implementedDominance](../ATI/Reconstruction/PreChoiceMechanism.lean#L31)
- theorem [weak_program_unchanged](../ATI/Reconstruction/PreChoiceMechanism.lean#L47)
- def [contextAt](../ATI/Reconstruction/PreChoiceMechanism.lean#L56)
- def [goalAt](../ATI/Reconstruction/PreChoiceMechanism.lean#L61)
- def [Executes](../ATI/Reconstruction/PreChoiceMechanism.lean#L69)
- theorem [executed_program_governs](../ATI/Reconstruction/PreChoiceMechanism.lean#L74)
- def [ExcludesSome](../ATI/Reconstruction/PreChoiceMechanism.lean#L87)
- theorem [weak_never_excludes](../ATI/Reconstruction/PreChoiceMechanism.lean#L91)
- def [inertModel](../ATI/Reconstruction/PreChoiceMechanism.lean#L98)
- def [inertPurpose](../ATI/Reconstruction/PreChoiceMechanism.lean#L104)
- theorem [old_interface_allows_globally_inert_purpose](../ATI/Reconstruction/PreChoiceMechanism.lean#L111)
- def [boolSelector](../ATI/Reconstruction/PreChoiceMechanism.lean#L124)
- theorem [inert_program_selects_false](../ATI/Reconstruction/PreChoiceMechanism.lean#L138)
- theorem [inert_model_executes_program](../ATI/Reconstruction/PreChoiceMechanism.lean#L145)

## ATI.Reconstruction.PredictionCut

直接导入：ATI.Reconstruction.ModelToken

- structure [Frame](../ATI/Reconstruction/PredictionCut.lean#L6)
- def [ModeledCut](../ATI/Reconstruction/PredictionCut.lean#L10)
- theorem [modeled_cut_has_token](../ATI/Reconstruction/PredictionCut.lean#L15)

## ATI.Reconstruction.ProspectiveChoice

直接导入：ATI.Reconstruction.FiniteClosureContent, ATI.Reconstruction.Models

- structure [Frame](../ATI/Reconstruction/ProspectiveChoice.lean#L13)
- def [Optimal](../ATI/Reconstruction/ProspectiveChoice.lean#L18)
- def [NormativelyExcluded](../ATI/Reconstruction/ProspectiveChoice.lean#L23)
- theorem [better_available_excludes](../ATI/Reconstruction/ProspectiveChoice.lean#L26)
- inductive [Path](../ATI/Reconstruction/ProspectiveChoice.lean#L34)
- def [decision](../ATI/Reconstruction/ProspectiveChoice.lean#L36)
- def [actualHistory](../ATI/Reconstruction/ProspectiveChoice.lean#L41)
- theorem [selected_path_succeeds](../ATI/Reconstruction/ProspectiveChoice.lean#L45)
- theorem [unselected_path_is_factually_impossible](../ATI/Reconstruction/ProspectiveChoice.lean#L48)
- theorem [nine_is_unique_optimal](../ATI/Reconstruction/ProspectiveChoice.lean#L51)
- theorem [six_is_normatively_excluded](../ATI/Reconstruction/ProspectiveChoice.lean#L68)
- theorem [successful_six_remains_normatively_excluded](../ATI/Reconstruction/ProspectiveChoice.lean#L73)
- def [completedFrame](../ATI/Reconstruction/ProspectiveChoice.lean#L83)
- def [completedEvents](../ATI/Reconstruction/ProspectiveChoice.lean#L105)
- theorem [both_branches_complete_their_own_actual_window](../ATI/Reconstruction/ProspectiveChoice.lean#L115)

## ATI.Reconstruction.ProspectiveDominance

直接导入：ATI.Reconstruction.WeightNormalization, ATI.Reconstruction.ProspectivePhysicalM, ATI.Reconstruction.D7Action

- structure [ConditionalModel](../ATI/Reconstruction/ProspectiveDominance.lean#L19)
- def [indexedConditionalModel](../ATI/Reconstruction/ProspectiveDominance.lean#L24)
- def [indexedExpectedQ](../ATI/Reconstruction/ProspectiveDominance.lean#L36)
- def [prospectiveValue](../ATI/Reconstruction/ProspectiveDominance.lean#L45)
- theorem [indexed_model_value_is_window_expected_Q](../ATI/Reconstruction/ProspectiveDominance.lean#L49)
- theorem [indexed_expectedQ_eq_expectedM_if_achieved](../ATI/Reconstruction/ProspectiveDominance.lean#L63)
- def [StrictlyHigher](../ATI/Reconstruction/ProspectiveDominance.lean#L76)
- structure [DominatedChoice](../ATI/Reconstruction/ProspectiveDominance.lean#L82)
- structure [TargetDirectedSelection](../ATI/Reconstruction/ProspectiveDominance.lean#L96)
- def [TargetDirectedSelection.ofD7](../ATI/Reconstruction/ProspectiveDominance.lean#L107)
- structure [D7Selection](../ATI/Reconstruction/ProspectiveDominance.lean#L124)
- def [D7Selection.ofPurposeDominance](../ATI/Reconstruction/ProspectiveDominance.lean#L135)
- def [D7Selection.selected](../ATI/Reconstruction/ProspectiveDominance.lean#L150)
- theorem [D7Selection.represented](../ATI/Reconstruction/ProspectiveDominance.lean#L154)
- theorem [d7_pairwise_exclusion](../ATI/Reconstruction/ProspectiveDominance.lean#L160)
- theorem [f3_from_revised_d7](../ATI/Reconstruction/ProspectiveDominance.lean#L172)
- def [D7Selection.toDominatedChoice](../ATI/Reconstruction/ProspectiveDominance.lean#L188)
- def [maximal](../ATI/Reconstruction/ProspectiveDominance.lean#L196)
- theorem [dominated_choice_is_argmax](../ATI/Reconstruction/ProspectiveDominance.lean#L201)
- theorem [d7_selection_is_argmax](../ATI/Reconstruction/ProspectiveDominance.lean#L212)
- theorem [indexed_dominated_choice_is_window_Q_argmax](../ATI/Reconstruction/ProspectiveDominance.lean#L217)
- theorem [dominated_choice_excludes_strictly_lower](../ATI/Reconstruction/ProspectiveDominance.lean#L234)
- def [mixtureValue](../ATI/Reconstruction/ProspectiveDominance.lean#L242)
- structure [PureQEvaluator](../ATI/Reconstruction/ProspectiveDominance.lean#L248)
- theorem [pureQ_value_eq_weighted_sum](../ATI/Reconstruction/ProspectiveDominance.lean#L254)
- theorem [pureQ_point_mass_calibration](../ATI/Reconstruction/ProspectiveDominance.lean#L265)
- theorem [prospectiveValue_is_conditional_pstar_Q](../ATI/Reconstruction/ProspectiveDominance.lean#L275)
- def [conditionalExpectedQ](../ATI/Reconstruction/ProspectiveDominance.lean#L297)
- structure [FirstOrderChoice](../ATI/Reconstruction/ProspectiveDominance.lean#L303)
- def [pStarQMixture](../ATI/Reconstruction/ProspectiveDominance.lean#L314)
- theorem [evaluator_representation](../ATI/Reconstruction/ProspectiveDominance.lean#L320)
- theorem [firstOrderChoice_value_is_conditional_Q](../ATI/Reconstruction/ProspectiveDominance.lean#L329)
- theorem [firstOrderChoice_is_argmax_of_conditional_Q](../ATI/Reconstruction/ProspectiveDominance.lean#L337)
- theorem [three_stage_prospective_realization](../ATI/Reconstruction/ProspectiveDominance.lean#L354)
- def [normalizedConditionalQ](../ATI/Reconstruction/ProspectiveDominance.lean#L368)
- theorem [firstOrderChoice_normalized_order](../ATI/Reconstruction/ProspectiveDominance.lean#L375)
- theorem [mixtureValue_is_weighted_sum](../ATI/Reconstruction/ProspectiveDominance.lean#L388)
- theorem [prospectiveValue_point_mass](../ATI/Reconstruction/ProspectiveDominance.lean#L394)
- def [sixNine](../ATI/Reconstruction/ProspectiveDominance.lean#L403)
- theorem [sixNine_values](../ATI/Reconstruction/ProspectiveDominance.lean#L408)
- theorem [every_dominated_sixNine_choice_selects_nine](../ATI/Reconstruction/ProspectiveDominance.lean#L415)
- def [moreLikelyToSelectNine](../ATI/Reconstruction/ProspectiveDominance.lean#L427)
- theorem [higher_selection_likelihood_does_not_exclude_six](../ATI/Reconstruction/ProspectiveDominance.lean#L430)
- structure [SelectionAndExecution](../ATI/Reconstruction/ProspectiveDominance.lean#L443)
- theorem [selection_and_execution_preserves_f3](../ATI/Reconstruction/ProspectiveDominance.lean#L448)
- def [nineSelectedSixExecuted](../ATI/Reconstruction/ProspectiveDominance.lean#L455)
- theorem [nine_selected_can_fail_in_execution](../ATI/Reconstruction/ProspectiveDominance.lean#L472)

## ATI.Reconstruction.ProspectivePStar

直接导入：ATI.Reconstruction.FiniteProbabilityQ, ATI.Reconstruction.PStarFactQuantity

- structure [Branch](../ATI/Reconstruction/ProspectivePStar.lean#L7)
- def [pointMass](../ATI/Reconstruction/ProspectivePStar.lean#L13)
- def [toMixture](../ATI/Reconstruction/ProspectivePStar.lean#L17)
- def [value](../ATI/Reconstruction/ProspectivePStar.lean#L21)
- theorem [value_empty](../ATI/Reconstruction/ProspectivePStar.lean#L24)
- theorem [value_point_mass](../ATI/Reconstruction/ProspectivePStar.lean#L27)
- theorem [value_is_expected](../ATI/Reconstruction/ProspectivePStar.lean#L32)

## ATI.Reconstruction.ProspectivePhysicalM

直接导入：ATI.PaperI.ReaderIntegrated, ATI.PaperI.ManifestationChain

- structure [PhysicalFrame](../ATI/Reconstruction/ProspectivePhysicalM.lean#L15)
- def [S](../ATI/Reconstruction/ProspectivePhysicalM.lean#L25)
- def [expectedS](../ATI/Reconstruction/ProspectivePhysicalM.lean#L29)
- theorem [S_is_paperI_M](../ATI/Reconstruction/ProspectivePhysicalM.lean#L35)
- theorem [expectedS_is_expected_paperI_M](../ATI/Reconstruction/ProspectivePhysicalM.lean#L41)
- structure [IndexedFrame](../ATI/Reconstruction/ProspectivePhysicalM.lean#L53)
- def [indexedS](../ATI/Reconstruction/ProspectivePhysicalM.lean#L68)
- theorem [indexed_event_is_recorded](../ATI/Reconstruction/ProspectivePhysicalM.lean#L75)
- def [indexedExpectedS](../ATI/Reconstruction/ProspectivePhysicalM.lean#L85)
- theorem [indexed_S_is_common_index_window_M](../ATI/Reconstruction/ProspectivePhysicalM.lean#L91)
- theorem [indexed_expectedS_is_expected_window_M](../ATI/Reconstruction/ProspectivePhysicalM.lean#L100)

## ATI.Reconstruction.PurposeDirectedSelection

直接导入：ATI.Reconstruction.D7Action

- structure [Policy](../ATI/Reconstruction/PurposeDirectedSelection.lean#L17)
- def [attempt](../ATI/Reconstruction/PurposeDirectedSelection.lean#L26)
- theorem [output_iff_modeled_and_approved](../ATI/Reconstruction/PurposeDirectedSelection.lean#L32)
- structure [DecisionRun](../ATI/Reconstruction/PurposeDirectedSelection.lean#L43)
- def [toDecision](../ATI/Reconstruction/PurposeDirectedSelection.lean#L49)
- theorem [actual_output_used_purpose_evaluation](../ATI/Reconstruction/PurposeDirectedSelection.lean#L57)
- theorem [operational_direction_implies_respects](../ATI/Reconstruction/PurposeDirectedSelection.lean#L62)
- theorem [rejected_evaluation_blocks_output](../ATI/Reconstruction/PurposeDirectedSelection.lean#L69)
- theorem [destroying_means_excluded_by_operational_direction](../ATI/Reconstruction/PurposeDirectedSelection.lean#L75)
- def [goal](../ATI/Reconstruction/PurposeDirectedSelection.lean#L83)
- def [policy](../ATI/Reconstruction/PurposeDirectedSelection.lean#L87)
- def [unrelatedDecision](../ATI/Reconstruction/PurposeDirectedSelection.lean#L93)
- theorem [mere_respect_does_not_supply_operational_output](../ATI/Reconstruction/PurposeDirectedSelection.lean#L100)
- def [acceptedRun](../ATI/Reconstruction/PurposeDirectedSelection.lean#L104)

## ATI.Reconstruction.PurposeFunctionalRole

直接导入：ATI.Reconstruction.PurposeStructure

- structure [Realization](../ATI/Reconstruction/PurposeFunctionalRole.lean#L13)
- theorem [selected_is_constructed](../ATI/Reconstruction/PurposeFunctionalRole.lean#L24)
- theorem [three_components_linked](../ATI/Reconstruction/PurposeFunctionalRole.lean#L28)

## ATI.Reconstruction.PurposeMeaningAudit

直接导入：ATI.Reconstruction.PurposeModel, ATI.Reconstruction.BeliefReasoning, ATI.Reconstruction.D7Action

- theorem [concrete_root_target_agrees](../ATI/Reconstruction/PurposeMeaningAudit.lean#L9)
- def [unrelatedPurpose](../ATI/Reconstruction/PurposeMeaningAudit.lean#L18)
- theorem [purpose_fields_do_not_ensure_root_agreement](../ATI/Reconstruction/PurposeMeaningAudit.lean#L25)
- theorem [target_failure_does_not_prove_destruction](../ATI/Reconstruction/PurposeMeaningAudit.lean#L31)
- theorem [existing_witness_has_no_predicted_root_destroyer](../ATI/Reconstruction/PurposeMeaningAudit.lean#L37)

## ATI.Reconstruction.PurposeModel

直接导入：ATI.Reconstruction.PurposeT19, ATI.Reconstruction.StandingModel

- def [model](../ATI/Reconstruction/PurposeModel.lean#L11)
- def [rootPurpose](../ATI/Reconstruction/PurposeModel.lean#L17)
- def [meaning](../ATI/Reconstruction/PurposeModel.lean#L24)
- def [positive](../ATI/Reconstruction/PurposeModel.lean#L39)
- def [numericPurpose](../ATI/Reconstruction/PurposeModel.lean#L43)
- theorem [root_governs](../ATI/Reconstruction/PurposeModel.lean#L47)
- theorem [numeric_governs](../ATI/Reconstruction/PurposeModel.lean#L51)
- theorem [numeric_is_derived](../ATI/Reconstruction/PurposeModel.lean#L57)
- theorem [selected_token_has_direction](../ATI/Reconstruction/PurposeModel.lean#L64)
- theorem [joint_interface_witness](../ATI/Reconstruction/PurposeModel.lean#L69)

## ATI.Reconstruction.PurposeSelfReference

直接导入：ATI.Reconstruction.PurposeStructure

- structure [Registry](../ATI/Reconstruction/PurposeSelfReference.lean#L14)
- structure [OwnPurpose](../ATI/Reconstruction/PurposeSelfReference.lean#L22)
- def [readPurpose](../ATI/Reconstruction/PurposeSelfReference.lean#L27)
- theorem [reference_reads_same_full_purpose](../ATI/Reconstruction/PurposeSelfReference.lean#L30)
- theorem [reference_preserves_actual_governance](../ATI/Reconstruction/PurposeSelfReference.lean#L38)
- theorem [self_reference_excludes_selection](../ATI/Reconstruction/PurposeSelfReference.lean#L47)

## ATI.Reconstruction.PurposeSelfReferenceModel

直接导入：ATI.Reconstruction.PurposeSelfReference, ATI.Reconstruction.PurposeModel

- def [registry](../ATI/Reconstruction/PurposeSelfReferenceModel.lean#L11)
- theorem [own_derived_purpose](../ATI/Reconstruction/PurposeSelfReferenceModel.lean#L18)
- theorem [referenced_norm_has_actual_direction](../ATI/Reconstruction/PurposeSelfReferenceModel.lean#L21)

## ATI.Reconstruction.PurposeStructure

直接导入：ATI.Reconstruction.Normative

- structure [Model](../ATI/Reconstruction/PurposeStructure.lean#L15)
- structure [Purpose](../ATI/Reconstruction/PurposeStructure.lean#L27)
- def [Governs](../ATI/Reconstruction/PurposeStructure.lean#L39)
- theorem [governance_iff_selected_preserve_condition](../ATI/Reconstruction/PurposeStructure.lean#L45)
- def [Recorded](../ATI/Reconstruction/PurposeStructure.lean#L57)
- structure [Equivalent](../ATI/Reconstruction/PurposeStructure.lean#L63)
- theorem [equivalent_preserves_governance](../ATI/Reconstruction/PurposeStructure.lean#L67)
- theorem [equivalent_preserves_record](../ATI/Reconstruction/PurposeStructure.lean#L75)
- theorem [selected_preserves_condition](../ATI/Reconstruction/PurposeStructure.lean#L79)
- theorem [cannot_select_destroying_token](../ATI/Reconstruction/PurposeStructure.lean#L83)
- def [reexpress](../ATI/Reconstruction/PurposeStructure.lean#L90)
- theorem [reexpress_equivalent](../ATI/Reconstruction/PurposeStructure.lean#L98)
- def [joint](../ATI/Reconstruction/PurposeStructure.lean#L104)
- theorem [joint_governance](../ATI/Reconstruction/PurposeStructure.lean#L113)
- def [family](../ATI/Reconstruction/PurposeStructure.lean#L121)
- theorem [family_governance](../ATI/Reconstruction/PurposeStructure.lean#L134)

## ATI.Reconstruction.PurposeT19

直接导入：ATI.Reconstruction.PurposeStructure, ATI.Reconstruction.StandingNorms

- structure [FactPurposeData](../ATI/Reconstruction/PurposeT19.lean#L24)
- def [factPurpose](../ATI/Reconstruction/PurposeT19.lean#L36)
- structure [RootMeaning](../ATI/Reconstruction/PurposeT19.lean#L48)
- def [RootMeaning.purpose](../ATI/Reconstruction/PurposeT19.lean#L54)
- theorem [held_root_governs](../ATI/Reconstruction/PurposeT19.lean#L63)
- theorem [family_target_is_numeric](../ATI/Reconstruction/PurposeT19.lean#L77)
- def [numericPurpose](../ATI/Reconstruction/PurposeT19.lean#L92)
- theorem [numeric_preserves_full_purpose](../ATI/Reconstruction/PurposeT19.lean#L97)
- theorem [numeric_preserves_governance](../ATI/Reconstruction/PurposeT19.lean#L101)
- theorem [numeric_target_derived](../ATI/Reconstruction/PurposeT19.lean#L110)
- theorem [numeric_excludes_root_destroyer](../ATI/Reconstruction/PurposeT19.lean#L120)

## ATI.Reconstruction.PurposeT19Argmax

直接导入：ATI.Reconstruction.PurposeT19, ATI.Reconstruction.GoalProgress

- def [fromNumeric](../ATI/Reconstruction/PurposeT19Argmax.lean#L30)
- theorem [numeric_representation_uses_t19_window](../ATI/Reconstruction/PurposeT19Argmax.lean#L46)
- theorem [numeric_target_iff_argmax](../ATI/Reconstruction/PurposeT19Argmax.lean#L50)
- theorem [numeric_terminal_choice_is_argmax](../ATI/Reconstruction/PurposeT19Argmax.lean#L60)
- theorem [numeric_target_iff_calibrated_argmax](../ATI/Reconstruction/PurposeT19Argmax.lean#L76)

## ATI.Reconstruction.ReachabilityTruth

直接导入：ATI.Reconstruction.DecisionTimePossibility

- def [FactAchieved](../ATI/Reconstruction/ReachabilityTruth.lean#L15)
- def [FactFailed](../ATI/Reconstruction/ReachabilityTruth.lean#L18)
- inductive [ModelAssessment](../ATI/Reconstruction/ReachabilityTruth.lean#L21)
- def [ModelSupports](../ATI/Reconstruction/ReachabilityTruth.lean#L27)
- def [ModelRejects](../ATI/Reconstruction/ReachabilityTruth.lean#L30)
- def [ModelUndetermined](../ATI/Reconstruction/ReachabilityTruth.lean#L33)
- structure [ReachabilityView](../ATI/Reconstruction/ReachabilityTruth.lean#L36)
- def [Aligned](../ATI/Reconstruction/ReachabilityTruth.lean#L40)
- def [Misaligned](../ATI/Reconstruction/ReachabilityTruth.lean#L44)
- def [Q](../ATI/Reconstruction/ReachabilityTruth.lean#L47)
- structure [RootPathState](../ATI/Reconstruction/ReachabilityTruth.lean#L51)
- def [abandonPath](../ATI/Reconstruction/ReachabilityTruth.lean#L55)
- theorem [abandoning_path_preserves_root](../ATI/Reconstruction/ReachabilityTruth.lean#L58)
- theorem [abandoning_path_ends_path](../ATI/Reconstruction/ReachabilityTruth.lean#L61)
- def [rootPurposeCanRevisePath](../ATI/Reconstruction/ReachabilityTruth.lean#L64)
- theorem [root_can_abandon_path_without_abandoning_root](../ATI/Reconstruction/ReachabilityTruth.lean#L67)

## ATI.Reconstruction.ReflectionCertificates

直接导入：ATI.Reconstruction.FrontierNonAnticipation, ATI.Reconstruction.ReflectionMeans

- structure [Certificate](../ATI/Reconstruction/ReflectionCertificates.lean#L7)
- def [FrontierSafe](../ATI/Reconstruction/ReflectionCertificates.lean#L11)
- theorem [safe_certificate_has_no_object_discernment](../ATI/Reconstruction/ReflectionCertificates.lean#L14)

## ATI.Reconstruction.ReflectionFrontierBridge

直接导入：ATI.Reconstruction.ReflectionMeans, ATI.Reconstruction.PStarFrontierEndpoint

- theorem [executed_reflection_le_pstar_endpoint](../ATI/Reconstruction/ReflectionFrontierBridge.lean#L8)
- theorem [pstar_reflective_inclusion](../ATI/Reconstruction/ReflectionFrontierBridge.lean#L24)

## ATI.Reconstruction.ReflectionMeans

直接导入：ATI.Reconstruction.ProspectivePStar, ATI.Reconstruction.HistoricalFrontier

- structure [Means](../ATI/Reconstruction/ReflectionMeans.lean#L7)
- def [Success](../ATI/Reconstruction/ReflectionMeans.lean#L11)
- def [ModelsFutureCut](../ATI/Reconstruction/ReflectionMeans.lean#L15)
- theorem [success_extends_frontier](../ATI/Reconstruction/ReflectionMeans.lean#L19)
- theorem [success_models_future_cut](../ATI/Reconstruction/ReflectionMeans.lean#L23)
- structure [ActualExecution](../ATI/Reconstruction/ReflectionMeans.lean#L29)
- def [actualModeledCut](../ATI/Reconstruction/ReflectionMeans.lean#L44)
- theorem [actual_execution_reaches_frontier](../ATI/Reconstruction/ReflectionMeans.lean#L50)
- theorem [actual_execution_reaches_direct_frontier](../ATI/Reconstruction/ReflectionMeans.lean#L60)

## ATI.Reconstruction.ReflectiveOptimization

直接导入：ATI.Reconstruction.FirstOrderPolicyD7, ATI.Reconstruction.FrontierNonAnticipation, Mathlib.Topology.Instances.Real.Lemmas

- def [J](../ATI/Reconstruction/ReflectiveOptimization.lean#L19)
- theorem [J_eq_qhat](../ATI/Reconstruction/ReflectiveOptimization.lean#L23)
- abbrev [IsAct](../ATI/Reconstruction/ReflectiveOptimization.lean#L27)
- abbrev [IsReflect](../ATI/Reconstruction/ReflectiveOptimization.lean#L28)
- theorem [J_eq_expected_Qstar](../ATI/Reconstruction/ReflectiveOptimization.lean#L34)
- theorem [reflection_is_admissible_means](../ATI/Reconstruction/ReflectiveOptimization.lean#L44)
- def [classValue](../ATI/Reconstruction/ReflectiveOptimization.lean#L52)
- theorem [strictly_reflect_if_reflection_value_greater](../ATI/Reconstruction/ReflectiveOptimization.lean#L58)
- theorem [strictly_act_if_action_value_greater](../ATI/Reconstruction/ReflectiveOptimization.lean#L89)
- structure [JBounds](../ATI/Reconstruction/ReflectiveOptimization.lean#L123)
- def [CertifiedWinner](../ATI/Reconstruction/ReflectiveOptimization.lean#L129)
- theorem [certifiedWinner_strictly_optimal](../ATI/Reconstruction/ReflectiveOptimization.lean#L135)
- def [FrontierClosed](../ATI/Reconstruction/ReflectiveOptimization.lean#L146)
- theorem [frontier_closed](../ATI/Reconstruction/ReflectiveOptimization.lean#L152)
- structure [RefineTransition](../ATI/Reconstruction/ReflectiveOptimization.lean#L160)
- theorem [refinement_preserves_frontier_closed](../ATI/Reconstruction/ReflectiveOptimization.lean#L167)
- theorem [refinement_absorbs_discovery](../ATI/Reconstruction/ReflectiveOptimization.lean#L174)
- def [CanStillWin](../ATI/Reconstruction/ReflectiveOptimization.lean#L183)
- theorem [prune_if_upper_below_incumbent_lower](../ATI/Reconstruction/ReflectiveOptimization.lean#L189)
- theorem [pruned_candidate_cannot_be_strict_winner](../ATI/Reconstruction/ReflectiveOptimization.lean#L197)
- def [VOC](../ATI/Reconstruction/ReflectiveOptimization.lean#L207)
- theorem [voc_pos_iff_reflection_has_higher_Qprior](../ATI/Reconstruction/ReflectiveOptimization.lean#L211)
- def [GreedyVOC](../ATI/Reconstruction/ReflectiveOptimization.lean#L216)
- structure [ResidualBounds](../ATI/Reconstruction/ReflectiveOptimization.lean#L222)
- def [ResidualBounds.toJBounds](../ATI/Reconstruction/ReflectiveOptimization.lean#L229)
- theorem [ra_mpc_certified_choice_sound](../ATI/Reconstruction/ReflectiveOptimization.lean#L237)
- structure [SearchScheduler](../ATI/Reconstruction/ReflectiveOptimization.lean#L247)
- def [chooseMeansToExecute](../ATI/Reconstruction/ReflectiveOptimization.lean#L255)
- theorem [chooseMeansToExecute_sound](../ATI/Reconstruction/ReflectiveOptimization.lean#L260)
- theorem [finite_certification_complete](../ATI/Reconstruction/ReflectiveOptimization.lean#L270)
- theorem [finite_certification_yields_certified_winner](../ATI/Reconstruction/ReflectiveOptimization.lean#L293)

## ATI.Reconstruction.RootUpdateProspective

直接导入：ATI.Reconstruction.FixedPoint, ATI.Reconstruction.ProspectiveDominance, ATI.Reconstruction.Models

- structure [RootUpdate](../ATI/Reconstruction/RootUpdateProspective.lean#L18)
- def [RootUpdate.ofT19Result](../ATI/Reconstruction/RootUpdateProspective.lean#L27)
- structure [MetaRivalClassification](../ATI/Reconstruction/RootUpdateProspective.lean#L109)
- def [tiedRootDirection](../ATI/Reconstruction/RootUpdateProspective.lean#L135)
- def [tieBreakingDirection](../ATI/Reconstruction/RootUpdateProspective.lean#L144)
- theorem [different_root_orders_can_share_a_d7_selection](../ATI/Reconstruction/RootUpdateProspective.lean#L155)
- def [compatibleStableUpdate](../ATI/Reconstruction/RootUpdateProspective.lean#L170)
- structure [SameProspectiveTarget](../ATI/Reconstruction/RootUpdateProspective.lean#L206)
- def [finiteClosureBridge](../ATI/Reconstruction/RootUpdateProspective.lean#L222)
- def [historicalPossibleRootsBridge](../ATI/Reconstruction/RootUpdateProspective.lean#L250)
- def [SameProspectiveTarget.model](../ATI/Reconstruction/RootUpdateProspective.lean#L293)
- theorem [conditional_evaluators_agree](../ATI/Reconstruction/RootUpdateProspective.lean#L326)
- def [normalizedConditionalQ](../ATI/Reconstruction/RootUpdateProspective.lean#L344)
- theorem [normalized_conditional_Q_agrees](../ATI/Reconstruction/RootUpdateProspective.lean#L350)
- theorem [strict_order_agrees](../ATI/Reconstruction/RootUpdateProspective.lean#L358)
- theorem [d7_transports_prospective_equivalence](../ATI/Reconstruction/RootUpdateProspective.lean#L370)
- theorem [ought_and_d7_forward_equivalence](../ATI/Reconstruction/RootUpdateProspective.lean#L388)
- theorem [forward_equivalence_from_revised_d7](../ATI/Reconstruction/RootUpdateProspective.lean#L403)

## ATI.Reconstruction.SEChangeable

直接导入：ATI.Reconstruction.D7Action

- structure [System](../ATI/Reconstruction/SEChangeable.lean#L11)
- def [SEChangeable](../ATI/Reconstruction/SEChangeable.lean#L17)
- def [SE](../ATI/Reconstruction/SEChangeable.lean#L20)
- def [SERevisable](../ATI/Reconstruction/SEChangeable.lean#L23)
- theorem [system_is_changeable](../ATI/Reconstruction/SEChangeable.lean#L26)
- theorem [seRevisable_implies_se_changeable](../ATI/Reconstruction/SEChangeable.lean#L29)
- theorem [changeable_revision_selects_requested_action](../ATI/Reconstruction/SEChangeable.lean#L32)

## ATI.Reconstruction.SEPProspectiveJudgment

直接导入：ATI.Reconstruction.GoalProgress, ATI.Reconstruction.Models, ATI.Reconstruction.ContentReflection

- structure [Evaluator](../ATI/Reconstruction/SEPProspectiveJudgment.lean#L12)
- def [Advances](../ATI/Reconstruction/SEPProspectiveJudgment.lean#L16)
- def [D7Uses](../ATI/Reconstruction/SEPProspectiveJudgment.lean#L22)
- def [read](../ATI/Reconstruction/SEPProspectiveJudgment.lean#L33)
- def [expected](../ATI/Reconstruction/SEPProspectiveJudgment.lean#L37)
- def [purposeEvaluator](../ATI/Reconstruction/SEPProspectiveJudgment.lean#L42)
- theorem [expected_preserves_read_quantity](../ATI/Reconstruction/SEPProspectiveJudgment.lean#L46)
- structure [SEPClause](../ATI/Reconstruction/SEPProspectiveJudgment.lean#L61)
- theorem [compliant_d7_excludes_lower](../ATI/Reconstruction/SEPProspectiveJudgment.lean#L68)
- theorem [compliant_d7_is_maximal](../ATI/Reconstruction/SEPProspectiveJudgment.lean#L79)
- theorem [obligation_preserves_maximal_content](../ATI/Reconstruction/SEPProspectiveJudgment.lean#L89)
- theorem [adopted_purpose_requires_prospective_judgment](../ATI/Reconstruction/SEPProspectiveJudgment.lean#L111)

## ATI.Reconstruction.SameDomainPurposeBridge

直接导入：ATI.Reconstruction.PurposeStructure, ATI.Reconstruction.DecisionTimePossibility

- structure [FixedTargetBridge](../ATI/Reconstruction/SameDomainPurposeBridge.lean#L19)
- def [NormativelyPrecedesChoice](../ATI/Reconstruction/SameDomainPurposeBridge.lean#L24)
- theorem [fixed_target_evaluates_same_domain](../ATI/Reconstruction/SameDomainPurposeBridge.lean#L27)
- structure [TwoResultBridge](../ATI/Reconstruction/SameDomainPurposeBridge.lean#L32)
- theorem [first_result_satisfies_fixed_purpose](../ATI/Reconstruction/SameDomainPurposeBridge.lean#L40)
- theorem [second_result_fails_fixed_purpose](../ATI/Reconstruction/SameDomainPurposeBridge.lean#L44)
- theorem [normative_exclusion_from_same_domain_bridge](../ATI/Reconstruction/SameDomainPurposeBridge.lean#L52)

## ATI.Reconstruction.SelfChoiceBelief

直接导入：ATI.Reconstruction.ProspectiveChoice

- abbrev [Action](../ATI/Reconstruction/SelfChoiceBelief.lean#L10)
- inductive [HistoryTag](../ATI/Reconstruction/SelfChoiceBelief.lean#L12)
- def [historyOf](../ATI/Reconstruction/SelfChoiceBelief.lean#L17)
- structure [Belief](../ATI/Reconstruction/SelfChoiceBelief.lean#L21)
- def [actualHistory](../ATI/Reconstruction/SelfChoiceBelief.lean#L29)
- def [choiceWeight](../ATI/Reconstruction/SelfChoiceBelief.lean#L31)
- def [historyWeight](../ATI/Reconstruction/SelfChoiceBelief.lean#L35)
- theorem [belief_of_history_equals_belief_of_own_choice](../ATI/Reconstruction/SelfChoiceBelief.lean#L39)
- theorem [actual_history_is_exactly_one_branch](../ATI/Reconstruction/SelfChoiceBelief.lean#L44)
- def [expectedByHistory](../ATI/Reconstruction/SelfChoiceBelief.lean#L54)
- def [expectedByOwnChoice](../ATI/Reconstruction/SelfChoiceBelief.lean#L57)
- theorem [expectation_semantics_invariant_under_history_pushforward](../ATI/Reconstruction/SelfChoiceBelief.lean#L61)
- def [expectedActualAmountNumerator](../ATI/Reconstruction/SelfChoiceBelief.lean#L67)
- def [equalPrior](../ATI/Reconstruction/SelfChoiceBelief.lean#L70)
- theorem [equal_prior_leaves_actual_choice_open](../ATI/Reconstruction/SelfChoiceBelief.lean#L78)
- theorem [equal_prior_expected_amount_is_same_for_either_actual_choice](../ATI/Reconstruction/SelfChoiceBelief.lean#L84)
- theorem [equal_prior_cannot_predict_own_choice_from_weights_alone](../ATI/Reconstruction/SelfChoiceBelief.lean#L91)
- theorem [expected_actual_amount_bounded_by_nine](../ATI/Reconstruction/SelfChoiceBelief.lean#L109)
- theorem [all_nine_distribution_is_expected_optimal](../ATI/Reconstruction/SelfChoiceBelief.lean#L115)
- theorem [strict_expected_loss_from_positive_six_weight](../ATI/Reconstruction/SelfChoiceBelief.lean#L122)

## ATI.Reconstruction.SelfPrediction

直接导入：无显式导入

- abbrev [Decider](../ATI/Reconstruction/SelfPrediction.lean#L5)
- abbrev [ActualChoice](../ATI/Reconstruction/SelfPrediction.lean#L6)
- def [ActualChoiceFromDecider](../ATI/Reconstruction/SelfPrediction.lean#L8)
- theorem [L_NCP](../ATI/Reconstruction/SelfPrediction.lean#L15)
- theorem [bool_diagonal_no_fixed_point](../ATI/Reconstruction/SelfPrediction.lean#L26)
- def [diagonalResponse](../ATI/Reconstruction/SelfPrediction.lean#L30)
- theorem [bool_L_NCP](../ATI/Reconstruction/SelfPrediction.lean#L33)
- def [Accurate](../ATI/Reconstruction/SelfPrediction.lean#L38)
- theorem [contrary_response_defeats_every_forecast](../ATI/Reconstruction/SelfPrediction.lean#L41)
- theorem [no_universal_closed_prediction](../ATI/Reconstruction/SelfPrediction.lean#L46)
- theorem [self_fulfilling_prediction_is_consistent](../ATI/Reconstruction/SelfPrediction.lean#L53)
- theorem [contrary_actual_result_exists](../ATI/Reconstruction/SelfPrediction.lean#L57)

## ATI.Reconstruction.SimulationSufficiencyAudit

直接导入：ATI.Reconstruction.GoalProgress, ATI.Reconstruction.Models

- inductive [Action](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L12)
- structure [Outcome](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L14)
- def [execute](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L18)
- def [model](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L22)
- def [goal](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L28)
- def [actual](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L35)
- def [occurs](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L36)
- theorem [predictions_exact](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L38)
- theorem [only_six_occurs](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L41)
- theorem [both_descriptions_satisfy_same_goal](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L46)
- theorem [actual_choice_governed](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L49)
- theorem [terminal_rule_holds](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L53)
- def [Maximal](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L57)
- theorem [actual_success_without_argmax](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L60)
- theorem [no_exact_total_progress_representation](../ATI/Reconstruction/SimulationSufficiencyAudit.lean#L70)

## ATI.Reconstruction.SubjectiveEvaluation

直接导入：无显式导入

- structure [SubjectivePurpose](../ATI/Reconstruction/SubjectiveEvaluation.lean#L7)
- structure [DecisionProbability](../ATI/Reconstruction/SubjectiveEvaluation.lean#L10)
- structure [ActionProjection](../ATI/Reconstruction/SubjectiveEvaluation.lean#L15)
- structure [CognitiveCertification](../ATI/Reconstruction/SubjectiveEvaluation.lean#L21)
- structure [System](../ATI/Reconstruction/SubjectiveEvaluation.lean#L26)
- def [CertifiedXcogn](../ATI/Reconstruction/SubjectiveEvaluation.lean#L31)
- theorem [certified_xcogn_is_one](../ATI/Reconstruction/SubjectiveEvaluation.lean#L34)
- def [expectation](../ATI/Reconstruction/SubjectiveEvaluation.lean#L43)
- def [subjectiveValue](../ATI/Reconstruction/SubjectiveEvaluation.lean#L47)
- def [PointwiseOrder](../ATI/Reconstruction/SubjectiveEvaluation.lean#L51)
- theorem [weighted_term_mono](../ATI/Reconstruction/SubjectiveEvaluation.lean#L56)
- theorem [subjectiveValue_mono](../ATI/Reconstruction/SubjectiveEvaluation.lean#L65)
- theorem [expectation_mono](../ATI/Reconstruction/SubjectiveEvaluation.lean#L75)
- theorem [common_scale_preserves_order](../ATI/Reconstruction/SubjectiveEvaluation.lean#L86)
- structure [PredictionCalibration](../ATI/Reconstruction/SubjectiveEvaluation.lean#L94)
- theorem [calibrated_amount_order_implies_score_order](../ATI/Reconstruction/SubjectiveEvaluation.lean#L99)
- def [Argmax](../ATI/Reconstruction/SubjectiveEvaluation.lean#L113)
- theorem [selected_by_subjectiveValue_is_argmax](../ATI/Reconstruction/SubjectiveEvaluation.lean#L116)

## ATI.Reconstruction.T19Chain

直接导入：ATI.Reconstruction.T19, ATI.Reconstruction.D16, ATI.Reconstruction.PStarRealizationDegree, ATI.Reconstruction.GeneratedPStarClosure, ATI.Reconstruction.DirectGeneration, Mathlib.Algebra.Order.BigOperators.Group.Finset

- def [historyOfStages](../ATI/Reconstruction/T19Chain.lean#L215)
- theorem [sum_filter_split](../ATI/Reconstruction/T19Chain.lean#L334)
- def [subEnumeration](../ATI/Reconstruction/T19Chain.lean#L348)
- theorem [span_decomposition](../ATI/Reconstruction/T19Chain.lean#L359)
- theorem [prefix_shift_ranking](../ATI/Reconstruction/T19Chain.lean#L372)
- theorem [expected_prefix_shift](../ATI/Reconstruction/T19Chain.lean#L376)
- theorem [qhat_prefix_shift](../ATI/Reconstruction/T19Chain.lean#L390)
- theorem [normalized_prefix_ranking](../ATI/Reconstruction/T19Chain.lean#L398)
- def [PStarWindowEvents](../ATI/Reconstruction/T19Chain.lean#L416)
- def [RelevantWindow](../ATI/Reconstruction/T19Chain.lean#L423)
- theorem [union_eq_beyond_plus_relevant](../ATI/Reconstruction/T19Chain.lean#L429)
- theorem [relevant_eq_prefix_plus_pstar](../ATI/Reconstruction/T19Chain.lean#L448)
- theorem [post_horizon_part_can_reverse_ranking](../ATI/Reconstruction/T19Chain.lean#L470)
- def [pstarDegreeOf](../ATI/Reconstruction/T19Chain.lean#L479)
- theorem [pstarDegreeOf_eq](../ATI/Reconstruction/T19Chain.lean#L483)
- def [pstar_f3_of_d7](../ATI/Reconstruction/T19Chain.lean#L490)
- theorem [degree_advancement_iff_f3](../ATI/Reconstruction/T19Chain.lean#L511)
- theorem [t19_end_to_end](../ATI/Reconstruction/T19Chain.lean#L531)
- theorem [t19_end_to_end_six_nine](../ATI/Reconstruction/T19Chain.lean#L561)
- theorem [t19_end_to_end_measured](../ATI/Reconstruction/T19Chain.lean#L596)
- def [degreeDominance](../ATI/Reconstruction/T19Chain.lean#L640)
- theorem [degreeAdvancement_of_definition](../ATI/Reconstruction/T19Chain.lean#L649)
- theorem [t19_end_to_end_d7](../ATI/Reconstruction/T19Chain.lean#L658)
- structure [T19Setup](../ATI/Reconstruction/T19Chain.lean#L697)
- def [T19Setup.F](../ATI/Reconstruction/T19Chain.lean#L715)
- structure [PStarChoice](../ATI/Reconstruction/T19Chain.lean#L730)
- theorem [T19Setup.main](../ATI/Reconstruction/T19Chain.lean#L743)
- structure [FiniteClosureWitness](../ATI/Reconstruction/T19Chain.lean#L764)
- def [FiniteClosureWitness.chi](../ATI/Reconstruction/T19Chain.lean#L786)
- theorem [FiniteClosureWitness.chi_eq_one](../ATI/Reconstruction/T19Chain.lean#L792)
- def [branchesWithChi](../ATI/Reconstruction/T19Chain.lean#L800)
- theorem [hall_of_witnesses](../ATI/Reconstruction/T19Chain.lean#L805)
- theorem [pstar_d24_eq_expected_M](../ATI/Reconstruction/T19Chain.lean#L814)
- theorem [T19Setup.pstar_root](../ATI/Reconstruction/T19Chain.lean#L845)
- theorem [T19Setup.pstar_selected](../ATI/Reconstruction/T19Chain.lean#L861)
- theorem [exists_upper_bound](../ATI/Reconstruction/T19Chain.lean#L891)
- theorem [T19Setup.pstar_possible](../ATI/Reconstruction/T19Chain.lean#L907)
- theorem [T19Setup.pstar_is_selected](../ATI/Reconstruction/T19Chain.lean#L931)
- structure [PStarGeneration](../ATI/Reconstruction/T19Chain.lean#L959)
- def [PrefixDecomposition](../ATI/Reconstruction/T19Chain.lean#L973)
- theorem [prefixDecomposition_holds](../ATI/Reconstruction/T19Chain.lean#L986)
- def [T19Setup.pstarSel](../ATI/Reconstruction/T19Chain.lean#L992)
- theorem [contentRule_eq_amount](../ATI/Reconstruction/T19Chain.lean#L1006)
- structure [FactualSameRule](../ATI/Reconstruction/T19Chain.lean#L1018)
- theorem [T19Setup.final](../ATI/Reconstruction/T19Chain.lean#L1033)
- theorem [T19Setup.final_three](../ATI/Reconstruction/T19Chain.lean#L1080)
- theorem [T19Setup.final_d24](../ATI/Reconstruction/T19Chain.lean#L1110)
- theorem [T19Setup.final_three_d24](../ATI/Reconstruction/T19Chain.lean#L1140)
- def [SameRuleChi](../ATI/Reconstruction/T19Chain.lean#L1196)
- theorem [qhat_eq_expected_chiM](../ATI/Reconstruction/T19Chain.lean#L1202)
- theorem [sum_mul_div](../ATI/Reconstruction/T19Chain.lean#L1212)
- theorem [degree_is_expected_branch_degree](../ATI/Reconstruction/T19Chain.lean#L1223)
- theorem [general_purpose_transport](../ATI/Reconstruction/T19Chain.lean#L1235)
- theorem [pstar_prefers_iff](../ATI/Reconstruction/T19Chain.lean#L1271)
- theorem [min_cost_optimal_iff](../ATI/Reconstruction/T19Chain.lean#L1276)
- theorem [richer_process_wins](../ATI/Reconstruction/T19Chain.lean#L1281)
- structure [EvaluativeState](../ATI/Reconstruction/T19Chain.lean#L1303)
- def [KnowinglyInferior](../ATI/Reconstruction/T19Chain.lean#L1307)
- theorem [not_violation_of_recognized_top](../ATI/Reconstruction/T19Chain.lean#L1311)
- structure [AgentProcess](../ATI/Reconstruction/T19Chain.lean#L1318)
- def [AgentProcess.Governed](../ATI/Reconstruction/T19Chain.lean#L1329)
- theorem [AgentProcess.recognized_iff](../ATI/Reconstruction/T19Chain.lean#L1332)
- theorem [AgentProcess.governed_before](../ATI/Reconstruction/T19Chain.lean#L1340)
- theorem [AgentProcess.governed_after_maximal](../ATI/Reconstruction/T19Chain.lean#L1345)
- theorem [AgentProcess.governed_after_maximizes_expected_M](../ATI/Reconstruction/T19Chain.lean#L1352)
- theorem [AgentProcess.normative_jump](../ATI/Reconstruction/T19Chain.lean#L1363)
- theorem [AgentProcess.horizon_extends](../ATI/Reconstruction/T19Chain.lean#L1373)
- def [localPart](../ATI/Reconstruction/T19Chain.lean#L1384)
- def [afterPart](../ATI/Reconstruction/T19Chain.lean#L1388)
- theorem [contentRule_split](../ATI/Reconstruction/T19Chain.lean#L1392)
- theorem [sum_mul_add](../ATI/Reconstruction/T19Chain.lean#L1398)
- theorem [expected_window_split](../ATI/Reconstruction/T19Chain.lean#L1408)
- theorem [pstar_prefers_iff_from_branches](../ATI/Reconstruction/T19Chain.lean#L1421)
- structure [UnreflectedAgent](../ATI/Reconstruction/T19Chain.lean#L1455)
- def [UnreflectedAgent.Governed](../ATI/Reconstruction/T19Chain.lean#L1462)
- theorem [UnreflectedAgent.governed_although_mf_lower](../ATI/Reconstruction/T19Chain.lean#L1466)
- def [proxyShort](../ATI/Reconstruction/T19Chain.lean#L1475)
- def [routeEL](../ATI/Reconstruction/T19Chain.lean#L1476)
- def [routeEA](../ATI/Reconstruction/T19Chain.lean#L1477)
- theorem [cognitive_insufficiency_example](../ATI/Reconstruction/T19Chain.lean#L1479)
- theorem [no_gap_if_aligned](../ATI/Reconstruction/T19Chain.lean#L1487)
- structure [ClosedAgent](../ATI/Reconstruction/T19Chain.lean#L1509)
- theorem [ClosedAgent.closed_never_acquires](../ATI/Reconstruction/T19Chain.lean#L1513)
- def [opposedState](../ATI/Reconstruction/T19Chain.lean#L1520)
- theorem [opposed_purposes_every_choice_inferior](../ATI/Reconstruction/T19Chain.lean#L1524)
- theorem [declared_constraints_make_any_choice_governed](../ATI/Reconstruction/T19Chain.lean#L1551)
- structure [CapacityAgent](../ATI/Reconstruction/T19Chain.lean#L1558)
- theorem [CapacityAgent.root_top_governed](../ATI/Reconstruction/T19Chain.lean#L1567)
- theorem [constrained_value_le](../ATI/Reconstruction/T19Chain.lean#L1578)
- structure [EvolvingAgent](../ATI/Reconstruction/T19Chain.lean#L1599)
- def [EvolvingAgent.Governed](../ATI/Reconstruction/T19Chain.lean#L1613)
- theorem [EvolvingAgent.chooses_improvement](../ATI/Reconstruction/T19Chain.lean#L1617)
- theorem [EvolvingAgent.becomes_open](../ATI/Reconstruction/T19Chain.lean#L1628)
- theorem [ClosedAgent.never_reaches](../ATI/Reconstruction/T19Chain.lean#L1667)
- structure [StagedAgent](../ATI/Reconstruction/T19Chain.lean#L1686)
- theorem [StagedAgent.generates_mono](../ATI/Reconstruction/T19Chain.lean#L1698)
- theorem [StagedAgent.pstar_after_improvement](../ATI/Reconstruction/T19Chain.lean#L1704)
- theorem [StagedAgent.never_without_O2](../ATI/Reconstruction/T19Chain.lean#L1709)
- structure [StagedAgent](../ATI/Reconstruction/T19Chain.lean#L1739)
- theorem [StagedAgent.generates_mono](../ATI/Reconstruction/T19Chain.lean#L1751)
- theorem [StagedAgent.pstar_enters](../ATI/Reconstruction/T19Chain.lean#L1759)
- theorem [StagedAgent.never_without_generation](../ATI/Reconstruction/T19Chain.lean#L1765)
- structure [PStarOnlyStage](../ATI/Reconstruction/T19Chain.lean#L1774)
- theorem [PStarOnlyStage.gains_generation](../ATI/Reconstruction/T19Chain.lean#L1789)
- structure [ClosedChooser](../ATI/Reconstruction/T19Chain.lean#L1812)
- theorem [ClosedChooser.mf_never_recognized](../ATI/Reconstruction/T19Chain.lean#L1821)
- theorem [ClosedChooser.deviation_passes](../ATI/Reconstruction/T19Chain.lean#L1826)
- def [exClosed](../ATI/Reconstruction/T19Chain.lean#L1838)
- def [exState](../ATI/Reconstruction/T19Chain.lean#L1840)
- def [exChooser](../ATI/Reconstruction/T19Chain.lean#L1844)
- theorem [closed_deviation_example](../ATI/Reconstruction/T19Chain.lean#L1853)
- def [DeclaredGoverned](../ATI/Reconstruction/T19Chain.lean#L1878)
- theorem [tcap_declared_vacuous](../ATI/Reconstruction/T19Chain.lean#L1881)
- theorem [tcap_capacity_excludes](../ATI/Reconstruction/T19Chain.lean#L1885)
- theorem [tcap_contrast](../ATI/Reconstruction/T19Chain.lean#L1893)
- theorem [tcap](../ATI/Reconstruction/T19Chain.lean#L1899)
- theorem [governed_iff_top](../ATI/Reconstruction/T19Chain.lean#L1929)
- theorem [governed_iff_root_optimal](../ATI/Reconstruction/T19Chain.lean#L1939)
- theorem [rep_optimal_exists](../ATI/Reconstruction/T19Chain.lean#L1952)
- theorem [root_governed_choice_exists](../ATI/Reconstruction/T19Chain.lean#L1963)
- structure [RootProblem](../ATI/Reconstruction/T19Chain.lean#L1990)
- def [RootProblem.GovernedAt](../ATI/Reconstruction/T19Chain.lean#L1995)
- def [RootProblem.Dominates](../ATI/Reconstruction/T19Chain.lean#L2000)
- def [RootProblem.OptimalAt](../ATI/Reconstruction/T19Chain.lean#L2005)
- theorem [RootProblem.governedAt_iff_optimalAt](../ATI/Reconstruction/T19Chain.lean#L2009)
- theorem [RootProblem.dominates_iff](../ATI/Reconstruction/T19Chain.lean#L2024)
- theorem [RootProblem.dominating_rule_exists](../ATI/Reconstruction/T19Chain.lean#L2029)
- def [roadProblem](../ATI/Reconstruction/T19Chain.lean#L2046)
- def [habitRule](../ATI/Reconstruction/T19Chain.lean#L2051)
- theorem [habit_lucky_today](../ATI/Reconstruction/T19Chain.lean#L2053)
- theorem [habit_not_dominating](../ATI/Reconstruction/T19Chain.lean#L2059)
- theorem [evaluation_rule_dominates](../ATI/Reconstruction/T19Chain.lean#L2065)
- structure [Prospect](../ATI/Reconstruction/T19Chain.lean#L2092)
- def [Prospect.expect](../ATI/Reconstruction/T19Chain.lean#L2097)
- def [Prospect.Normalized](../ATI/Reconstruction/T19Chain.lean#L2101)
- def [ChoiceEquiv](../ATI/Reconstruction/T19Chain.lean#L2105)
- theorem [ChoiceEquiv.same_optimal](../ATI/Reconstruction/T19Chain.lean#L2110)
- theorem [expect_affine](../ATI/Reconstruction/T19Chain.lean#L2125)
- theorem [affine_choiceEquiv](../ATI/Reconstruction/T19Chain.lean#L2136)
- theorem [ratio_choiceEquiv](../ATI/Reconstruction/T19Chain.lean#L2151)
- def [gambleProspect](../ATI/Reconstruction/T19Chain.lean#L2162)
- def [sureProspect](../ATI/Reconstruction/T19Chain.lean#L2165)
- theorem [square_not_choiceEquiv](../ATI/Reconstruction/T19Chain.lean#L2167)
- structure [DynProblem](../ATI/Reconstruction/T19Chain.lean#L2202)
- def [DynProblem.V](../ATI/Reconstruction/T19Chain.lean#L2207)
- def [DynProblem.Q](../ATI/Reconstruction/T19Chain.lean#L2213)
- def [DynProblem.total](../ATI/Reconstruction/T19Chain.lean#L2218)
- theorem [DynProblem.V_succ](../ATI/Reconstruction/T19Chain.lean#L2223)
- theorem [DynProblem.total_succ](../ATI/Reconstruction/T19Chain.lean#L2227)
- theorem [DynProblem.total_le_V](../ATI/Reconstruction/T19Chain.lean#L2232)
- theorem [DynProblem.greedy_total_eq_V](../ATI/Reconstruction/T19Chain.lean#L2245)
- def [DynProblem.correctRep](../ATI/Reconstruction/T19Chain.lean#L2262)
- theorem [DynProblem.dominance_realizes](../ATI/Reconstruction/T19Chain.lean#L2267)
- theorem [DynProblem.dominance_ratio_one](../ATI/Reconstruction/T19Chain.lean#L2276)
- theorem [DynProblem.approx_dominance](../ATI/Reconstruction/T19Chain.lean#L2283)
- structure [MultiProblem](../ATI/Reconstruction/T19Chain.lean#L2324)
- def [MultiProblem.CommonOptimal](../ATI/Reconstruction/T19Chain.lean#L2330)
- def [MultiProblem.Dominates](../ATI/Reconstruction/T19Chain.lean#L2334)
- theorem [MultiProblem.dominates_exists_iff](../ATI/Reconstruction/T19Chain.lean#L2338)
- theorem [MultiProblem.conflict_no_rule](../ATI/Reconstruction/T19Chain.lean#L2347)
- theorem [MultiProblem.locally_equivalent_coexist](../ATI/Reconstruction/T19Chain.lean#L2354)
- theorem [MultiProblem.held_purposes_no_conflict](../ATI/Reconstruction/T19Chain.lean#L2373)
- theorem [MultiProblem.root_exists](../ATI/Reconstruction/T19Chain.lean#L2379)
- theorem [MultiProblem.retained_contradiction_violates](../ATI/Reconstruction/T19Chain.lean#L2404)
- def [factualQ](../ATI/Reconstruction/T19Chain.lean#L2415)
- theorem [impossible_root_ties](../ATI/Reconstruction/T19Chain.lean#L2419)
- theorem [impossible_root_subpurposes_carry](../ATI/Reconstruction/T19Chain.lean#L2427)
- theorem [no_time_preference](../ATI/Reconstruction/T19Chain.lean#L2454)
- def [windowTotal](../ATI/Reconstruction/T19Chain.lean#L2460)
- theorem [certain_window_no_discount](../ATI/Reconstruction/T19Chain.lean#L2463)
- theorem [later_better_iff](../ATI/Reconstruction/T19Chain.lean#L2468)
- theorem [ruin_caution](../ATI/Reconstruction/T19Chain.lean#L2482)
- theorem [ruin_example](../ATI/Reconstruction/T19Chain.lean#L2486)
- def [RootProblem.oppLoss](../ATI/Reconstruction/T19Chain.lean#L2504)
- theorem [RootProblem.oppLoss_nonneg](../ATI/Reconstruction/T19Chain.lean#L2508)
- theorem [RootProblem.governedAt_iff_oppLoss_zero](../ATI/Reconstruction/T19Chain.lean#L2514)
- def [ownRoad](../ATI/Reconstruction/T19Chain.lean#L2532)
- def [mRoad](../ATI/Reconstruction/T19Chain.lean#L2536)
- theorem [own_zero_M_positive](../ATI/Reconstruction/T19Chain.lean#L2540)
- def [allocIncr](../ATI/Reconstruction/T19Chain.lean#L2555)
- theorem [allocIncr_antitone](../ATI/Reconstruction/T19Chain.lean#L2557)
- theorem [local_max_global](../ATI/Reconstruction/T19Chain.lean#L2570)
- theorem [global_max_local](../ATI/Reconstruction/T19Chain.lean#L2615)
- theorem [split_allocIncr_antitone](../ATI/Reconstruction/T19Chain.lean#L2628)
- theorem [two_subpurpose_allocation](../ATI/Reconstruction/T19Chain.lean#L2649)
- theorem [RootProblem.dominates_iff_deviation_zero](../ATI/Reconstruction/T19Chain.lean#L2681)
- theorem [habit_deviation](../ATI/Reconstruction/T19Chain.lean#L2688)
- def [realityDeviation](../ATI/Reconstruction/T19Chain.lean#L2694)
- theorem [shortfall_decomposition](../ATI/Reconstruction/T19Chain.lean#L2700)
- structure [IdealTarget](../ATI/Reconstruction/T19Chain.lean#L2724)
- theorem [IdealTarget.factual_zero](../ATI/Reconstruction/T19Chain.lean#L2734)
- theorem [IdealTarget.collapsed_governs_nothing](../ATI/Reconstruction/T19Chain.lean#L2739)
- def [RootProblem.ExcludesFrom](../ATI/Reconstruction/T19Chain.lean#L2747)
- theorem [IdealTarget.collapsed_fails_nonvacuity](../ATI/Reconstruction/T19Chain.lean#L2750)
- def [displacementTarget](../ATI/Reconstruction/T19Chain.lean#L2756)
- theorem [idealTarget_ranks_before](../ATI/Reconstruction/T19Chain.lean#L2766)
- def [discountedEval](../ATI/Reconstruction/T19Chain.lean#L2782)
- theorem [discount_reversal](../ATI/Reconstruction/T19Chain.lean#L2784)
- def [undiscountedEval](../ATI/Reconstruction/T19Chain.lean#L2789)
- theorem [undiscounted_no_reversal](../ATI/Reconstruction/T19Chain.lean#L2791)
- structure [PurposeSetProcess](../ATI/Reconstruction/T19Chain.lean#L2810)
- def [PurposeSetProcess.Expanding](../ATI/Reconstruction/T19Chain.lean#L2813)
- def [PurposeSetProcess.Shrinking](../ATI/Reconstruction/T19Chain.lean#L2816)
- def [PurposeSetProcess.Progressive](../ATI/Reconstruction/T19Chain.lean#L2819)
- theorem [PurposeSetProcess.shrinking_subset](../ATI/Reconstruction/T19Chain.lean#L2822)
- theorem [PurposeSetProcess.expanding_superset](../ATI/Reconstruction/T19Chain.lean#L2829)
- theorem [PurposeSetProcess.shrinking_stabilizes](../ATI/Reconstruction/T19Chain.lean#L2836)
- theorem [PurposeSetProcess.expanding_conflict_persists](../ATI/Reconstruction/T19Chain.lean#L2860)
- abbrev [Traj](../ATI/Reconstruction/T19Chain.lean#L2898)
- def [histState](../ATI/Reconstruction/T19Chain.lean#L2901)
- theorem [histState_time](../ATI/Reconstruction/T19Chain.lean#L2904)
- theorem [histState_no_recurrence](../ATI/Reconstruction/T19Chain.lean#L2908)
- theorem [histState_agree](../ATI/Reconstruction/T19Chain.lean#L2912)
- theorem [histState_eq_of_agree](../ATI/Reconstruction/T19Chain.lean#L2918)
- def [physTarget](../ATI/Reconstruction/T19Chain.lean#L2928)
- theorem [physTarget_iff](../ATI/Reconstruction/T19Chain.lean#L2931)
- structure [Content](../ATI/Reconstruction/T19Chain.lean#L2936)
- def [ReachedIn](../ATI/Reconstruction/T19Chain.lean#L2944)
- def [Content.targetSet](../ATI/Reconstruction/T19Chain.lean#L2948)
- theorem [Content.reached_iff](../ATI/Reconstruction/T19Chain.lean#L2951)
- def [AchievedBy](../ATI/Reconstruction/T19Chain.lean#L2966)
- theorem [achievedBy_mono](../ATI/Reconstruction/T19Chain.lean#L2970)
- theorem [achievedBy_causal](../ATI/Reconstruction/T19Chain.lean#L2975)
- theorem [first_transition](../ATI/Reconstruction/T19Chain.lean#L2988)
- def [stateTarget](../ATI/Reconstruction/T19Chain.lean#L3002)
- def [maintain](../ATI/Reconstruction/T19Chain.lean#L3011)
- def [byDeadline](../ATI/Reconstruction/T19Chain.lean#L3026)
- def [untilC](../ATI/Reconstruction/T19Chain.lean#L3039)
- def [ifThen](../ATI/Reconstruction/T19Chain.lean#L3056)
- def [periodicFamily](../ATI/Reconstruction/T19Chain.lean#L3075)
- theorem [physTarget_reached_iff](../ATI/Reconstruction/T19Chain.lean#L3080)
- theorem [physTarget_stays](../ATI/Reconstruction/T19Chain.lean#L3088)
- theorem [return_separates](../ATI/Reconstruction/T19Chain.lean#L3094)
- structure [SocialRep](../ATI/Reconstruction/T19Chain.lean#L3127)
- def [SocialRep.problemOf](../ATI/Reconstruction/T19Chain.lean#L3134)
- def [SocialRep.modelOf](../ATI/Reconstruction/T19Chain.lean#L3139)
- theorem [SocialRep.predicts](../ATI/Reconstruction/T19Chain.lean#L3143)
- theorem [RootProblem.dominates_unique](../ATI/Reconstruction/T19Chain.lean#L3152)
- theorem [RootProblem.coordinate](../ATI/Reconstruction/T19Chain.lean#L3163)
- theorem [adopting_wrong_estimates](../ATI/Reconstruction/T19Chain.lean#L3175)
- abbrev [HTarget](../ATI/Reconstruction/T19Chain.lean#L3214)
- def [MoreSpecific](../ATI/Reconstruction/T19Chain.lean#L3216)
- theorem [MoreSpecific.refl](../ATI/Reconstruction/T19Chain.lean#L3218)
- theorem [MoreSpecific.trans](../ATI/Reconstruction/T19Chain.lean#L3221)
- theorem [refine_reached](../ATI/Reconstruction/T19Chain.lean#L3225)
- theorem [union_reached_iff](../ATI/Reconstruction/T19Chain.lean#L3230)
- theorem [inter_reached_both](../ATI/Reconstruction/T19Chain.lean#L3240)
- def [bothBy](../ATI/Reconstruction/T19Chain.lean#L3245)
- def [flipTraj](../ATI/Reconstruction/T19Chain.lean#L3249)
- theorem [both_not_inter](../ATI/Reconstruction/T19Chain.lean#L3251)
- def [JointlySufficient](../ATI/Reconstruction/T19Chain.lean#L3262)
- theorem [JointlySufficient.achieves](../ATI/Reconstruction/T19Chain.lean#L3266)

## ATI.Reconstruction.T19ProspectiveAssembly

直接导入：ATI.Reconstruction.PurposeT19Argmax, ATI.Reconstruction.NormativePurpose, ATI.Reconstruction.SEPProspectiveJudgment

- theorem [t19_to_adopted_prospective_norm](../ATI/Reconstruction/T19ProspectiveAssembly.lean#L33)
- theorem [compliant_t19_reader_excludes_lower](../ATI/Reconstruction/T19ProspectiveAssembly.lean#L66)

## ATI.Reconstruction.T19SimulationCalibration

直接导入：ATI.Reconstruction.GoalProgress

- structure [ExactSimulation](../ATI/Reconstruction/T19SimulationCalibration.lean#L15)
- theorem [candidate_amount_eq_t19_amount](../ATI/Reconstruction/T19SimulationCalibration.lean#L29)
- theorem [target_iff_calibrated_candidate_maximal](../ATI/Reconstruction/T19SimulationCalibration.lean#L40)

## ATI.Reconstruction.TargetContentAudit

直接导入：ATI.Reconstruction.StandingModel, ATI.Reconstruction.ProspectiveChoice

- def [encodedCompletion](../ATI/Reconstruction/TargetContentAudit.lean#L13)
- theorem [completion_accepts_six](../ATI/Reconstruction/TargetContentAudit.lean#L17)
- theorem [completion_accepts_nine](../ATI/Reconstruction/TargetContentAudit.lean#L20)
- theorem [no_equivalence_to_six_rejecting_goal](../ATI/Reconstruction/TargetContentAudit.lean#L25)
- theorem [positive_weight_content_is_unchanged](../ATI/Reconstruction/TargetContentAudit.lean#L35)
- def [amountGoal](../ATI/Reconstruction/TargetContentAudit.lean#L47)
- theorem [six_and_nine_totals_have_same_encoded_target](../ATI/Reconstruction/TargetContentAudit.lean#L52)
- theorem [every_current_t19_conclusion_holds_at_completion](../ATI/Reconstruction/TargetContentAudit.lean#L65)
- theorem [no_current_derivation_of_goal_rejecting_completion](../ATI/Reconstruction/TargetContentAudit.lean#L73)

## ATI.Reconstruction.TerminalDecision

直接导入：ATI.Reconstruction.PurposeStructure

- def [Achievable](../ATI/Reconstruction/TerminalDecision.lean#L15)
- def [Rule](../ATI/Reconstruction/TerminalDecision.lean#L20)
- theorem [known_failure_is_not_selected](../ATI/Reconstruction/TerminalDecision.lean#L24)
- theorem [equivalent_preserves_terminal_rule](../ATI/Reconstruction/TerminalDecision.lean#L31)

## ATI.Reconstruction.WeakDominanceFoundation

直接导入：ATI.Reconstruction.D7Action

- structure [PreChoice](../ATI/Reconstruction/WeakDominanceFoundation.lean#L15)
- def [PureWeakTarget](../ATI/Reconstruction/WeakDominanceFoundation.lean#L19)
- def [CompletionOnly](../ATI/Reconstruction/WeakDominanceFoundation.lean#L25)
- def [Admits](../ATI/Reconstruction/WeakDominanceFoundation.lean#L32)
- theorem [weak_no_prerequisite_exclusion](../ATI/Reconstruction/WeakDominanceFoundation.lean#L39)
- theorem [universal_target_no_destruction](../ATI/Reconstruction/WeakDominanceFoundation.lean#L47)
- theorem [weak_no_comparison](../ATI/Reconstruction/WeakDominanceFoundation.lean#L55)
- theorem [weak_admits_iff_represented](../ATI/Reconstruction/WeakDominanceFoundation.lean#L64)
- theorem [weak_no_constraint_effect](../ATI/Reconstruction/WeakDominanceFoundation.lean#L76)
- def [decisionFor](../ATI/Reconstruction/WeakDominanceFoundation.lean#L87)
- def [weakD7AnySelection](../ATI/Reconstruction/WeakDominanceFoundation.lean#L99)
- theorem [weak_constraint_channel_inert](../ATI/Reconstruction/WeakDominanceFoundation.lean#L115)
- def [sixNineContext](../ATI/Reconstruction/WeakDominanceFoundation.lean#L127)
- def [noAdvance](../ATI/Reconstruction/WeakDominanceFoundation.lean#L131)
- theorem [sixNineWeak](../ATI/Reconstruction/WeakDominanceFoundation.lean#L133)
- theorem [noAdvanceCompletionOnly](../ATI/Reconstruction/WeakDominanceFoundation.lean#L139)
- theorem [sixNineBothAdmitted](../ATI/Reconstruction/WeakDominanceFoundation.lean#L145)
- inductive [TerminalMeans](../ATI/Reconstruction/WeakDominanceFoundation.lean#L156)
- structure [TerminalDescription](../ATI/Reconstruction/WeakDominanceFoundation.lean#L158)
- def [terminalContext](../ATI/Reconstruction/WeakDominanceFoundation.lean#L162)
- def [terminalGoal](../ATI/Reconstruction/WeakDominanceFoundation.lean#L170)
- theorem [terminalWeak](../ATI/Reconstruction/WeakDominanceFoundation.lean#L173)
- theorem [stop_no_justified_prerequisite_rejection](../ATI/Reconstruction/WeakDominanceFoundation.lean#L179)
- theorem [stop_admitted](../ATI/Reconstruction/WeakDominanceFoundation.lean#L185)
- def [thresholdContext](../ATI/Reconstruction/WeakDominanceFoundation.lean#L191)
- def [thresholdGoal](../ATI/Reconstruction/WeakDominanceFoundation.lean#L195)
- def [thresholdAdvances](../ATI/Reconstruction/WeakDominanceFoundation.lean#L198)
- theorem [threshold_rejects_zero](../ATI/Reconstruction/WeakDominanceFoundation.lean#L200)
- theorem [threshold_accepts_six](../ATI/Reconstruction/WeakDominanceFoundation.lean#L204)
- theorem [threshold_accepts_nine](../ATI/Reconstruction/WeakDominanceFoundation.lean#L209)

## ATI.Reconstruction.WeakDominanceRegression

直接导入：ATI.Reconstruction.PreChoiceMechanism

- inductive [Route](../ATI/Reconstruction/WeakDominanceRegression.lean#L8)
- structure [Arrival](../ATI/Reconstruction/WeakDominanceRegression.lean#L9)
- def [station](../ATI/Reconstruction/WeakDominanceRegression.lean#L13)
- def [routes](../ATI/Reconstruction/WeakDominanceRegression.lean#L18)
- def [arrivalAdvance](../ATI/Reconstruction/WeakDominanceRegression.lean#L25)
- theorem [station_does_not_force_detour](../ATI/Reconstruction/WeakDominanceRegression.lean#L32)
- theorem [station_rejects_missed](../ATI/Reconstruction/WeakDominanceRegression.lean#L39)
- theorem [incomparable_candidates_remain_admitted](../ATI/Reconstruction/WeakDominanceRegression.lean#L44)
- def [singleRoute](../ATI/Reconstruction/WeakDominanceRegression.lean#L48)
- theorem [single_available_means_remains_admitted](../ATI/Reconstruction/WeakDominanceRegression.lean#L52)
- def [mistakenDecision](../ATI/Reconstruction/WeakDominanceRegression.lean#L56)
- def [mistakenDominance](../ATI/Reconstruction/WeakDominanceRegression.lean#L59)
- theorem [compliant_prediction_can_fail_in_fact](../ATI/Reconstruction/WeakDominanceRegression.lean#L67)
- theorem [nonempty_constraint_does_not_force_maximum](../ATI/Reconstruction/WeakDominanceRegression.lean#L73)
