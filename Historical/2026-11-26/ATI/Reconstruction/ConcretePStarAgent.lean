import ATI.Reconstruction.PStarCompatibleModel
import ATI.Reconstruction.FirstOrderPolicyT19
import ATI.Reconstruction.ImprovementNecessity

/-! One scene for the finite T19 reflection and the complete numeric purpose.
The policy-formation mechanism is intentionally not inferred from thin
`Governs`; it must be supplied by a concrete decision process. -/
namespace ATI.Reconstruction.ConcretePStarAgent

open PurposeStructure PurposeSelfReference
open PStarCompatibleModel

/-- The post-reflection decision state occurs on the supplied actual state
trajectory, rather than being an off-trajectory configuration. -/
def afterReflection : State := stateAt 1

def model : Model State Unit State where
  present := fun _ _ => True
  predicts := fun _ _ => terminal
  selected := fun x _ => x = afterReflection
  selected_present := by
    intro _ _ _
    trivial

private theorem root_realized_terminal
    (root : HistoricalClosure.Selected agent stateAt horizon) :
    Achievement.Realized agent.history
      (HistoricalClosure.achievementSpan context) root.val terminal := by
  have all := (FiniteClosureContent.all_achieved_iff_full_amount
    (HistoricalClosure.closureFrame context) Models.natCarrier
    weight events positive terminal).2 terminal_achieves_pstar
  exact (HistoricalClosure.selected_achievement_equivalent context root terminal).mpr
    (all root)

def meaning : PurposeT19.RootMeaning context model where
  data := fun root => {
    condition := fun _ outcome =>
      Achievement.Realized agent.history
        (HistoricalClosure.achievementSpan context) root.val outcome
    necessary := by
      intro _ _ h
      exact h
    directs := fun x token =>
      Achievement.Realized agent.history
        (HistoricalClosure.achievementSpan context) root.val
        (model.predicts x token)
    evaluation := by
      intro _ _ _
      exact Iff.rfl
  }
  faithful_governs := by
    intro root x _ token _
    exact root_realized_terminal root

def numericPurpose : Purpose model :=
  PurposeT19.numericPurpose context model meaning Models.natCarrier
    weight events positive

def registry : Registry model Goal Unit where
  purpose := fun _ => numericPurpose
  held := fun x p => agent.root x p
  referencePresent := fun x _ => x = afterReflection
  denotes := fun _ => .good

theorem same_object : registry.purpose .good = numericPurpose := rfl

theorem numeric_governs_after : Governs numericPurpose afterReflection := by
  apply (PurposeT19.numeric_preserves_governance context model meaning
    Models.natCarrier weight events positive afterReflection).mpr
  intro root token _
  exact root_realized_terminal root

def registeredD7 : RegisteredD7Purpose agent registry where
  faithful_governs := by
    intro x p _ token selected
    change x = afterReflection at selected
    subst x
    exact numeric_governs_after token rfl

theorem before_ne_after : before ≠ afterReflection := by decide

theorem before_on_actual_trajectory : before = stateAt 0 := rfl

theorem after_on_actual_trajectory : afterReflection = stateAt 1 := rfl

theorem before_not_operative : ¬ agent.operative before .good := by
  simp [agent, active, before, Models.held]

theorem after_operative : agent.operative afterReflection .good := by
  simp [agent, active, afterReflection, stateAt, Models.held]

def reflection : ContentReflection.Reflection State Goal where
  targetContent := PStarCompatibleModel.reflection.targetContent
  recognizes := PStarCompatibleModel.reflection.recognizes
  step := fun x y => x = before ∧ y = afterReflection

theorem recognized : reflection.recognizes before .good :=
  PStarCompatibleModel.recognized

theorem completed :
    T19.CompletedIndependentReflection agent
      (HistoricalClosure.achievementSpan context) stateAt horizon
      reflection before afterReflection := by
  constructor
  · exact ⟨rfl, rfl⟩
  · intro p _ recognizedP
    rcases recognizedP with h | h
    · subst p
      exact ⟨by simp [agent, active, afterReflection, stateAt, Models.held], True.intro⟩
    · subst p
      exact ⟨by simp [agent, active, afterReflection, stateAt, Models.held], True.intro⟩

theorem t19_same_purpose_governs :
    agent.operative afterReflection .good ∧ agent.root afterReflection .good ∧
    Governs numericPurpose afterReflection := by
  have result := PurposeT19.t19_numeric_governs_after_registered_reflection
    context model meaning Models.natCarrier weight events positive
    norms sourceRules before afterReflection highest roots roots_nonempty roots_complete
    reflection .good (fun _ => Iff.rfl) recognized completed
    registry registeredD7 same_object
  exact ⟨result.2.1, result.2.2.2.1, result.2.2.2.2.1⟩

theorem own_reflected_purpose : OwnPurpose registry afterReflection () .good :=
  ⟨rfl, rfl, t19_same_purpose_governs.2.1⟩

open FirstOrderPolicy FirstOrderPolicyD7

private theorem choice_policy_ext {π σ : ChoicePolicy Bool}
    (h : ∀ m, π.weight m = σ.weight m) : π = σ := by
  cases π with
  | mk w _ _ =>
    cases σ with
    | mk v _ _ =>
      have weights : w = v := funext h
      subst v
      rfl

/-- An operational Bool formation step. It transfers the current mass from
the lower-valued means to the higher-valued means; it contains no 6/9 constants
and no final-policy or ArgMax predicate. -/
def formationOutput (q : Bool → ℚ) (initial : ChoicePolicy Bool) : ChoicePolicy Bool :=
  if q false < q true then
    transferredPolicy initial false true (initial.weight false)
      (by decide) le_rfl (initial.nonnegative false)
  else if q true < q false then
    transferredPolicy initial true false (initial.weight true)
      (by decide) le_rfl (initial.nonnegative true)
  else initial

def Issued (q : Bool → ℚ) (π : ChoicePolicy Bool) : Prop :=
  ∃ initial, π = formationOutput q initial

private theorem policy_value_le_true (q : Bool → ℚ) (σ : ChoicePolicy Bool)
    (h : q false ≤ q true) : policyValue q σ ≤ q true := by
  have hv : policyValue q σ =
      σ.weight false * q false + σ.weight true * q true := by
    simp [policyValue, add_comm]
  have hn : σ.weight false + σ.weight true = 1 := by
    simpa [add_comm] using σ.normalized
  have hp : 0 ≤ σ.weight false * (q true - q false) :=
    mul_nonneg (σ.nonnegative false) (sub_nonneg.mpr h)
  nlinarith [congrArg (fun z : ℚ => z * q true) hn]

private theorem policy_value_le_false (q : Bool → ℚ) (σ : ChoicePolicy Bool)
    (h : q true ≤ q false) : policyValue q σ ≤ q false := by
  have hv : policyValue q σ =
      σ.weight false * q false + σ.weight true * q true := by
    simp [policyValue, add_comm]
  have hn : σ.weight false + σ.weight true = 1 := by
    simpa [add_comm] using σ.normalized
  have hp : 0 ≤ σ.weight true * (q false - q true) :=
    mul_nonneg (σ.nonnegative true) (sub_nonneg.mpr h)
  nlinarith [congrArg (fun z : ℚ => z * q false) hn]

private theorem output_value_true (q : Bool → ℚ) (initial : ChoicePolicy Bool)
    (h : q false < q true) : policyValue q (formationOutput q initial) = q true := by
  rw [formationOutput, if_pos h]
  rw [transfer_policy_value q initial false true (initial.weight false) _ (fun _ => rfl)]
  simp [policyValue, add_comm]
  have hn : initial.weight false + initial.weight true = 1 := by
    simpa [add_comm] using initial.normalized
  calc
    initial.weight false * (q true - q false) +
        (initial.weight false * q false + initial.weight true * q true) =
        (initial.weight false + initial.weight true) * q true := by ring
    _ = q true := by rw [hn]; ring

private theorem output_value_false (q : Bool → ℚ) (initial : ChoicePolicy Bool)
    (h : q true < q false) : policyValue q (formationOutput q initial) = q false := by
  have hn : initial.weight false + initial.weight true = 1 := by
    simpa [add_comm] using initial.normalized
  unfold formationOutput
  rw [if_neg (not_lt_of_ge (le_of_lt h)), if_pos h]
  rw [transfer_policy_value q initial true false (initial.weight true) _ (fun _ => rfl)]
  simp [policyValue, add_comm]
  calc
    initial.weight false * q false + initial.weight true * q true +
        initial.weight true * (q false - q true) =
        (initial.weight false + initial.weight true) * q false := by ring
    _ = q false := by rw [hn]; ring

private theorem policy_value_of_tie (q : Bool → ℚ) (σ : ChoicePolicy Bool)
    (equal : q false = q true) : policyValue q σ = q true := by
  have hn : σ.weight false + σ.weight true = 1 := by
    simpa [add_comm] using σ.normalized
  simp [policyValue, add_comm, equal]
  calc
    σ.weight false * q true + σ.weight true * q true =
        (σ.weight false + σ.weight true) * q true := by ring
    _ = q true := by rw [hn]; ring

/-- The issued result of the explicit transfer procedure cannot have a
higher pure-Q policy-value competitor. This is proved from the procedure,
not used to define `Issued`. -/
theorem issued_value_ge (q : Bool → ℚ) (π : ChoicePolicy Bool)
    (issued : Issued q π) (σ : ChoicePolicy Bool) :
    policyValue q σ ≤ policyValue q π := by
  obtain ⟨initial, rfl⟩ := issued
  by_cases hft : q false < q true
  · rw [output_value_true q initial hft]
    exact policy_value_le_true q σ (le_of_lt hft)
  by_cases htf : q true < q false
  · rw [output_value_false q initial htf]
    exact policy_value_le_false q σ (le_of_lt htf)
  have equal : q false = q true :=
    le_antisymm (le_of_not_gt htf) (le_of_not_gt hft)
  have houtput : formationOutput q initial = initial := by
    simp [formationOutput, hft, htf]
  rw [houtput]
  rw [policy_value_of_tie q σ equal, policy_value_of_tie q initial equal]

def completeEstimate : PStarCompleteEstimate Bool where
  representedFeasible := fun _ => True
  coversKnownRelevantConsequences := fun m =>
    (sixNineOutcomeModel.branches m).length = 1
  complete_if_feasible := by
    intro m _
    cases m <;> rfl

def initialPolicy : ChoicePolicy Bool where
  weight := fun _ => 1 / 2
  nonnegative := by intro m; norm_num
  normalized := by norm_num

theorem issued_exists (q : Bool → ℚ) :
    ∃ π : ChoicePolicy Bool, Issued q π :=
  ⟨formationOutput q initialPolicy, initialPolicy, rfl⟩

theorem formation_step_accessible_of_lower_positive
    (q : Bool → ℚ) (initial : ChoicePolicy Bool)
    (lower : q false < q true) (positive : 0 < initial.weight false) :
    sixNinePolicyAdjustability.accessible initial (formationOutput q initial) := by
  refine ⟨false, true, initial.weight false, by decide, positive, le_rfl, ?_⟩
  intro m
  simp [formationOutput, lower, transferredPolicy]

/-- One full transfer leaves no mass on the represented lower-valued means. -/
private theorem formation_output_false_zero (q : Bool → ℚ)
    (π : ChoicePolicy Bool) (h : q false < q true) :
    (formationOutput q π).weight false = 0 := by
  simp [formationOutput, h, transferredPolicy, transferWeight]

private theorem formation_output_true_zero (q : Bool → ℚ)
    (π : ChoicePolicy Bool) (h : q true < q false) :
    (formationOutput q π).weight true = 0 := by
  have hn : ¬ q false < q true := not_lt_of_ge (le_of_lt h)
  simp [formationOutput, hn, h, transferredPolicy, transferWeight]

/-- This concrete comparison-and-transfer operation is a one-step closure. -/
theorem formationOutput_idempotent (q : Bool → ℚ) (π : ChoicePolicy Bool) :
    formationOutput q (formationOutput q π) = formationOutput q π := by
  classical
  by_cases hft : q false < q true
  · have hz := formation_output_false_zero q π hft
    apply choice_policy_ext
    intro m
    cases m <;> simp [formationOutput, hft, transferredPolicy,
      transferWeight, hz]
  by_cases htf : q true < q false
  · have hz := formation_output_true_zero q π htf
    apply choice_policy_ext
    intro m
    cases m <;> simp [formationOutput, hft, htf, transferredPolicy,
      transferWeight, hz]
  simp [formationOutput, hft, htf]

/-- A step is an actual nontrivial run of the concrete formation mechanism. -/
def FormationStep (q : Bool → ℚ)
    (current revised : ChoicePolicy Bool) : Prop :=
  revised = formationOutput q current ∧ revised ≠ current

private theorem formationOutput_eq_of_false_zero (q : Bool → ℚ)
    (π : ChoicePolicy Bool) (h : q false < q true)
    (hz : π.weight false = 0) : formationOutput q π = π := by
  classical
  apply choice_policy_ext
  intro m
  cases m <;> simp [formationOutput, h, transferredPolicy, transferWeight, hz]

private theorem formationOutput_eq_of_true_zero (q : Bool → ℚ)
    (π : ChoicePolicy Bool) (h : q true < q false)
    (hz : π.weight true = 0) : formationOutput q π = π := by
  classical
  have hn : ¬ q false < q true := not_lt_of_ge (le_of_lt h)
  apply choice_policy_ext
  intro m
  cases m <;> simp [formationOutput, hn, h, transferredPolicy, transferWeight, hz]

/-- The converse of the actual step relation is well-founded: after any
nontrivial step, idempotence makes the successor a fixed point. -/
theorem formationStep_wellFounded (q : Bool → ℚ) :
    WellFounded (fun revised current => FormationStep q current revised) := by
  classical
  let rank : ChoicePolicy Bool → Nat := fun π =>
    if formationOutput q π = π then 0 else 1
  apply (InvImage.wf rank Nat.lt_wfRel.wf).mono
  intro revised current step
  have fixed : formationOutput q revised = revised := by
    rw [step.1, formationOutput_idempotent]
  have changing : formationOutput q current ≠ current := by
    intro h
    exact step.2 (by rw [step.1, h])
  change rank revised < rank current
  simp [rank, fixed, changing]

/-- Every actual nontrivial transition is controlled and strictly advances
the same abstract-q complete policy representation. -/
theorem formationStep_sound (q : Bool → ℚ)
    (current revised : ChoicePolicy Bool)
    (step : FormationStep q current revised) :
    ImprovementNecessity.AvailableStrictImprovement
      (fun _ : ChoicePolicy Bool => True)
      sixNinePolicyAdjustability.accessible
      (RepresentedPStarAdvance completeEstimate q) current revised := by
  rcases step with ⟨rfl, changed⟩
  by_cases hft : q false < q true
  · have positive : 0 < current.weight false := by
      by_contra hn
      have hz : current.weight false = 0 :=
        le_antisymm (le_of_not_gt hn) (current.nonnegative false)
      exact changed (formationOutput_eq_of_false_zero q current hft hz)
    have access := formation_step_accessible_of_lower_positive q current hft positive
    refine ⟨access, True.intro, True.intro, ?_, ?_⟩
    · intro m _
      cases m <;> rfl
    · exact transfer_to_strictly_better_increases_policy_value
        q current (formationOutput q current) false true
        (current.weight false) positive hft (by
          intro m
          simp [formationOutput, hft, transferredPolicy])
  by_cases htf : q true < q false
  · have positive : 0 < current.weight true := by
      by_contra hn
      have hz : current.weight true = 0 :=
        le_antisymm (le_of_not_gt hn) (current.nonnegative true)
      exact changed (formationOutput_eq_of_true_zero q current htf hz)
    have access : sixNinePolicyAdjustability.accessible current
        (formationOutput q current) := by
      refine ⟨true, false, current.weight true, by decide, positive, le_rfl, ?_⟩
      intro m
      simp [formationOutput, hft, htf, transferredPolicy]
    refine ⟨access, True.intro, True.intro, ?_, ?_⟩
    · intro m _
      cases m <;> rfl
    · exact transfer_to_strictly_better_increases_policy_value
        q current (formationOutput q current) true false
        (current.weight true) positive htf (by
          intro m
          simp [formationOutput, hft, htf, transferredPolicy])
  exact False.elim (changed (by simp [formationOutput, hft, htf]))

/-- If the concrete mechanism has no nontrivial step, its unchanged output
is already an instance of the independently defined `Issued` relation. -/
theorem no_formation_step_issued (q : Bool → ℚ)
    (current : ChoicePolicy Bool)
    (no_step : ¬ ∃ revised, FormationStep q current revised) :
    Issued q current := by
  have fixed : formationOutput q current = current := by
    by_contra h
    exact no_step ⟨formationOutput q current, rfl, h⟩
  exact ⟨current, fixed.symm⟩

/-- A represented, accessible strict advance cannot remain undetected by
the one-step formation mechanism: a fixed point is an issued output, and the
existing mechanism theorem excludes a higher-valued competitor. -/
theorem available_improvement_continues (q : Bool → ℚ)
    (current : ChoicePolicy Bool)
    (available : ImprovementNecessity.HasAvailableStrictImprovement
      (fun _ : ChoicePolicy Bool => True)
      sixNinePolicyAdjustability.accessible
      (RepresentedPStarAdvance completeEstimate q) current) :
    ∃ revised, FormationStep q current revised := by
  by_contra no_step
  have issued := no_formation_step_issued q current no_step
  obtain ⟨revised, _, _, _, advance⟩ := available
  exact (not_lt_of_ge (issued_value_ge q current issued revised)) advance.2

/-- The concrete mechanism supplies every field of the generic formation
interface without equating issuance with the absence of a step. -/
def concreteFormation (q : Bool → ℚ) :
    ImprovementNecessity.Formation (ChoicePolicy Bool) where
  represented := fun _ => True
  accessible := sixNinePolicyAdjustability.accessible
  advances := RepresentedPStarAdvance completeEstimate q
  issued := Issued q
  step := FormationStep q
  step_sound := formationStep_sound q
  continue_if_available := by
    intro current _ available
    exact available_improvement_continues q current available
  issue_if_stuck := by
    intro current _ no_step
    exact no_formation_step_issued q current no_step

/-- From any initial policy, this particular one-step closure reaches an
actually issued policy with no accessible represented strict advance. -/
theorem concrete_formation_reaches_issued_unimprovable
    (q : Bool → ℚ) (initial : ChoicePolicy Bool) :
    ∃ finish, Relation.ReflTransGen (FormationStep q) initial finish ∧
      Issued q finish ∧
      ¬ ImprovementNecessity.HasAvailableStrictImprovement
        (fun _ : ChoicePolicy Bool => True)
        sixNinePolicyAdjustability.accessible
        (RepresentedPStarAdvance completeEstimate q) finish := by
  exact ImprovementNecessity.wellFounded_formation_reaches_issued_unimprovable
    (concreteFormation q) (formationStep_wellFounded q) initial True.intro

/-- The same complete purpose is the target and condition of the policy-level
decision. The decision's `actual` field is the current actual state, not an
alternate factual history for each candidate policy. -/
def policyGoal : D7Action.Goal State where
  target := numericPurpose.target
  condition := numericPurpose.condition afterReflection
  necessary := numericPurpose.necessary afterReflection

def policyDecision (π : ChoicePolicy Bool) :
    D7Action.Decision (ChoicePolicy Bool) State where
  represented := fun _ => True
  predicted := fun _ => terminal
  selected := π
  selected_represented := True.intro
  actual := afterReflection

/-- Full D7 is realized only for outputs of the explicit formation procedure.
Its strict clause follows from that procedure's value theorem; the procedure
itself contains no `ArgMax`, no 6/9 constants, and no probability-one output. -/
def policyRepresentation (V : PureQEvaluator)
    (π : ChoicePolicy Bool)
    (issued : Issued (qhat V sixNineOutcomeModel) π) :
    PolicyDecisionRepresentation numericPurpose afterReflection
      (fun _ : Bool => True) sixNinePolicyAdjustability π where
  goal := policyGoal
  decision := policyDecision π
  same_target := fun _ => Iff.rfl
  selected_eq := rfl
  selected_token := ()
  token_selected := rfl
  selected_condition_faithful := Iff.rfl
  accessible_represented := by
    intro _ _
    trivial
  advances := RepresentedPStarAdvance completeEstimate
    (qhat V sixNineOutcomeModel)
  d7_strict_direction := by
    intro higher lower _ _ advance selected_lower
    have bound := issued_value_ge (qhat V sixNineOutcomeModel) π issued higher
    change π = lower at selected_lower
    rw [selected_lower] at bound
    exact (not_lt_of_ge bound) advance.2

/-- The concrete D7 ordering interprets exactly the same complete pure-Q
representation. This is model interpretation, not a theorem of bare D7. -/
def policyFidelity (V : PureQEvaluator)
    (π : ChoicePolicy Bool)
    (issued : Issued (qhat V sixNineOutcomeModel) π) :
    PolicyValueFidelity (fun _ : Bool => True) sixNinePolicyAdjustability
      (policyDominanceOfGoverns (policyRepresentation V π issued))
      (qhat V sixNineOutcomeModel) where
  completeEstimate := completeEstimate
  sameFeasibleMeans := fun _ => Iff.rfl
  represented_advances := by
    intro _ _ _ represented
    exact represented

def issued_full_d7 (V : PureQEvaluator)
    (π : ChoicePolicy Bool)
    (issued : Issued (qhat V sixNineOutcomeModel) π) :
    D7Action.PurposeDominance
      (policyRepresentation V π issued).goal
      (policyRepresentation V π issued).decision := by
  exact full_d7_of_governs (policyRepresentation V π issued)
    t19_same_purpose_governs.2.2

theorem concrete_t19_six_nine_issued_policy (V : PureQEvaluator)
    (π : ChoicePolicy Bool)
    (issued : Issued (qhat V sixNineOutcomeModel) π) :
    π.weight false = 0 ∧ π.weight true = 1 := by
  let R := policyRepresentation V π issued
  have values := six_nine_conditional_values V
  have better : qhat V sixNineOutcomeModel false <
      qhat V sixNineOutcomeModel true := by
    rw [values.1, values.2]
    norm_num
  have no_six_mass : ¬ 0 < π.weight false := by
    intro positive
    let D := (policyDominanceOfGoverns R).toCore
    let F := (policyFidelity V π issued).toCore
    have supported : Supported π (fun _ : Bool => True) := by
      intro _ _
      trivial
    have opportunity : Supported π (fun _ : Bool => True) ∧
        ∃ low high : Bool, True ∧ True ∧
          0 < π.weight low ∧
          qhat V sixNineOutcomeModel low < qhat V sixNineOutcomeModel high :=
      ⟨supported, false, true, True.intro, True.intro, positive, better⟩
    obtain ⟨revised, access, _, _, represented_advance⟩ :=
      (ImprovementNecessity.numericalRevisionToStrictAdvance
        (fun _ : Bool => True) (qhat V sixNineOutcomeModel)
        sixNinePolicyAdjustability.accessible
        (sixNineImprovingRevisionCapability V) D F).improve π opportunity
    have available : ImprovementNecessity.HasAvailableStrictImprovement
        (fun _ : ChoicePolicy Bool => True) sixNinePolicyAdjustability.accessible
        D.advances π := by
      exact ⟨revised, access, True.intro, True.intro, represented_advance⟩
    have final : D.final π := ⟨rfl, t19_same_purpose_governs.2.2⟩
    exact (ImprovementNecessity.policy_core_final_has_no_accessible_strict_advance
      sixNinePolicyAdjustability.accessible D π final) available
  have six_zero : π.weight false = 0 :=
    le_antisymm (le_of_not_gt no_six_mass) (π.nonnegative false)
  have normalized : π.weight true + π.weight false = 1 := by
    simpa using π.normalized
  exact ⟨six_zero, by linarith⟩

theorem concrete_issued_policy_exists (V : PureQEvaluator) :
    ∃ π : ChoicePolicy Bool,
      Issued (qhat V sixNineOutcomeModel) π ∧
      π.weight false = 0 ∧ π.weight true = 1 := by
  obtain ⟨π, issued⟩ := issued_exists (qhat V sixNineOutcomeModel)
  exact ⟨π, issued, (concrete_t19_six_nine_issued_policy V π issued).1,
    (concrete_t19_six_nine_issued_policy V π issued).2⟩

end ATI.Reconstruction.ConcretePStarAgent
