import ATI.Reconstruction.DecisionTimePossibility
import ATI.Reconstruction.ReachabilityTruth
import ATI.Reconstruction.GoalProgress
import ATI.Reconstruction.Models
import ATI.Reconstruction.NoExtraOutcomeOntology
import ATI.Reconstruction.NumericClosure

/-! Minimal 9/6 decision-time test.

This is deliberately a fixed-P* diagnostic: it tests the time-index and
selection semantics without pretending that the concrete P* has already been
constructed from a full physical T19 scene.
-/
namespace ATI.Reconstruction.NineSixDecisionTest

inductive Action where
  | nine
  | six
  deriving DecidableEq

def amount : Action → Nat
  | .nine => 9
  | .six => 6

/-! Diagnostic countermodel for evaluating each conditional history by its
own completed window. This does not define the fixed P* of T19. -/
structure ConditionalWindow where
  required : Nat
  realized : Nat

def branchWindow : Action → ConditionalWindow
  | .nine => ⟨9, 9⟩
  | .six => ⟨6, 6⟩

def locallyComplete (action : Action) : Prop :=
  (branchWindow action).realized = (branchWindow action).required

theorem both_separate_windows_are_complete :
    locallyComplete .nine ∧ locallyComplete .six := by
  constructor <;> rfl

theorem local_completion_does_not_exclude_six :
    ¬ (∀ action, locallyComplete action → action ≠ .six) := by
  intro proposed
  exact proposed .six both_separate_windows_are_complete.2 rfl

theorem local_completion_does_not_compare_amounts :
    locallyComplete .six ∧ amount .six < amount .nine := by
  exact ⟨both_separate_windows_are_complete.2, by decide⟩

def legal : Action → Prop := fun _ => True

def fixedTarget (a : Action) : Prop := amount a = 9

def decisionRoots : Action → Prop := fun _ => True

def actualOutcome (chosen : Action) (candidate : Action) : Prop :=
  chosen = candidate

def actualAchieved (chosen candidate : Action) : Prop :=
  actualOutcome chosen candidate ∧ fixedTarget candidate

theorem nine_objectively_reachable : legal .nine := by
  trivial

theorem six_objectively_reachable : legal .six := by
  trivial

theorem both_roots_are_fixed_at_decision :
    decisionRoots .nine ∧ decisionRoots .six := by
  exact ⟨trivial, trivial⟩

theorem fixed_target_accepts_nine : fixedTarget .nine := by
  rfl

theorem fixed_target_rejects_six : ¬ fixedTarget .six := by
  simp [fixedTarget, amount]

theorem six_is_normatively_incompatible :
    ATI.Reconstruction.DecisionTimePossibility.NormativelyIncompatible fixedTarget .six :=
  fixed_target_rejects_six

theorem choosing_six_does_not_rewrite_decision_roots :
    decisionRoots .nine ∧ decisionRoots .six :=
  both_roots_are_fixed_at_decision

theorem after_choosing_six_nine_is_not_actual :
    ¬ actualOutcome .six .nine := by
  simp [actualOutcome]

theorem after_choosing_six_nine_is_not_achieved :
    ¬ actualAchieved .six .nine := by
  intro h
  exact after_choosing_six_nine_is_not_actual h.1

/- D7-style terminal condition: the selected result must satisfy the fixed P*. -/
def terminallyCompliant (chosen : Action) : Prop := fixedTarget chosen

theorem terminal_compliance_excludes_six
    (chosen : Action) (compliant : terminallyCompliant chosen) :
    chosen = .nine := by
  cases chosen with
  | nine => rfl
  | six => exact False.elim (fixed_target_rejects_six compliant)

theorem six_cannot_be_selected_under_fixed_target
    (selected : Action) (compliant : terminallyCompliant selected) :
    selected ≠ .six := by
  intro h
  subst h
  exact fixed_target_rejects_six compliant

/-! The same result-to-closure bridge expressed through GoalProgress. -/
def requiredEvent : Unit → Prop := fun _ => True

def closureEvents : PaperI.FiniteMeasure.Enumeration requiredEvent where
  events := [()]
  nodup := by decide
  represents := by
    intro e
    cases e
    simp [requiredEvent]

def closureDone : Action → Unit → Bool :=
  fun action _ => match action with
  | .nine => true
  | .six => false

def closureRepresentation : GoalProgress.Representation (Event := Unit) fixedTarget Models.natCarrier where
  required := requiredEvent
  events := closureEvents
  done := closureDone
  weight := fun _ => 1
  positive := by
    intro event _
    change 0 < 1
    decide
  target_complete := by
    intro action
    cases action <;> simp [fixedTarget, amount, closureDone, requiredEvent]
  magnitude := fun action => match action with | .nine => 1 | .six => 0
  counts_progress := by
    classical
    intro action
    cases action <;> rfl

theorem closure_representation_accepts_nine :
    fixedTarget .nine ↔
      closureRepresentation.magnitude .nine = GoalProgress.full closureRepresentation :=
  GoalProgress.target_iff_full closureRepresentation .nine

theorem closure_representation_rejects_six :
    ¬ fixedTarget .six := by
  classical
  intro h
  have full : closureRepresentation.magnitude .six = GoalProgress.full closureRepresentation :=
    (GoalProgress.target_iff_full closureRepresentation .six).mp h
  have impossible : (0 : Nat) = 1 := by
    simpa [closureRepresentation, fixedTarget, amount, closureDone,
      requiredEvent, GoalProgress.full, PaperI.FiniteMeasure.amount,
      closureEvents, Models.natCarrier, Magnitude.total] using full
  omega

theorem closure_bridge_proves_nine_and_six :
    fixedTarget .nine ∧ ¬ fixedTarget .six :=
  ⟨fixed_target_accepts_nine, closure_representation_rejects_six⟩

def choiceModel : PurposeStructure.Model Unit Action Action where
  present := fun _ _ => True
  predicts := fun _ action => action
  selected := fun _ action => action = .nine
  selected_present := by
    intro _ _ _
    trivial

theorem choice_model_has_unique_actual_selection :
    choiceModel.selected () .nine ∧ ¬ choiceModel.selected () .six := by
  simp [choiceModel]

theorem target_iff_argmax_for_nine_six (chosen : Action) :
    fixedTarget chosen ↔
      GoalProgress.MaximalRepresented closureRepresentation choiceModel () chosen := by
  apply GoalProgress.target_iff_maximal_represented closureRepresentation choiceModel ()
  · exact ⟨.nine, True.intro, fixed_target_accepts_nine⟩

theorem argmax_selects_nine :
    GoalProgress.MaximalRepresented closureRepresentation choiceModel () .nine := by
  rw [← (target_iff_argmax_for_nine_six .nine)]
  exact fixed_target_accepts_nine

theorem argmax_rejects_six :
    ¬ GoalProgress.MaximalRepresented closureRepresentation choiceModel () .six := by
  intro h
  have target : fixedTarget .six := (target_iff_argmax_for_nine_six .six).mpr h
  exact closure_representation_rejects_six target

def closedOutcomeDomain :
    NoExtraOutcomeOntology.ClosedOutcomeDomain (M := choiceModel) where
  domain := fun _ => True
  actual := fun _ => .nine
  actual_in_domain := by intro; trivial
  predicted_in_domain := by intro _ _; trivial
  exhaustive := by
    intro outcome _
    cases outcome with
    | nine => exact Or.inl ⟨(), rfl⟩
    | six => exact Or.inr ⟨(), .six, rfl⟩

theorem nine_six_have_no_extra_outcome_ontology :
    ∀ action, closedOutcomeDomain.domain (choiceModel.predicts () action) := by
  intro action
  exact NoExtraOutcomeOntology.predicted_results_have_no_extra_world
    closedOutcomeDomain () action

def numericClosure : NumericClosure.Closure (Outcome := Action) where
  valid := fun _ => True
  amount := amount
  maximum := 9
  maximum_valid := ⟨.nine, True.intro, rfl⟩
  bounded := by
    intro action _
    cases action <;> decide

theorem six_is_incomplete_under_numeric_closure :
    ¬ NumericClosure.Target (Outcome := Action) numericClosure .six := by
  apply NumericClosure.lower_valid_realization_is_incomplete numericClosure .six
  decide

theorem numeric_closure_target_is_argmax :
    NumericClosure.Target (Outcome := Action) numericClosure .nine ↔
      NumericClosure.Argmax (Outcome := Action) numericClosure .nine :=
  NumericClosure.target_iff_argmax numericClosure .nine

/-! A fixed nine-event realization of the same 9/6 diagnostic.

The event support is fixed before a choice is made.  The `six` action marks
the first six events complete; it does not replace the required event set.
Every event has unit weight, so the filtered total is exactly the number of
completed events.
-/

def nineEventRequired : Fin 9 → Prop := fun _ => True

def nineEventEnumeration : PaperI.FiniteMeasure.Enumeration nineEventRequired where
  events := List.finRange 9
  nodup := by decide
  represents := by
    intro event
    simp [nineEventRequired, List.finRange]
    omega

def nineEventDone : Action → Fin 9 → Bool
  | .nine, _ => true
  | .six, event => decide (event.val < 6)

def nineEventCandidateAmount (action : Action) : Nat :=
  Magnitude.total Models.natCarrier (fun _ : Fin 9 => 1)
    (nineEventEnumeration.events.filter (nineEventDone action))

def nineEventRepresentation :
    GoalProgress.Representation (Event := Fin 9) fixedTarget Models.natCarrier where
  required := nineEventRequired
  events := nineEventEnumeration
  done := nineEventDone
  weight := fun _ => 1
  positive := by
    intro event _
    change 0 < 1
    decide
  target_complete := by
    intro action
    cases action with
    | nine =>
        simp [fixedTarget, amount, nineEventDone, nineEventRequired,
          nineEventEnumeration]
    | six =>
        constructor
        · intro h
          exfalso
          exact (by simpa [fixedTarget, amount] using h)
        · intro h
          exfalso
          have eventSix := h (⟨6, by decide⟩) trivial
          simpa [nineEventDone] using eventSix
  magnitude := nineEventCandidateAmount
  counts_progress := by
    intro action
    rfl

theorem candidate_amount_eq_t19_event_progress (action : Action) :
    nineEventCandidateAmount action =
      nineEventRepresentation.magnitude action := by
  rfl

theorem nine_event_candidate_amount_nine :
    nineEventCandidateAmount .nine = 9 := by
  rfl

theorem nine_event_candidate_amount_six :
    nineEventCandidateAmount .six = 6 := by
  decide

theorem nine_event_representation_accepts_nine_and_rejects_six :
    fixedTarget .nine ∧ ¬ fixedTarget .six := by
  constructor
  · exact (GoalProgress.target_iff_full nineEventRepresentation .nine).mp
      (by rfl)
  · exact fixed_target_rejects_six

end ATI.Reconstruction.NineSixDecisionTest
