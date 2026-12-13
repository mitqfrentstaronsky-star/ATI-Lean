import ATI.Reconstruction.GoalProgress
import ATI.Reconstruction.Models

/-! Countermodel to a proposed bridge, NOT to full ATI or T19.
One fixed goal, exact conditional prediction, one actual execution, and
terminal goal compliance do not imply maximization of total interaction.
Unselected outcome descriptions are not asserted to occur.
-/
namespace ATI.Reconstruction.SimulationSufficiencyAudit
open PurposeStructure

inductive Action where | six | nine deriving DecidableEq

structure Outcome where
  delivered : Bool
  amount : Nat

def execute : Action → Outcome
  | .six => ⟨true, 6⟩
  | .nine => ⟨true, 9⟩

def model : Model Unit Action Outcome where
  present := fun _ _ => True
  predicts := fun _ action => execute action
  selected := fun _ action => action = .six
  selected_present := fun _ _ _ => True.intro

def goal : Purpose model where
  target := fun outcome => outcome.delivered = true
  condition := fun _ outcome => outcome.delivered = true
  necessary := fun _ _ h => h
  directs := fun _ action => (execute action).delivered = true
  evaluation := fun _ _ _ => Iff.rfl

def actual : Outcome := execute .six
def occurs (action : Action) : Prop := action = .six

theorem predictions_exact (action : Action) :
    model.predicts () action = execute action := rfl

theorem only_six_occurs : occurs .six ∧ ¬ occurs .nine := by
  constructor
  · rfl
  · intro h; cases h

theorem both_descriptions_satisfy_same_goal (action : Action) :
    goal.target (execute action) := by cases action <;> rfl

theorem actual_choice_governed : Governs goal () := by
  intro action _
  exact both_descriptions_satisfy_same_goal action

theorem terminal_rule_holds : TerminalDecision.Rule goal () := by
  intro _ _ action _
  exact both_descriptions_satisfy_same_goal action

def Maximal (action : Action) : Prop :=
  ∀ other, (execute other).amount ≤ (execute action).amount

theorem actual_success_without_argmax :
    goal.target actual ∧ model.selected () .six ∧ ¬ Maximal .six := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have bad := h .nine
  change 9 ≤ 6 at bad
  omega

/-- No choice of positive finite required-event representation can both
preserve this goal and count these unadjusted totals. -/
theorem no_exact_total_progress_representation {Event : Type}
    (R : GoalProgress.Representation (Event := Event) goal.target Models.natCarrier)
    (calibration : ∀ action, R.magnitude (execute action) = (execute action).amount) :
    False := by
  have equal := GoalProgress.completed_results_have_same_magnitude R
    (execute .six) (execute .nine)
    (both_descriptions_satisfy_same_goal .six)
    (both_descriptions_satisfy_same_goal .nine)
  rw [calibration .six, calibration .nine] at equal
  change (6 : Nat) = 9 at equal
  omega

end ATI.Reconstruction.SimulationSufficiencyAudit
