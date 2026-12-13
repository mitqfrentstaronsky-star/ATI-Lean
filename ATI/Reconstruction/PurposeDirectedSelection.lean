import ATI.Reconstruction.D7Action

/-! Operational D7(a) fragment: modeling and evaluation feed the action-output
procedure. Evaluation permission is distinct from mere preservation of a
necessary condition. This module predates and does not implement the revised
D7 strict target-order constraint; that is represented by `D7Action.PurposeDominance`.
Physical implementation remains an obligation.
-/
namespace ATI.Reconstruction.PurposeDirectedSelection
open D7Action

universe s a o
variable {State : Type s} {Action : Type a} {Outcome : Type o}

/-- The evaluator belongs to this purpose. The final field retains D7(a)'s
existing prerequisite rule in one direction only, not as a definition of approval. -/
structure Policy (G : Goal Outcome) where
  model : State → List Action
  predict : State → Action → Outcome
  evaluate : State → Action → Outcome → Bool
  preserves_presupposition : ∀ x action, action ∈ model x →
    evaluate x action (predict x action) = true → G.condition (predict x action)

/-- An attempted means produces action output only after modeling, prediction,
and the purpose's evaluation. No ordering among approved means is imposed. -/
def attempt [DecidableEq Action] {G : Goal Outcome} (P : Policy (State := State) (Action := Action) G)
    (x : State) (candidate : Action) : Option Action :=
  if candidate ∈ P.model x then
    if P.evaluate x candidate (P.predict x candidate) then some candidate else none
  else none

theorem output_iff_modeled_and_approved [DecidableEq Action] {G : Goal Outcome}
    (P : Policy (State := State) (Action := Action) G) (x : State) (candidate : Action) :
    attempt P x candidate = some candidate ↔
      candidate ∈ P.model x ∧ P.evaluate x candidate (P.predict x candidate) = true := by
  by_cases represented : candidate ∈ P.model x
  · cases assessment : P.evaluate x candidate (P.predict x candidate) <;>
      simp [attempt, represented, assessment]
  · simp [attempt, represented]

/-- Actual output of the modeled procedure, not a standalone selected action
which happens to obey a condition. Actual execution may still miss the target. -/
structure DecisionRun [DecidableEq Action] {G : Goal Outcome}
    (P : Policy (State := State) (Action := Action) G) (x : State) where
  candidate : Action
  actualOutcome : Outcome
  produced : attempt P x candidate = some candidate

def toDecision [DecidableEq Action] {G : Goal Outcome}
    {P : Policy (State := State) (Action := Action) G} {x : State} (run : DecisionRun P x) : Decision Action Outcome where
  represented := fun action => action ∈ P.model x
  predicted := P.predict x
  selected := run.candidate
  selected_represented := ((output_iff_modeled_and_approved P x _).mp run.produced).1
  actual := run.actualOutcome

theorem actual_output_used_purpose_evaluation [DecidableEq Action] {G : Goal Outcome}
    {P : Policy (State := State) (Action := Action) G} {x : State} (run : DecisionRun P x) :
    P.evaluate x run.candidate (P.predict x run.candidate) = true :=
  ((output_iff_modeled_and_approved P x _).mp run.produced).2

theorem operational_direction_implies_respects [DecidableEq Action] {G : Goal Outcome}
    {P : Policy (State := State) (Action := Action) G} {x : State} (run : DecisionRun P x) :
    Respects G (toDecision run) :=
  P.preserves_presupposition x run.candidate
    ((output_iff_modeled_and_approved P x _).mp run.produced).1
    (actual_output_used_purpose_evaluation run)

theorem rejected_evaluation_blocks_output [DecidableEq Action] {G : Goal Outcome}
    (P : Policy (State := State) (Action := Action) G) (x : State) (action : Action)
    (rejected : P.evaluate x action (P.predict x action) = false) :
    attempt P x action = none := by
  by_cases represented : action ∈ P.model x <;> simp [attempt, represented, rejected]

theorem destroying_means_excluded_by_operational_direction [DecidableEq Action]
    {G : Goal Outcome} {P : Policy (State := State) (Action := Action) G} {x : State}
    (run : DecisionRun P x) (action : Action) (destroys : Destroys G (toDecision run) action) :
    run.candidate ≠ action :=
  destroying_means_cannot_be_selected G (toDecision run)
    (operational_direction_implies_respects run) action destroys

namespace Boundary
def goal : Goal Bool := permissiveGoal (fun result => result = true)

/-- A purpose evaluator can reject a means even when the necessary condition
holds. The condition alone does not determine its judgment. -/
def policy : Policy (State := Unit) (Action := Bool) goal where
  model := fun _ => [false, true]
  predict := fun _ action => action
  evaluate := fun _ _ predicted => predicted
  preserves_presupposition := fun _ _ _ _ => True.intro

def unrelatedDecision : Decision Bool Bool where
  represented := fun _ => True
  predicted := id
  selected := false
  selected_represented := True.intro
  actual := false

theorem mere_respect_does_not_supply_operational_output :
    Respects goal unrelatedDecision ∧ attempt policy () false = none := by
  exact ⟨True.intro, rejected_evaluation_blocks_output policy () false rfl⟩

def acceptedRun : DecisionRun policy () where
  candidate := true
  actualOutcome := true
  produced := by decide

end Boundary
end ATI.Reconstruction.PurposeDirectedSelection
