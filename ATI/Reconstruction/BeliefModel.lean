import ATI.Reconstruction.ObjectiveAlignment

/-! Finite subjective belief state. Belief revision changes scenario weights by
Bayesian likelihood multiplication while leaving the fixed purpose untouched.
Alignment at a later information state transfers subjective source-rule
optimality to the objective M optimum. Convergence is represented as an explicit evidence
property; it is not automatic from one update. -/
namespace ATI.Reconstruction.BeliefModel

structure State (Scenario : Type) where
  cases : List Scenario
  weight : Scenario → Nat
  positive_mass : 0 < (cases.map weight).sum

def posterior (B : State Scenario) (likelihood : Scenario → Nat)
    (positive : 0 < (B.cases.map (fun s => B.weight s * likelihood s)).sum) :
    State Scenario where
  cases := B.cases
  weight := fun s => B.weight s * likelihood s
  positive_mass := positive

def update (B : State Scenario) (likelihood : Scenario → Nat)
    (positive : 0 < (B.cases.map (fun s => B.weight s * likelihood s)).sum) :
    State Scenario := posterior B likelihood positive

theorem update_preserves_cases (B : State Scenario) (likelihood : Scenario → Nat)
    (positive : 0 < (B.cases.map (fun s => B.weight s * likelihood s)).sum) :
    (update B likelihood positive).cases = B.cases := rfl

def AlignedAt {Action Scenario : Type}
    (M : ObjectiveAlignment.Model Action Scenario) (B : State Scenario) : Prop :=
  ∀ action scenario,
    B.weight scenario * M.subjectiveEffect action scenario =
      M.objectiveWeight action scenario * M.objectiveM action scenario

theorem aligned_update_yields_objective_argmax
    {Action Scenario : Type}
    (M : ObjectiveAlignment.Model Action Scenario)
    (B : State Scenario) (aligned : AlignedAt M B) (chosen : Action)
    (subjective : ObjectiveAlignment.SubjectiveOptimal
      { M with subjectiveWeight := fun _ s => B.weight s } chosen) :
    ObjectiveAlignment.ObjectiveOptimal M chosen := by
  apply ObjectiveAlignment.aligned_subjective_o5_is_objective
    { M with subjectiveWeight := fun _ s => B.weight s }
    (fun action scenario => aligned action scenario) chosen
  exact subjective

end ATI.Reconstruction.BeliefModel
