import ATI.Reconstruction.PreChoiceMechanism

/-! Regression boundaries: ties, incomparability and one available means remain
admissible. Prediction compliance does not establish factual achievement. -/
namespace ATI.Reconstruction.WeakDominanceRegression
open WeakDominanceFoundation

inductive Route where | short | long | missed deriving DecidableEq
structure Arrival where
  atStation : Bool
  distance : Nat

def station : D7Action.Goal Arrival where
  target := fun a => a.atStation = true
  condition := fun a => a.atStation = true
  necessary := fun _ h => h

def routes : PreChoice Route Arrival where
  represented := fun _ => True
  predicted := fun r => match r with
    | .short => ⟨true, 2⟩
    | .long => ⟨true, 5⟩
    | .missed => ⟨false, 0⟩

def arrivalAdvance (hi lo : Route) : Prop :=
  station.target (routes.predicted hi) ∧ ¬ station.target (routes.predicted lo)

/-- With an advance relation that records only arrival (no M / F), both
arriving routes are admitted. This models an evaluation without M / F; with
M / F the routes are ranked at the root by the joint total of M (on the way
and afterwards), not by arrival alone. -/
theorem station_does_not_force_detour :
    Admits station routes arrivalAdvance .short ∧
    Admits station routes arrivalAdvance .long := by
  constructor
  · exact ⟨True.intro, rfl, fun _ _ h => h.2 rfl⟩
  · exact ⟨True.intro, rfl, fun _ _ h => h.2 rfl⟩

theorem station_rejects_missed : ¬ Admits station routes arrivalAdvance .missed := by
  intro h
  exact Bool.noConfusion h.2.1

/-- No strict comparison is inferred for incomparable representations. -/
theorem incomparable_candidates_remain_admitted :
    Admits station routes noAdvance .short ∧ Admits station routes noAdvance .long := by
  constructor <;> exact ⟨True.intro, rfl, fun _ _ h => h⟩

def singleRoute : PreChoice Route Arrival where
  represented := fun r => r = .short
  predicted := routes.predicted

theorem single_available_means_remains_admitted :
    Admits station singleRoute noAdvance .short :=
  ⟨rfl, rfl, fun _ _ h => h⟩

def mistakenDecision : D7Action.Decision Route Arrival :=
  decisionFor routes .short True.intro ⟨false, 2⟩

def mistakenDominance : D7Action.PurposeDominance station mistakenDecision where
  respects_condition := rfl
  advances := arrivalAdvance
  strict_direction := by
    intro hi lo hhi hlo better same
    subst lo
    exact better.2 rfl

theorem compliant_prediction_can_fail_in_fact :
    D7Action.Respects station mistakenDecision ∧
    ¬ station.target mistakenDecision.actual :=
  ⟨mistakenDominance.respects_condition, fun h => Bool.noConfusion h⟩

/-- Excluding something is weaker than selecting a numerical maximum. -/
theorem nonempty_constraint_does_not_force_maximum :
    PreChoiceMechanism.ExcludesSome thresholdGoal thresholdContext thresholdAdvances ∧
    Admits thresholdGoal thresholdContext thresholdAdvances 6 ∧
    Admits thresholdGoal thresholdContext thresholdAdvances 9 ∧ 6 < (9 : Nat) :=
  ⟨⟨0, True.intro, threshold_rejects_zero⟩,
    threshold_accepts_six, threshold_accepts_nine, by decide⟩

end ATI.Reconstruction.WeakDominanceRegression
