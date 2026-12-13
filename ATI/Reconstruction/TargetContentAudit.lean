import ATI.Reconstruction.StandingModel
import ATI.Reconstruction.ProspectiveChoice

/-! Goal-content audit requested by the author: no O5, argmax, preference rule,
or inference from ought to actual achievement is added here. A goal is tested
by its achievement condition. These are limitations of the current encoding,
not countermodels to an unformalized, fully action-directing P*.
-/
namespace ATI.Reconstruction.TargetContentAudit

/-- Interpret the existing closure predicate on the one-event completed
history with the stated total. This is NOT a proposed definition of full P*. -/
def encodedCompletion (amount : Nat) : Prop :=
  FiniteClosureContent.FullAmountReached ProspectiveChoice.completedFrame
    Models.natCarrier (fun _ => amount) ProspectiveChoice.completedEvents ()

theorem completion_accepts_six : encodedCompletion 6 :=
  ProspectiveChoice.both_branches_complete_their_own_actual_window .six

theorem completion_accepts_nine : encodedCompletion 9 :=
  ProspectiveChoice.both_branches_complete_their_own_actual_window .nine

/-- If the intended goal rejects outcome 6, it cannot be an equivalent
substitution of the existing completion predicate on both outcomes. -/
theorem no_equivalence_to_six_rejecting_goal (target : Nat → Prop)
    (rejectsSix : ¬ target 6) :
    ¬ (∀ outcome, encodedCompletion outcome ↔ target outcome) := by
  intro same
  exact rejectsSix ((same 6).mp completion_accepts_six)

/-- Stronger check inside the existing nonempty standing system: all positive
weights encode the SAME achievement condition, although total M can differ.
This tests sensitivity of the goal predicate, not physical interchangeability
of measures and not two coexisting actual histories. -/
theorem positive_weight_content_is_unchanged (weight : StandingModel.Event → Nat)
    (positive : ∀ e, 0 < weight e) :
    Normative.Equivalent StandingModel.goalContent
      (FiniteClosureContent.FullAmountReached
        (HistoricalClosure.closureFrame StandingModel.context)
        Models.natCarrier weight StandingModel.events) := by
  intro x
  exact (StandingModel.goal_is_self_closure x).trans
    (DirectGeneration.joint_iff_amount StandingModel.agent id StandingModel.horizon
      StandingModel.context Models.natCarrier weight StandingModel.events
      (fun e _ => positive e) x)

def amountGoal (unitWeight : Nat) : Normative.Claim Nat :=
  FiniteClosureContent.FullAmountReached
    (HistoricalClosure.closureFrame StandingModel.context)
    Models.natCarrier (fun _ => unitWeight) StandingModel.events

theorem six_and_nine_totals_have_same_encoded_target :
    PaperI.FiniteMeasure.amount Models.natCarrier
      (fun _ : StandingModel.Event => 2) StandingModel.events = 6 ∧
    PaperI.FiniteMeasure.amount Models.natCarrier
      (fun _ : StandingModel.Event => 3) StandingModel.events = 9 ∧
    Normative.Equivalent (amountGoal 2) (amountGoal 3) := by
  refine ⟨rfl, rfl, ?_⟩
  intro x
  exact (positive_weight_content_is_unchanged (fun _ => 2) (fun _ => by change 0 < 2; decide) x).symm.trans
    (positive_weight_content_is_unchanged (fun _ => 3) (fun _ => by change 0 < 3; decide) x)

/-- Even adding all conclusions of the current T19 calculus cannot exclude
this model's terminal state: every derived goal holds there. -/
theorem every_current_t19_conclusion_holds_at_completion (claim : Normative.Claim Nat)
    (derived : T19.Derives StandingModel.agent
      (HistoricalClosure.achievementSpan StandingModel.context)
      id StandingModel.horizon claim) : claim 2 := by
  rcases StandingModel.derived_content_classification claim derived with trivial | goal
  · exact (trivial 2).mpr True.intro
  · exact (goal 2).mpr ((StandingModel.goal_content 2).mpr (by decide))

theorem no_current_derivation_of_goal_rejecting_completion (claim : Normative.Claim Nat)
    (rejects : ¬ claim 2) :
    ¬ T19.Derives StandingModel.agent
      (HistoricalClosure.achievementSpan StandingModel.context)
      id StandingModel.horizon claim := by
  intro derived
  exact rejects (every_current_t19_conclusion_holds_at_completion claim derived)

end ATI.Reconstruction.TargetContentAudit
