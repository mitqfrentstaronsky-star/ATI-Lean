import ATI.Reconstruction.PurposeModel
import ATI.Reconstruction.BeliefReasoning
import ATI.Reconstruction.D7Action

namespace ATI.Reconstruction.PurposeMeaningAudit
open PurposeStructure

/-- Existing concrete agreement proof, not agreement of arbitrary meanings. -/
theorem concrete_root_target_agrees
    (root : HistoricalClosure.Selected StandingModel.agent id StandingModel.horizon) (x : Nat) :
    (PurposeT19.RootMeaning.purpose StandingModel.context PurposeModel.model
      PurposeModel.meaning root).target x ↔
      Achievement.Realized StandingModel.agent.history
        (HistoricalClosure.achievementSpan StandingModel.context) root.val x :=
  Iff.rfl

/-- All old Purpose fields can hold without referring to the historical root. -/
def unrelatedPurpose : Purpose PurposeModel.model where
  target := fun _ => True
  condition := fun _ _ => True
  necessary := fun _ _ _ => True.intro
  directs := fun _ _ => True
  evaluation := fun _ _ _ => Iff.rfl

theorem purpose_fields_do_not_ensure_root_agreement :
    ¬ (∀ x, unrelatedPurpose.target x ↔ StandingModel.goalContent x) := by
  intro same
  have impossible := (StandingModel.goal_content 0).mp ((same 0).mp True.intro)
  omega

theorem target_failure_does_not_prove_destruction :
    ¬ D7Action.unfinishedGoal.target 1 ∧ D7Action.unfinishedGoal.condition 1 := by
  exact ⟨by change ¬ (1 = 2); decide, by change 0 < 1; decide⟩

/-- In the existing witness every represented prediction satisfies the root
condition, so there is no destroyer to exclude. -/
theorem existing_witness_has_no_predicted_root_destroyer
    (root : HistoricalClosure.Selected StandingModel.agent id StandingModel.horizon)
    (x : Nat) (token : Unit) :
    (PurposeT19.RootMeaning.purpose StandingModel.context PurposeModel.model
      PurposeModel.meaning root).condition x (PurposeModel.model.predicts x token) :=
  (StandingModel.goal_content 2).mpr (by decide)

end ATI.Reconstruction.PurposeMeaningAudit
