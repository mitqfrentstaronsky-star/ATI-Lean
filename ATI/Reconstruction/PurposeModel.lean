import ATI.Reconstruction.PurposeT19
import ATI.Reconstruction.StandingModel

/-! Shared witness with the existing standing/lifecycle model. This validates
that the new interfaces retain a real selected token and the previously derived
norm together. It is not the unresolved 6/9 decision or full physical L-DEFR.
-/
namespace ATI.Reconstruction.PurposeModel
open PurposeStructure

def model : Model Nat Unit Nat where
  present := fun x _ => x = 0
  predicts := fun _ _ => 2
  selected := fun x _ => x = 0
  selected_present := fun _ _ h => h

def rootPurpose : Purpose model where
  target := StandingModel.goalContent
  condition := fun _ result => StandingModel.goalContent result
  necessary := fun _ _ h => h
  directs := fun x token => StandingModel.goalContent (model.predicts x token)
  evaluation := fun _ _ _ => Iff.rfl

def meaning : PurposeT19.RootMeaning StandingModel.context model where
  data := fun root => {
    condition := fun _ result => StandingModel.goalContent result
    necessary := by
      intro x outcome h
      exact h
    directs := fun x token => StandingModel.goalContent (model.predicts x token)
    evaluation := by
      intro x token _
      exact Iff.rfl
  }
  faithful_governs := by
    intro root x _ token _
    exact (StandingModel.goal_content 2).mpr (by decide)

def positive : ∀ event,
    FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame StandingModel.context) event →
      Models.natCarrier.lt Models.natCarrier.zero (1 : Nat) := fun _ _ => by change 0 < 1; decide

def numericPurpose : Purpose model :=
  PurposeT19.numericPurpose StandingModel.context model meaning Models.natCarrier
    (fun _ => 1) StandingModel.events positive

theorem root_governs : Governs rootPurpose 0 := by
  intro token _
  exact (StandingModel.goal_content 2).mpr (by decide)

theorem numeric_governs : Governs numericPurpose 0 := by
  apply (PurposeT19.numeric_preserves_governance StandingModel.context model meaning
    Models.natCarrier (fun _ => 1) StandingModel.events positive 0).mpr
  intro _
  exact root_governs

theorem numeric_is_derived :
    T19.Derives StandingModel.agent (HistoricalClosure.achievementSpan StandingModel.context)
      id StandingModel.horizon numericPurpose.target :=
  PurposeT19.numeric_target_derived StandingModel.context model meaning Models.natCarrier
    (fun _ => 1) StandingModel.events positive 0 StandingModel.roots
    (by intro h; cases h) StandingModel.roots_complete

theorem selected_token_has_direction :
    model.selected 0 () ∧ numericPurpose.directs 0 () :=
  ⟨rfl, numeric_governs () rfl⟩

/-- Same target norm, same system witness, and a nonvacuous actual decision. -/
theorem joint_interface_witness :
    Nonempty (StandingNorms.System StandingModel.agent id StandingModel.horizon StandingModel.Event Unit) ∧
    StandingModel.norms.binding 0 numericPurpose.target ∧
    model.selected 0 () ∧ Governs numericPurpose 0 :=
  ⟨StandingModel.unified_system_is_nonempty, numeric_is_derived, rfl, numeric_governs⟩

end ATI.Reconstruction.PurposeModel
