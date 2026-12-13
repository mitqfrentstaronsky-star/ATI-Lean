import ATI.Reconstruction.PurposeSelfReference
import ATI.Reconstruction.PurposeModel

/-! Reference to an actually derived, adopted and governing numeric purpose
in the existing shared model. This closes the generic reference interface's
provenance obligation for that model, not for the unfinished 9/6 scene.
-/
namespace ATI.Reconstruction.PurposeSelfReferenceModel
open PurposeStructure PurposeSelfReference

def registry : Registry PurposeModel.model Unit Unit where
  purpose := fun _ => PurposeModel.numericPurpose
  held := fun x _ => StandingModel.agent.root x () ∧
    StandingModel.norms.binding x PurposeModel.numericPurpose.target
  referencePresent := fun x _ => x = 0
  denotes := fun _ => ()

theorem own_derived_purpose : OwnPurpose registry 0 () () :=
  ⟨rfl, rfl, rfl, PurposeModel.numeric_is_derived⟩

theorem referenced_norm_has_actual_direction :
    readPurpose registry () = PurposeModel.numericPurpose ∧
    StandingModel.norms.binding 0 (readPurpose registry ()).target ∧
    PurposeModel.model.selected 0 () ∧ Governs (readPurpose registry ()) 0 :=
  ⟨reference_reads_same_full_purpose registry 0 () () own_derived_purpose,
    PurposeModel.numeric_is_derived, rfl,
    reference_preserves_actual_governance registry 0 () () own_derived_purpose PurposeModel.numeric_governs⟩

end ATI.Reconstruction.PurposeSelfReferenceModel
