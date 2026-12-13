import ATI.Reconstruction.PurposeStructure
import ATI.Reconstruction.ContentReflection

/-! Normative purposes are purposes with an additional normative status.
Forgetting that status preserves all D7 content. An arbitrary ought proposition
alone cannot manufacture an action-directing implementation. Actual adoption
uses the existing completed-reflection rule. -/
namespace ATI.Reconstruction.NormativePurpose
open PurposeStructure

variable {State Token Index Point : Type}
variable (M : Model State Token State) (N : Normative.Layer State)

structure NormPurpose (atState : State) extends Purpose M where
  required : N.ought atState target

def ofRequired (x : State) (P : Purpose M) (required : N.ought x P.target) :
    NormPurpose M N x :=
  { toPurpose := P, required := required }

theorem conversion_preserves_target (x : State) (P : Purpose M)
    (required : N.ought x P.target) :
    (ofRequired M N x P required).toPurpose.target = P.target := rfl

theorem conversion_preserves_direction (x : State) (P : Purpose M)
    (required : N.ought x P.target) :
    (ofRequired M N x P required).toPurpose.directs = P.directs := rfl

theorem conversion_preserves_governance (x y : State) (P : Purpose M)
    (required : N.ought x P.target) :
    Governs (ofRequired M N x P required).toPurpose y ↔ Governs P y := Iff.rfl

/-- The content accessor is the purpose's own target, not a duplicate. -/
def reflection (recognizes : State → Purpose M → Prop) (step : State → State → Prop) :
    ContentReflection.Reflection State (Purpose M) where
  targetContent := fun p => p.target
  recognizes := recognizes
  step := step

theorem recognized_norm_becomes_operative_purpose
    (A : Facts.Frame State (Purpose M) Index Point)
    (recognizes : State → Purpose M → Prop) (step : State → State → Prop)
    (before after : State) (P : NormPurpose M N before)
    (recognized : recognizes before P.toPurpose)
    (completed : ContentReflection.Completed A N (reflection M recognizes step) before after) :
    A.operative after P.toPurpose :=
  ContentReflection.completed_adoption_activates_target_purpose A N
    (reflection M recognizes step) before after P.toPurpose completed
    ⟨P.required, recognized⟩

end ATI.Reconstruction.NormativePurpose
