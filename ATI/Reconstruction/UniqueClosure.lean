import ATI.Reconstruction.GoalProgress

/-! Uniqueness of a fixed closure description.

Once the required event domain and the outcome-to-event completion map are
fixed, a second closure cannot be generated after choosing a branch. -/
namespace ATI.Reconstruction.UniqueClosure
open GoalProgress

universe o e v
variable {Outcome : Type o} {Event : Type e} {Value : Type v}

structure ClosureIdentity (target : Outcome → Prop) (C : Magnitude.Carrier Value) where
  representation : Representation (Event := Event) target C

def SameClosure
    {target₁ target₂ : Outcome → Prop} {C : Magnitude.Carrier Value}
    (left : ClosureIdentity (Event := Event) target₁ C)
    (right : ClosureIdentity (Event := Event) target₂ C) : Prop :=
  left.representation.required = right.representation.required ∧
  (∀ outcome event,
    left.representation.done outcome event = right.representation.done outcome event)

theorem same_closure_has_same_target
    {target₁ target₂ : Outcome → Prop} {C : Magnitude.Carrier Value}
    (left : ClosureIdentity (Event := Event) target₁ C)
    (right : ClosureIdentity (Event := Event) target₂ C)
    (same : SameClosure left right) (outcome : Outcome) :
    target₁ outcome ↔ target₂ outcome := by
  rw [left.representation.target_complete outcome,
    right.representation.target_complete outcome]
  constructor
  · intro h event required
    have req : left.representation.required event := by
      simpa [same.1] using required
    have done := h event req
    simpa [same.2 outcome event] using done
  · intro h event required
    have req : right.representation.required event := by
      simpa [same.1] using required
    have done := h event req
    simpa [same.2 outcome event] using done

end ATI.Reconstruction.UniqueClosure
