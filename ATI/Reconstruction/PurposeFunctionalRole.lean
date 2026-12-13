import ATI.Reconstruction.PurposeStructure

namespace ATI.Reconstruction.PurposeFunctionalRole
open PurposeStructure

/-- The prerequisite-preservation fragment of L-DEFR data flow: constructed
representations, decoded outcomes, and an operational selector constrained by
the target's necessary condition.
This is a functional interface, not a physical coupling-graph realization or
the revised D7 strict target-order constraint. The selector is not yet computed
from the purpose's evaluation. Consequently this interface does not exclude
accidental compliance by an unrelated selector. -/
structure Realization {State Token Outcome : Type} {M : Model State Token Outcome}
    (P : Purpose M) where
  construct : State → List Token
  represented_exactly : ∀ x token, M.present x token ↔ token ∈ construct x
  decode : State → Token → Outcome
  predicts_from_model : ∀ x token, M.present x token → M.predicts x token = decode x token
  select : State → Token
  selection_formed : ∀ x, M.selected x (select x)
  active : State → Prop
  action_direction : ∀ x, active x → Governs P x

theorem selected_is_constructed {State Token Outcome : Type} {M : Model State Token Outcome}
    (P : Purpose M) (R : Realization P) (x : State) : R.select x ∈ R.construct x :=
  (R.represented_exactly x _).mp (M.selected_present x _ (R.selection_formed x))

theorem three_components_linked {State Token Outcome : Type} {M : Model State Token Outcome}
    (P : Purpose M) (R : Realization P) (x : State) (active : R.active x) :
    R.select x ∈ R.construct x ∧ P.condition x (R.decode x (R.select x)) := by
  refine ⟨selected_is_constructed P R x, ?_⟩
  have h := selected_preserves_condition P x (R.action_direction x active)
    (R.select x) (R.selection_formed x)
  rw [R.predicts_from_model x _ (M.selected_present x _ (R.selection_formed x))] at h
  exact h

end ATI.Reconstruction.PurposeFunctionalRole
