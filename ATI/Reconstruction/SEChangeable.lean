import ATI.Reconstruction.D7Action

/-! Minimal extension of SE: a purpose-bearing system that can revise which
represented means it will select, the revised means staying represented
(`SERevisable`). Revisability is a capacity/interface; it does not itself say
which revised means is chosen, and it does not follow from T-DOM: a system
that always represents one fixed means can satisfy T-DOM without it. A choice
rule is supplied separately. -/
namespace ATI.Reconstruction.SEChangeable

structure System (State Action Outcome : Type) where
  decision : State → D7Action.Decision Action Outcome
  revise : State → Action → D7Action.Decision Action Outcome
  revise_selected : ∀ x action, (revise x action).selected = action
  revise_represented : ∀ x action, (revise x action).represented action

def SEChangeable (S : System State Action Outcome) : Prop :=
  ∀ x action, (S.revise x action).represented action

def SE (S : System State Action Outcome) : Prop :=
  ∃ x, (S.decision x).represented (S.decision x).selected

def SERevisable (S : System State Action Outcome) : Prop :=
  SE S ∧ SEChangeable S

theorem system_is_changeable (S : System State Action Outcome) :
    SEChangeable S := S.revise_represented

theorem seRevisable_implies_se_changeable (S : System State Action Outcome)
    (hrev : SERevisable S) : SEChangeable S := hrev.2

theorem changeable_revision_selects_requested_action
    (S : System State Action Outcome) (x : State) (action : Action) :
    (S.revise x action).selected = action ∧
      (S.revise x action).represented action :=
  ⟨S.revise_selected x action, S.revise_represented x action⟩

end ATI.Reconstruction.SEChangeable
