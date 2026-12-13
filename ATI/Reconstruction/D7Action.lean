import ATI.Reconstruction.Facts
import ATI.Reconstruction.TargetContentAudit

/-! D7 at one represented decision. `Respects` records only D7(a)'s necessary
condition; `PurposeDominance` also records the revised D7 target-directed
selection constraint. No numeric ordering, O5, or maximization principle is
built into D7. Condition C must be justified as a prerequisite of the target;
its converse is NOT assumed. Representations live in the decision record, not
in a space of real worlds. Physical execution can differ from selection.
This is an operational interface, not a proof that arbitrary physical systems
instantiate L-DEFR. Conditional delegated dominance is outside this fragment.
-/
namespace ATI.Reconstruction.D7Action
universe u v i j a o

structure Goal (Outcome : Type o) where
  target : Outcome → Prop
  condition : Outcome → Prop
  necessary : ∀ outcome, target outcome → condition outcome

structure Decision (Action : Type a) (Outcome : Type o) where
  represented : Action → Prop
  predicted : Action → Outcome
  selected : Action
  selected_represented : represented selected
  actual : Outcome

/-- The represented means negates a necessary target condition. This uses
model content; conclusions about reality require corresponding correctness. -/
def Destroys {Action : Type a} {Outcome : Type o}
    (G : Goal Outcome) (D : Decision Action Outcome) (action : Action) : Prop :=
  D.represented action ∧ ¬ G.condition (D.predicted action)

/-- Only the D7(a) necessary-condition constraint on represented means.
This does not establish that the purpose participated in forming the choice.
In particular, accidental compliance also satisfies this predicate. -/
def Respects {Action : Type a} {Outcome : Type o}
    (G : Goal Outcome) (D : Decision Action Outcome) : Prop :=
  G.condition (D.predicted D.selected)

/-- Revised D7 dominance combines prerequisite preservation with a general
target-advancement ordering on represented means. The ordering is part of the
held purpose's decision content; it is not an expected-Q or ArgMax definition.
The field `strict_direction` concerns selected means, not actual execution. -/
structure PurposeDominance {Action : Type a} {Outcome : Type o}
    (G : Goal Outcome) (D : Decision Action Outcome) where
  respects_condition : Respects G D
  advances : Action → Action → Prop
  strict_direction :
    ∀ higher lower, D.represented higher → D.represented lower →
      advances higher lower → D.selected ≠ lower

theorem lower_means_not_selected_under_d7
    {Action : Type a} {Outcome : Type o}
    {G : Goal Outcome} {D : Decision Action Outcome}
    (dominance : PurposeDominance G D) (higher lower : Action)
    (higher_present : D.represented higher)
    (lower_present : D.represented lower)
    (higher_advances : dominance.advances higher lower) :
    D.selected ≠ lower :=
  dominance.strict_direction higher lower higher_present lower_present higher_advances

/-- Diagnostic: a vacuous prerequisite permits every recorded decision,
regardless of the target. This is not a full D7-purpose construction. -/
def permissiveGoal {Outcome : Type o} (target : Outcome → Prop) : Goal Outcome where
  target := target
  condition := fun _ => True
  necessary := fun _ _ => True.intro

theorem all_decisions_respect_trivial_presupposition
    {Action : Type a} {Outcome : Type o} (target : Outcome → Prop)
    (D : Decision Action Outcome) : Respects (permissiveGoal target) D := True.intro

theorem destroying_means_cannot_be_selected {Action : Type a} {Outcome : Type o}
    (G : Goal Outcome) (D : Decision Action Outcome) (dominance : Respects G D)
    (action : Action) (destroys : Destroys G D action) : D.selected ≠ action := by
  intro same
  exact destroys.2 (same ▸ dominance)

theorem selected_condition_holds_if_prediction_correct {Action : Type a} {Outcome : Type o}
    (G : Goal Outcome) (D : Decision Action Outcome) (dominance : Respects G D)
    (correct : D.actual = D.predicted D.selected) : G.condition D.actual := by
  rw [correct]
  exact dominance

/-- Connect existing root/fidelity facts to D7(a)'s prerequisite constraint.
This is only the prerequisite projection of the revised full D7 interface. -/
structure Interpretation {State : Type u} {Purpose : Type v} {Index : Type i}
    {Point : Type j} (A : Facts.Frame State Purpose Index Point)
    (Action : Type a) (Outcome : Type o) where
  goal : Purpose → Goal Outcome
  decision : State → Decision Action Outcome
  faithful_respects : ∀ x p, A.faithful x p → Respects (goal p) (decision x)

theorem root_cannot_select_destroyer {State : Type u} {Purpose : Type v}
    {Index : Type i} {Point : Type j} {Action : Type a} {Outcome : Type o}
    (A : Facts.Frame State Purpose Index Point) (I : Interpretation A Action Outcome)
    (x : State) (p : Purpose) (root : A.root x p) (action : Action)
    (destroys : Destroys (I.goal p) (I.decision x) action) :
    (I.decision x).selected ≠ action :=
  destroying_means_cannot_be_selected _ _
    (I.faithful_respects x p (A.purpose_requires_fidelity x p
      (Facts.root_is_operative A x p root))) action destroys

/-- If the model predicts target attainment, no justified necessary condition
can classify that action as target-destroying. -/
theorem predicted_achievement_prevents_destruction {Action : Type a} {Outcome : Type o}
    (G : Goal Outcome) (D : Decision Action Outcome) (action : Action)
    (attains : G.target (D.predicted action)) : ¬ Destroys G D action :=
  fun destroys => destroys.2 (G.necessary _ attains)

def paths (selected : ProspectiveChoice.Path) : Decision ProspectiveChoice.Path Nat where
  represented := fun _ => True
  predicted := ProspectiveChoice.decision.amount
  selected := selected
  selected_represented := True.intro
  actual := ProspectiveChoice.decision.amount selected

/-- Diagnostic target ONLY, not asserted to be derived P*. Once this goal
is supplied, D7's generic means constraint excludes 6 with no ranking rule. -/
def reachNine : Goal Nat where
  target := fun amount => amount = 9
  condition := fun amount => amount = 9
  necessary := fun _ h => h

theorem reach_nine_excludes_six (selected : ProspectiveChoice.Path)
    (dominance : Respects reachNine (paths selected)) : selected ≠ .six := by
  apply destroying_means_cannot_be_selected reachNine (paths selected) dominance .six
  exact ⟨True.intro, by change ¬ (6 = 9); decide⟩

theorem reach_nine_has_a_witness : Respects reachNine (paths .nine) := rfl

/-- Concrete refinement of the existing Facts interface; on its operative
root stage the decision is constrained by the diagnostic target. -/
def diagnosticInterpretation : Interpretation StandingModel.agent ProspectiveChoice.Path Nat where
  goal := fun _ => reachNine
  decision := fun _ => paths .nine
  faithful_respects := fun _ _ _ => reach_nine_has_a_witness

/-- For the OLD completion target, even choosing the strongest prerequisite
(the target itself) still allows 6. This is a boundary test, not full ATI. -/
def closureGoal : Goal Nat where
  target := TargetContentAudit.encodedCompletion
  condition := TargetContentAudit.encodedCompletion
  necessary := fun _ h => h

theorem closure_allows_six_under_means_constraint : Respects closureGoal (paths .six) :=
  TargetContentAudit.completion_accepts_six

theorem no_necessary_condition_of_old_target_can_reject_six
    (condition : Nat → Prop)
    (necessary : ∀ amount, TargetContentAudit.encodedCompletion amount → condition amount) :
    condition 6 := necessary 6 TargetContentAudit.completion_accepts_six

/-- Keeping a necessary condition does not assert success, even with a
correct prediction. This avoids smuggling ought-implies-achievement into D7. -/
def unfinishedGoal : Goal Nat where
  target := fun n => n = 2
  condition := fun n => 0 < n
  necessary := by intro n h; subst n; decide

def unfinishedDecision : Decision Unit Nat where
  represented := fun _ => True
  predicted := fun _ => 1
  selected := ()
  selected_represented := True.intro
  actual := 1

theorem means_constraint_does_not_force_success :
    Respects unfinishedGoal unfinishedDecision ∧
    unfinishedDecision.actual = unfinishedDecision.predicted unfinishedDecision.selected ∧
    ¬ unfinishedGoal.target unfinishedDecision.actual := by
  exact ⟨by change 0 < 1; decide, rfl, by change ¬ (1 = 2); decide⟩

end ATI.Reconstruction.D7Action
