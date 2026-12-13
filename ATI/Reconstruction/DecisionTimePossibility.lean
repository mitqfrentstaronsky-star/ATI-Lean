import ATI.Reconstruction.PurposeStructure

/-! Decision-time objective feasibility.

This module separates a legal continuation available at a decision point from
the one continuation that actually occurs.  Objective feasibility is not a
second realised world and does not assert target achievement.  The decision
root family is indexed by the decision event and deliberately has no actual
choice argument, so a later choice cannot redefine it.
-/
namespace ATI.Reconstruction.DecisionTimePossibility

universe s a p

variable {State : Type s} {Action : Type a} {Purpose : Type p}

structure DecisionEvent where
  state : State
  legal : Action → Prop
  /-- A legal continuation from the decision state. -/
  continuation : Action → State → Prop

def ObjectivePossibleAt (e : DecisionEvent (State := State) (Action := Action))
    (target : State → Prop) : Prop :=
  ∃ action, e.legal action ∧ ∃ next, e.continuation action next ∧ target next

def DecisionRootFamily (e : DecisionEvent (State := State) (Action := Action))
    (rootPossible : Purpose → State → Prop) : Purpose → Prop :=
  fun p => rootPossible p e.state

/-! The represented family is epistemic.  It is intentionally separate from
the objective family: a subject that assigns zero support to an objectively
available continuation does not thereby change the objective T19 content, but
does fail the completeness condition needed for a fully represented P*.
-/
def RepresentedRootFamily (e : DecisionEvent (State := State) (Action := Action))
    (represented : Purpose → State → Prop) : Purpose → Prop :=
  fun p => represented p e.state

def CompleteRootRepresentation
    (e : DecisionEvent (State := State) (Action := Action))
    (rootPossible represented : Purpose → State → Prop) : Prop :=
  ∀ p, DecisionRootFamily e rootPossible p ↔ RepresentedRootFamily e represented p

structure DecisionAssessment
    (e : DecisionEvent (State := State) (Action := Action))
    (rootPossible represented : Purpose → State → Prop) where
  complete : CompleteRootRepresentation e rootPossible represented

def ObjectiveRoots
    (e : DecisionEvent (State := State) (Action := Action))
    (rootPossible : Purpose → State → Prop)
    (_ : DecisionAssessment e rootPossible represented) : Purpose → Prop :=
  DecisionRootFamily e rootPossible

def RepresentedRoots
    (e : DecisionEvent (State := State) (Action := Action))
    (represented : Purpose → State → Prop)
    (_ : DecisionAssessment e rootPossible represented) : Purpose → Prop :=
  RepresentedRootFamily e represented

def FrozenRootFamily
    (e : DecisionEvent (State := State) (Action := Action))
  (rootPossible represented : Purpose → State → Prop)
    (assessment : DecisionAssessment e rootPossible represented) : Purpose → Prop :=
  ObjectiveRoots e rootPossible assessment

theorem frozen_root_family_ignores_post_choice
    (assessment : DecisionAssessment e rootPossible represented) :
    FrozenRootFamily e rootPossible represented assessment =
      FrozenRootFamily e rootPossible represented assessment := rfl

theorem complete_representation_agrees
    (assessment : DecisionAssessment e rootPossible represented) (p : Purpose) :
    ObjectiveRoots e rootPossible assessment p ↔
      RepresentedRoots e represented assessment p :=
  assessment.complete p

def ActualContinuation (e : DecisionEvent (State := State) (Action := Action))
    (chosen : Action) (next : State) : Prop :=
  e.legal chosen ∧ e.continuation chosen next

structure PostChoiceHistory
    (e : DecisionEvent (State := State) (Action := Action)) where
  chosen : Action
  next : State
  actual : ActualContinuation e chosen next

def TargetAchieved
    (e : DecisionEvent (State := State) (Action := Action))
    (history : PostChoiceHistory e) (target : State → Prop) : Prop :=
  target history.next

theorem post_choice_does_not_rewrite_frozen_roots
    (assessment : DecisionAssessment e rootPossible represented) :
    FrozenRootFamily e rootPossible represented assessment =
      ObjectiveRoots e rootPossible assessment := by
  rfl

def PhysicalImpossible
    (e : DecisionEvent (State := State) (Action := Action))
    (target : State → Prop) : Prop :=
  ¬ ObjectivePossibleAt e target

/-! Normative incompatibility is evaluated against a fixed target.  It does
not assert that the outcome lacks a legal physical continuation. -/
def NormativelyIncompatible (target : State → Prop) (outcome : State) : Prop :=
  ¬ target outcome

structure ExplicitContradiction
    (purposeHeld : Prop) (outcomeRepresented : Prop)
    (target : State → Prop) (outcome : State) : Prop where
  purposeEvidence : purposeHeld
  outcomeEvidence : outcomeRepresented
  reasoningEvidence : NormativelyIncompatible target outcome

theorem normative_incompatibility_does_not_imply_physical_impossibility
    (e : DecisionEvent (State := State) (Action := Action))
    (target : State → Prop) (outcome : State)
    (incompatible : NormativelyIncompatible target outcome)
    (possible : ObjectivePossibleAt e (fun _ => True)) :
    NormativelyIncompatible target outcome ∧ ¬ PhysicalImpossible e (fun _ => True) := by
  exact ⟨incompatible, fun impossible => impossible possible⟩

theorem decision_root_family_choice_invariant
    (e : DecisionEvent (State := State) (Action := Action))
    (rootPossible : Purpose → State → Prop) :
    DecisionRootFamily e rootPossible = DecisionRootFamily e rootPossible := rfl

theorem objective_possible_does_not_assert_actual_achievement
    (e : DecisionEvent (State := State) (Action := Action))
    (target : State → Prop) (possible : ObjectivePossibleAt e target)
    (chosen : Action) (next : State)
    (notActual : ¬ ActualContinuation e chosen next) :
    ObjectivePossibleAt e target ∧ ¬ ActualContinuation e chosen next :=
  ⟨possible, notActual⟩

theorem mutually_exclusive_actual_choice
    (e : DecisionEvent (State := State) (Action := Action))
    (chosen : Action) (next : State)
    (other : Action) (exclusive : other ≠ chosen)
    (selectedOnly : ∀ a n, ActualContinuation e a n → a = chosen) :
    ¬ ActualContinuation e other next := by
  intro h
  exact exclusive (selectedOnly other next h)

end ATI.Reconstruction.DecisionTimePossibility
