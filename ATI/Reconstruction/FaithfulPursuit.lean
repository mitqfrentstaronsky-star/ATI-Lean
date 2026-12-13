import ATI.Reconstruction.InformationConvergence
import ATI.Reconstruction.SubjectiveEvaluation

/-! Holding a purpose and satisfying its target are distinct. Faithfulness
contains no maximization rule. No-self-deception is a supplied predicate,
not a proposed psychological definition. -/
namespace ATI.Reconstruction.FaithfulPursuit

structure PurposeIdentity (State : Type) where
  target : State → Prop

structure Pursuit (State Action : Type) where
  purpose : PurposeIdentity State
  holds : Nat → PurposeIdentity State → Prop
  noSelfDeception : Nat → Prop
  representedTarget : Nat → State → Prop
  information : InformationConvergence.InformationModel Action
  fullInformation : Nat → Prop

/-- Approved semantics on a stated pursuit interval. Full information is
not asserted to occur. Temporary prediction error remains possible. -/
def FaithfulDuring {State Action : Type} (P : Pursuit State Action)
    (active : Nat → Prop) : Prop :=
  ∀ n, active n →
    P.holds n P.purpose ∧ P.noSelfDeception n ∧
    (∀ s, P.representedTarget n s ↔ P.purpose.target s) ∧
    (P.fullInformation n →
      InformationConvergence.InformationSufficient P.information n)

theorem probability_does_not_change_target {State Action : Type}
    (P : Pursuit State Action) (active : Nat → Prop)
    (faithful : FaithfulDuring P active) (n : Nat) (hn : active n) (s : State) :
    P.representedTarget n s ↔ P.purpose.target s :=
  (faithful n hn).2.2.1 s

theorem corrected_prediction_persists {State Action : Type}
    (P : Pursuit State Action) (active : Nat → Prop)
    (faithful : FaithfulDuring P active) (n : Nat) (hn : active n)
    (full : P.fullInformation n) :
    InformationConvergence.EventuallyEqual P.information.prediction
      (fun _ => P.information.factAmount) :=
  InformationConvergence.exact_at_sufficient_implies_eventual P.information
    ((faithful n hn).2.2.2 full)

/-- This compares the quantities covered by the supplied information model.
Actual-outcome accuracy alone does not establish all-candidate accuracy. -/
theorem corrected_argmax_persists {State Action : Type}
    (P : Pursuit State Action) (active : Nat → Prop)
    (faithful : FaithfulDuring P active) (n : Nat) (hn : active n)
    (full : P.fullInformation n) :
    ∀ k, n ≤ k → ∀ a,
      SubjectiveEvaluation.Argmax (P.information.prediction k) a ↔
        SubjectiveEvaluation.Argmax P.information.factAmount a := by
  intro k hk a
  have exactAt := InformationConvergence.sufficient_persists P.information
    ((faithful n hn).2.2.2 full) k hk
  have eq : P.information.prediction k = P.information.factAmount :=
    funext exactAt
  rw [eq]

namespace Boundary

def amount (a : Bool) : Nat := if a then 9 else 6

def accurate : InformationConvergence.InformationModel Bool where
  factAmount := amount
  prediction := fun _ => amount
  error_nonincreasing := by intro n a; exact Nat.le_refl _

def pursuit : Pursuit Unit Bool where
  purpose := ⟨fun _ => True⟩
  holds := fun _ _ => True
  noSelfDeception := fun _ => True
  representedTarget := fun _ _ => True
  information := accurate
  fullInformation := fun _ => True

theorem faithful_and_fully_correct :
    FaithfulDuring pursuit (fun _ => True) ∧
    (∀ n, InformationConvergence.InformationSufficient pursuit.information n) := by
  constructor
  · intro n _
    exact ⟨True.intro, True.intro, fun _ => Iff.rfl, fun _ _ => rfl⟩
  · intro n a
    rfl

/-- This weak record contains neither actual selection nor an instance of P*.
It only checks that this predicate does not constrain an independent amount
ordering. It is not a counterexample about a faithful T19 or O5 agent. -/
theorem faithful_predicate_does_not_constrain_amount_order :
    FaithfulDuring pursuit (fun _ => True) ∧
    pursuit.purpose.target () ∧
    ¬ SubjectiveEvaluation.Argmax amount false := by
  refine ⟨faithful_and_fully_correct.1, True.intro, ?_⟩
  intro h
  have impossible := h true
  change 9 ≤ 6 at impossible
  omega

end Boundary
end ATI.Reconstruction.FaithfulPursuit
