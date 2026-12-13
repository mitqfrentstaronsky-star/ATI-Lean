import ATI.Purpose

/-!
Historical policy-based interpretation. The unrestricted Policy type and the
universal quantification used for Incompatible are modeling choices, not an
already-derived action space of the manuscript. Not a dependency of the rebuilt
normative core; its actual-purpose conditions are now separate interfaces.

A refinement of the autonomous/root-purpose part of D7 and L-DEFR.
Policy selection, representation and the three functional roles are separated.
`policyFaithful` is still a semantic boundary: it is NOT defined as target success,
omniscient prediction, or absence of external obstacles. Physical realization of
modeling/evaluation/causal direction remains to be connected to Paper I.
-/
namespace ATI.Dominance
universe u v w

structure Frame (State : Type u) (Goal : Type v) (Policy : Type w) where
  represented : State → Goal → Prop
  models : State → Goal → Prop
  evaluates : State → Goal → Prop
  causallyDirects : State → Goal → Prop
  independent : State → Goal → Prop
  selected : State → Option Policy
  policyFaithful : State → Goal → Policy → Prop

variable {State : Type u} {Goal : Type v} {Policy : Type w}

def Faithful (F : Frame State Goal Policy) (x : State) (p : Goal) : Prop :=
  ∃ policy, F.selected x = some policy ∧ F.policyFaithful x p policy

def Purpose (F : Frame State Goal Policy) (x : State) (p : Goal) : Prop :=
  F.represented x p ∧ F.models x p ∧ F.evaluates x p ∧
    F.causallyDirects x p ∧ Faithful F x p

def Root (F : Frame State Goal Policy) (x : State) (p : Goal) : Prop :=
  Purpose F x p ∧ F.independent x p

/-- Conflict concerns whole operative policies, not necessarily immediate acts. -/
def Incompatible (F : Frame State Goal Policy) (x : State) (p q : Goal) : Prop :=
  ∀ policy, ¬ (F.policyFaithful x p policy ∧ F.policyFaithful x q policy)

def signature (F : Frame State Goal Policy) : PurposeSignature State Goal where
  represented := F.represented
  purpose := Purpose F
  root := Root F
  faithful := Faithful F
  incompatible := Incompatible F

theorem purpose_requires_faithful_selection (F : Frame State Goal Policy)
    (x : State) (p : Goal) (h : Purpose F x p) : Faithful F x p := h.2.2.2.2

/-- This discharges the old abstract incompatibility law for the new semantics. -/
theorem incompatible_fidelity_impossible (F : Frame State Goal Policy)
    (x : State) (p q : Goal) (hi : Incompatible F x p q) :
    ¬ (Faithful F x p ∧ Faithful F x q) := by
  intro h
  obtain ⟨a, ha, hpa⟩ := h.1
  obtain ⟨b, hb, hqb⟩ := h.2
  have hab : a = b := Option.some.inj (ha.symm.trans hb)
  subst b
  exact hi a ⟨hpa, hqb⟩

theorem constitutiveLaws (F : Frame State Goal Policy) :
    ConstitutiveLaws (signature F) where
  root_is_purpose := by intros _ _ h; exact h.1
  purpose_is_represented := by intros _ _ h; exact h.1
  purpose_requires_fidelity := purpose_requires_faithful_selection F
  incompatibility_excludes_joint_fidelity := incompatible_fidelity_impossible F

theorem no_selection_no_purpose (F : Frame State Goal Policy) (x : State)
    (h : F.selected x = none) : ¬ ∃ p, Purpose F x p := by
  intro hp
  obtain ⟨p, hp⟩ := hp
  obtain ⟨a, ha, _⟩ := purpose_requires_faithful_selection F x p hp
  have hn : (none : Option Policy) = some a := h.symm.trans ha
  cases hn

theorem missing_model_excludes_purpose (F : Frame State Goal Policy)
    (x : State) (p : Goal) (h : ¬ F.models x p) : ¬ Purpose F x p := by
  intro hp
  exact h hp.2.1

theorem missing_evaluation_excludes_purpose (F : Frame State Goal Policy)
    (x : State) (p : Goal) (h : ¬ F.evaluates x p) : ¬ Purpose F x p := by
  intro hp
  exact h hp.2.2.1

theorem missing_direction_excludes_purpose (F : Frame State Goal Policy)
    (x : State) (p : Goal) (h : ¬ F.causallyDirects x p) : ¬ Purpose F x p := by
  intro hp
  exact h hp.2.2.2.1

theorem selected_unfaithful_excludes_purpose (F : Frame State Goal Policy)
    (x : State) (p : Goal) (a : Policy) (ha : F.selected x = some a)
    (hn : ¬ F.policyFaithful x p a) : ¬ Purpose F x p := by
  intro hp
  obtain ⟨b, hb, hf⟩ := purpose_requires_faithful_selection F x p hp
  have hab : a = b := Option.some.inj (ha.symm.trans hb)
  subst b
  exact hn hf

theorem incompatible_roots_excluded (F : Frame State Goal Policy)
    (x : State) (p q : Goal) (hi : Incompatible F x p q) :
    ¬ (Root F x p ∧ Root F x q) := by
  exact ATI.incompatible_roots_cannot_cohold (constitutiveLaws F) x p q hi

end ATI.Dominance
