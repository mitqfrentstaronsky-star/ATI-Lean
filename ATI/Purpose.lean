/-!
Phase 1: a necessary-condition interface, NOT a complete definition of D7.
`faithful` denotes effective faithful action-direction, not target success.
The role realization, epistemic qualifications, external limitations and IDP
gates remain to be formalized. Laws are explicit arguments, not global axioms.
-/
namespace ATI

universe u v

structure PurposeSignature (State : Type u) (Goal : Type v) where
  represented : State → Goal → Prop
  purpose : State → Goal → Prop
  root : State → Goal → Prop
  faithful : State → Goal → Prop
  incompatible : State → Goal → Goal → Prop

/-- Selected constitutive conditions, not a claim to encode all of ATI. -/
structure ConstitutiveLaws {State : Type u} {Goal : Type v}
    (S : PurposeSignature State Goal) : Prop where
  root_is_purpose : ∀ x p, S.root x p → S.purpose x p
  purpose_is_represented : ∀ x p, S.purpose x p → S.represented x p
  purpose_requires_fidelity : ∀ x p, S.purpose x p → S.faithful x p
  incompatibility_excludes_joint_fidelity :
    ∀ x p q, S.incompatible x p q → ¬ (S.faithful x p ∧ S.faithful x q)

section Consequences
variable {State : Type u} {Goal : Type v}
variable {S : PurposeSignature State Goal} (L : ConstitutiveLaws S)
include L

theorem no_purpose_without_fidelity (x : State) (p : Goal)
    (hf : ¬ S.faithful x p) : ¬ S.purpose x p := by
  intro hp
  exact hf (L.purpose_requires_fidelity x p hp)

theorem represented_without_fidelity_is_not_purpose (x : State) (p : Goal)
    (h : S.represented x p ∧ ¬ S.faithful x p) : ¬ S.purpose x p := by
  exact no_purpose_without_fidelity L x p h.2

theorem incompatible_purposes_cannot_cohold (x : State) (p q : Goal)
    (hi : S.incompatible x p q) : ¬ (S.purpose x p ∧ S.purpose x q) := by
  intro h
  exact L.incompatibility_excludes_joint_fidelity x p q hi
    ⟨L.purpose_requires_fidelity x p h.1,
      L.purpose_requires_fidelity x q h.2⟩

theorem incompatible_roots_cannot_cohold (x : State) (p q : Goal)
    (hi : S.incompatible x p q) : ¬ (S.root x p ∧ S.root x q) := by
  intro h
  exact incompatible_purposes_cannot_cohold L x p q hi
    ⟨L.root_is_purpose x p h.1, L.root_is_purpose x q h.2⟩

theorem root_excludes_incompatible_root (x : State) (p q : Goal)
    (hp : S.root x p) (hi : S.incompatible x p q) : ¬ S.root x q := by
  intro hq
  exact incompatible_roots_cannot_cohold L x p q hi ⟨hp, hq⟩

/-- Representation alone does not imply SE. This only names the D7-bearing test. -/
def PurposeBearing (x : State) : Prop := ∃ p, S.purpose x p

theorem no_fidelity_means_no_purpose_bearing (x : State)
    (h : ∀ p, ¬ S.faithful x p) : ¬ PurposeBearing (S := S) x := by
  intro hp
  obtain ⟨p, hp⟩ := hp
  exact no_purpose_without_fidelity L x p (h p) hp

end Consequences
end ATI
