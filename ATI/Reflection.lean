import ATI.Purpose

namespace ATI
universe u v

/--
UNPROVED INTERFACE to T19 plus operational reflective uptake.
`eligible` is NOT defined as SE-open membership, nor as mere reasoning capacity.
The full ATI development must supply its intended semantics and prove `establishes`.
Packaging this as an explicit theorem argument does not prove T19.
-/
structure T19Interface {State : Type u} {Goal : Type v}
    (S : PurposeSignature State Goal) where
  star : Goal
  eligible : State → Prop
  establishes : ∀ x, eligible x → S.root x star

section T19Consequences
variable {State : Type u} {Goal : Type v}
variable {S : PurposeSignature State Goal}
variable (L : ConstitutiveLaws S) (T : T19Interface S)
include L

theorem eligible_excludes_incompatible_root (x : State) (k : Goal)
    (hx : T.eligible x) (hi : S.incompatible x T.star k) : ¬ S.root x k := by
  exact root_excludes_incompatible_root L x T.star k (T.establishes x hx) hi

/-- No state witnesses this whole configuration; not a physical halting claim. -/
theorem no_conflicting_root_configuration :
    ¬ ∃ x k, T.eligible x ∧ S.root x k ∧ S.incompatible x T.star k := by
  intro h
  obtain ⟨x, k, hx, hk, hi⟩ := h
  exact eligible_excludes_incompatible_root L T x k hx hi hk

/-- A stronger claim (all other roots equal star) is deliberately NOT asserted. -/
theorem eligible_has_effective_star (x : State) (hx : T.eligible x) :
    S.purpose x T.star ∧ S.faithful x T.star := by
  have hp := L.root_is_purpose x T.star (T.establishes x hx)
  exact ⟨hp, L.purpose_requires_fidelity x T.star hp⟩

end T19Consequences

/-- Finite reflexive-transitive reachability; no termination assumption hidden here. -/
inductive Reach {State : Type u} (step : State → State → Prop) :
    State → State → Prop where
  | refl (x) : Reach step x x
  | next {x y z} : Reach step x y → step y z → Reach step x z

section Preservation
variable {State : Type u} {Goal : Type v}
variable {S : PurposeSignature State Goal} (T : T19Interface S)
variable {step : State → State → Prop}

/-- Preservation is a visible premise, not deduced from capacity to reflect. -/
theorem eligible_preserved_on_reach
    (preserves : ∀ x y, T.eligible x → step x y → T.eligible y)
    {x y : State} (hx : T.eligible x) (path : Reach step x y) : T.eligible y := by
  induction path with
  | refl => exact hx
  | next _ hs ih => exact preserves _ _ ih hs

theorem star_preserved_on_reach
    (preserves : ∀ x y, T.eligible x → step x y → T.eligible y)
    {x y : State} (hx : T.eligible x) (path : Reach step x y) : S.root y T.star := by
  exact T.establishes y (eligible_preserved_on_reach T preserves hx path)

/-- Deletion forces loss of eligibility, not loss of every possible purpose. -/
theorem star_absence_excludes_eligibility (x : State)
    (h : ¬ S.root x T.star) : ¬ T.eligible x := by
  intro hx
  exact h (T.establishes x hx)

end Preservation
end ATI
