namespace ATI.Reconstruction.PhenomenalHistory

/-- The supplied phenomenal fact set is the complete actual history. -/
structure History (Event : Type) where
  facts : Event → Prop

def Complete {Event : Type} (H : History Event) (record : Event → Prop) : Prop :=
  ∀ e, record e ↔ H.facts e

def FactEquivalent {Event : Type} (H : History Event)
    (left right : Event → Prop) : Prop :=
  ∀ e, (H.facts e ∧ left e) ↔ (H.facts e ∧ right e)

theorem complete_history_unique {Event : Type} (H : History Event)
    (left right : Event → Prop) (hl : Complete H left) (hr : Complete H right) :
    left = right := by
  funext e
  exact propext ((hl e).trans (hr e).symm)

theorem outside_history_is_null {Event : Type} (H : History Event)
    (description : Event → Prop)
    (outside : ∀ e, description e → ¬ H.facts e) :
    FactEquivalent H description (fun _ => False) := by
  intro e
  constructor
  · intro h
    exact False.elim (outside e h.2 h.1)
  · intro h
    exact False.elim h.2

/-- An actual execution obeys the supplied physical relation; success is not a field. -/
structure Execution (Action Outcome : Type) (law : Action → Outcome → Prop) where
  chosen : Action
  result : Outcome
  followsLaw : law chosen result

theorem execution_need_not_succeed :
    ∃ e : Execution Bool Bool (fun _ result => result = false), e.result ≠ true := by
  exact ⟨⟨true, false, rfl⟩, by decide⟩

end ATI.Reconstruction.PhenomenalHistory
