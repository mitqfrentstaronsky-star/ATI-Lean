import Init

/-!
Paper I, L-IH's explicit historical-content representation. An Event denotes
an occurrence, with its identity/context fixed, not merely an event kind.
Record equivalence forgets enumeration order, not occurrence identity.

For relational identity the supplied record must be the COMPLETE actual
history. A state-cut is only a partial record. This representation implements
the paper's constitutive identity criterion; it does not infer equality of
arbitrary ontic bearers from the bare binary interaction predicate.
-/
namespace ATI.PaperI.History
universe u v

abbrev Record (Event : Type u) := Event → Prop

variable {Event : Type u} {System : Type v}

def Same (h k : Record Event) : Prop := ∀ e, h e ↔ k e

def Extends (h k : Record Event) : Prop := ∀ e, h e → k e

def SameIdentity (full : System → Record Event) (a b : System) : Prop :=
  Same (full a) (full b)

theorem same_refl (h : Record Event) : Same h h := fun _ => Iff.rfl

theorem same_symm {h k : Record Event} (hk : Same h k) : Same k h :=
  fun e => (hk e).symm

theorem same_trans {h k l : Record Event} (hk : Same h k) (kl : Same k l) :
    Same h l := fun e => (hk e).trans (kl e)

theorem extends_refl (h : Record Event) : Extends h h := fun _ he => he

theorem extends_trans {h k l : Record Event} (hk : Extends h k)
    (kl : Extends k l) : Extends h l := fun e he => kl e (hk e he)

theorem same_iff_mutual_extension (h k : Record Event) :
    Same h k ↔ Extends h k ∧ Extends k h := by
  constructor
  · intro hs
    exact ⟨fun e => (hs e).mp, fun e => (hs e).mpr⟩
  · intro hs e
    exact ⟨hs.1 e, hs.2 e⟩

/-- A comparison record, not an operation physically undoing an actual event. -/
def erase (h : Record Event) (removed : Event) : Record Event :=
  fun e => h e ∧ e ≠ removed

theorem erasing_constituent_changes_record (h : Record Event) (e : Event)
    (occurred : h e) : ¬ Same h (erase h e) := by
  intro same
  exact ((same e).mp occurred).2 rfl

theorem erasing_constituent_changes_identity (full : System → Record Event)
    (a b : System) (e : Event) (occurred : full a e)
    (erased : Same (full b) (erase (full a) e)) : ¬ SameIdentity full a b := by
  intro same
  exact erasing_constituent_changes_record (full a) e occurred
    (same_trans same erased)

theorem extension_preserves_occurred {h k : Record Event}
    (growth : Extends h k) (e : Event) (occurred : h e) : k e :=
  growth e occurred

theorem new_event_changes_record {h k : Record Event}
    (e : Event) (new : k e) (absent : ¬ h e) : ¬ Same h k := by
  intro same
  exact absent ((same e).mpr new)

end ATI.PaperI.History
