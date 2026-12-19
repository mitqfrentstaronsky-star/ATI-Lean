import Init

/- A single lemma. State indexes information, not physical outcomes.
   P s w is the source requirement on a fully specified reference w.
   check x a w tests the decoded answer a to the fixed factual question
   x in that reference. It is specified separately from P, before either
   state is evaluated. Neither a forecast nor a choice is an argument. -/
namespace ATI.PurposeObject

variable {State Context Case Answer : Type}

def Admissible (P : State → Context → Prop)
    (check : Case → Answer → Context → Prop)
    (s : State) (x : Case) (a : Answer) : Prop :=
  ∀ w, P s w → check x a w

/-- The source has the same truth conditions on all complete reference
    contexts. The set of defensible answers to a fixed question survives.
    Given an old defensible answer, its persistence against EVERY new
    defensible answer is equivalent to identification at the old state.
    Equality is on decoded answers. Use equivalence classes for synonyms. -/
theorem preserve
    (P : State → Context → Prop)
    (check : Case → Answer → Context → Prop)
    (s t : State)
    (stable : ∀ w, P s w ↔ P t w) :
    (∀ x a, Admissible P check s x a ↔ Admissible P check t x a) ∧
    (∀ x a, Admissible P check s x a →
      (Admissible P check t x a ∧
       ((∀ b, Admissible P check t x b → b = a) ↔
        (∀ b, Admissible P check s x b → b = a)))) := by
  have transfer (x : Case) (a : Answer) :
      Admissible P check s x a ↔ Admissible P check t x a :=
    ⟨fun old w ht => old w ((stable w).mpr ht),
     fun new w hs => new w ((stable w).mp hs)⟩
  refine ⟨transfer, ?_⟩
  intro x a old
  exact ⟨(transfer x a).mp old,
    fun allNew b hb => allNew b ((transfer x b).mp hb),
    fun allOld b hb => allOld b ((transfer x b).mpr hb)⟩

end ATI.PurposeObject
