import ATI.Reconstruction.WeakDominanceFoundation
import ATI.Reconstruction.PurposeStructure

/-! Explicit constraint-channel implementation, not an unrestricted physical
realization of L-DEFR. The program reads a fixed pre-choice record, goal and
comparison, then returns a selection. Actual execution is supplied separately.
No nonempty comparison or numerical direction is required. -/
namespace ATI.Reconstruction.PreChoiceMechanism
open WeakDominanceFoundation

universe u v s
variable {Action : Type u} {Outcome : Type v}

/-- One program shared across contexts. Its only purpose-dependent input is
an admissibility predicate; other inputs remain explicit and fixed. -/
structure Selector (Action : Type u) where
  run : (Action → Prop) → Action
  sound : ∀ (allowed : Action → Prop), (∃ m, allowed m) → allowed (run allowed)

def selected (S : Selector Action) (G : D7Action.Goal Outcome)
    (C : PreChoice Action Outcome) (advances : Action → Action → Prop) : Action :=
  S.run (Admits G C advances)

theorem selected_admitted (S : Selector Action) (G : D7Action.Goal Outcome)
    (C : PreChoice Action Outcome) (advances : Action → Action → Prop)
    (available : ∃ m, Admits G C advances m) :
    Admits G C advances (selected S G C advances) := S.sound _ available

/-- D7's certificate now follows from an explicit admissibility-based program.
Soundness is a named implementation contract, not a consequence of ontology. -/
def implementedDominance (S : Selector Action) (G : D7Action.Goal Outcome)
    (C : PreChoice Action Outcome) (advances : Action → Action → Prop)
    (available : ∃ m, Admits G C advances m) (actual : Outcome) :
    D7Action.PurposeDominance G
      (decisionFor C (selected S G C advances)
        (selected_admitted S G C advances available).1 actual) where
  respects_condition := (selected_admitted S G C advances available).2.1
  advances := advances
  strict_direction := by
    intro hi lo hhi hlo better same
    have notBetter := (selected_admitted S G C advances available).2.2 hi hhi
    apply notBetter
    change selected S G C advances = lo at same
    rw [same]
    exact better

theorem weak_program_unchanged (S : Selector Action)
    (G : D7Action.Goal Outcome) (C : PreChoice Action Outcome)
    (advances : Action → Action → Prop)
    (weak : PureWeakTarget G C) (only : CompletionOnly G C advances) :
    selected S G C advances = S.run C.represented :=
  weak_constraint_channel_inert weak only S.run

/-- Adapt the existing model without inventing a choice or asserting that its
state actually precedes selection. That temporal provenance remains separate. -/
def contextAt {State : Type s} (M : PurposeStructure.Model State Action Outcome)
    (x : State) : PreChoice Action Outcome where
  represented := M.present x
  predicted := M.predicts x

def goalAt {State : Type s} {M : PurposeStructure.Model State Action Outcome}
    (P : PurposeStructure.Purpose M) (x : State) : D7Action.Goal Outcome where
  target := P.target
  condition := P.condition x
  necessary := P.necessary x

/-- Explicit provenance contract tying the model's recorded selection to the
program. Not inferred merely because the record passes a post hoc test. -/
def Executes {State : Type s} {M : PurposeStructure.Model State Action Outcome}
    (P : PurposeStructure.Purpose M) (x : State) (S : Selector Action)
    (advances : Action → Action → Prop) : Prop :=
  ∀ m, M.selected x m ↔ m = selected S (goalAt P x) (contextAt M x) advances

theorem executed_program_governs {State : Type s}
    {M : PurposeStructure.Model State Action Outcome}
    (P : PurposeStructure.Purpose M) (x : State) (S : Selector Action)
    (advances : Action → Action → Prop)
    (available : ∃ m, Admits (goalAt P x) (contextAt M x) advances m)
    (executes : Executes P x S advances) : PurposeStructure.Governs P x := by
  apply (PurposeStructure.governance_iff_selected_preserve_condition P x).mpr
  intro m hm
  have same := (executes m).mp hm
  subst m
  exact (selected_admitted S (goalAt P x) (contextAt M x) advances available).2.1

/-- Constraint effect, deliberately not built into the definition of purpose. -/
def ExcludesSome (G : D7Action.Goal Outcome) (C : PreChoice Action Outcome)
    (advances : Action → Action → Prop) : Prop :=
  ∃ m, C.represented m ∧ ¬ Admits G C advances m

theorem weak_never_excludes (G : D7Action.Goal Outcome)
    (C : PreChoice Action Outcome) (advances : Action → Action → Prop)
    (weak : PureWeakTarget G C) (only : CompletionOnly G C advances) :
    ¬ ExcludesSome G C advances := weak_no_constraint_effect weak only

/-- Explicit countermodel: the old purpose interface admits an entirely
unrestrictive purpose across every state, even with a recorded selection. -/
def inertModel : PurposeStructure.Model Unit Bool Bool where
  present := fun _ _ => True
  predicts := fun _ m => m
  selected := fun _ m => m = false
  selected_present := fun _ _ _ => True.intro

def inertPurpose : PurposeStructure.Purpose inertModel where
  target := fun _ => True
  condition := fun _ _ => True
  necessary := fun _ _ _ => True.intro
  directs := fun _ _ => True
  evaluation := fun _ _ _ => Iff.rfl

theorem old_interface_allows_globally_inert_purpose :
    (∀ x, PurposeStructure.Governs inertPurpose x) ∧
    (∀ x, ¬ ExcludesSome (goalAt inertPurpose x)
      (contextAt inertModel x) noAdvance) := by
  constructor
  · intro x m hm
    trivial
  · intro x
    exact weak_never_excludes _ _ _ (fun _ _ => True.intro)
      (noAdvanceCompletionOnly _ _)

/-- Concrete total implementation witnesses that the program contract is
consistent. The fallback matters only when no allowed means exists. -/
noncomputable def boolSelector : Selector Bool := by
  classical
  exact {
    run := fun allowed => if allowed false then false else true
    sound := by
      intro allowed available
      by_cases h : allowed false
      · simp [h]
      · obtain ⟨m, hm⟩ := available
        cases m with
        | false => exact False.elim (h hm)
        | true => simpa [h] using hm
  }

theorem inert_program_selects_false (x : Unit) :
    selected boolSelector (goalAt inertPurpose x)
      (contextAt inertModel x) noAdvance = false := by
  rw [weak_program_unchanged boolSelector _ _ _
    (fun _ _ => True.intro) (noAdvanceCompletionOnly _ _)]
  simp [boolSelector, contextAt, inertModel]

theorem inert_model_executes_program (x : Unit) :
    Executes inertPurpose x boolSelector noAdvance := by
  intro m
  rw [inert_program_selects_false]
  exact Iff.rfl

end ATI.Reconstruction.PreChoiceMechanism
