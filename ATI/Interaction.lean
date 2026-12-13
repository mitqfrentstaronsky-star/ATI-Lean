import Init

/-!
A typed event-interface for Paper I's distinction between ontic membership and
relational existence. Event relata are distinct/non-nested BY TYPING CONDITIONS.
This does not derive those restrictions from unrestricted graph theory, and does
not identify non-nesting with the stronger absence of every possible overlap.
Physical differentiation (A2) and mereological grounding remain separate work.
-/
namespace ATI.Interaction
universe u v

structure Frame (System : Type u) (Event : Type v) where
  source : Event → System
  target : Event → System
  properPart : System → System → Prop
  properPart_irrefl : ∀ a, ¬ properPart a a
  composite : Event → System
  sourcePart : ∀ e, properPart (source e) (composite e)
  targetPart : ∀ e, properPart (target e) (composite e)
  distinct : ∀ e, source e ≠ target e
  noForwardNesting : ∀ e, ¬ properPart (source e) (target e)
  noBackwardNesting : ∀ e, ¬ properPart (target e) (source e)
  noCommonPart : ∀ e c,
    ¬ (properPart c (source e) ∧ properPart c (target e))

variable {System : Type u} {Event : Type v}

def Overlap (F : Frame System Event) (a b : System) : Prop :=
  a = b ∨ F.properPart a b ∨ F.properPart b a ∨
    ∃ c, F.properPart c a ∧ F.properPart c b

theorem overlap_symmetric (F : Frame System Event) (a b : System) :
    Overlap F a b ↔ Overlap F b a := by
  constructor <;> intro h
  · rcases h with h | h | h | ⟨c, hc, hc'⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr ⟨c, hc', hc⟩))
  · rcases h with h | h | h | ⟨c, hc, hc'⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr ⟨c, hc', hc⟩))

theorem actual_endpoints_do_not_overlap (F : Frame System Event) (e : Event) :
    ¬ Overlap F (F.source e) (F.target e) := by
  intro h
  rcases h with h | h | h | ⟨c, hc, hc'⟩
  · exact F.distinct e h
  · exact F.noForwardNesting e h
  · exact F.noBackwardNesting e h
  · exact F.noCommonPart e c ⟨hc, hc'⟩

def Interacts (F : Frame System Event) (a b : System) : Prop :=
  ∃ e, (F.source e = a ∧ F.target e = b) ∨ (F.source e = b ∧ F.target e = a)

/-- An event belongs to a whole either at its boundary or between two of its
    proper subsystems. Event denotes an actual interaction occurrence. -/
def InHistory (F : Frame System Event) (a : System) (e : Event) : Prop :=
  (F.source e = a ∨ F.target e = a) ∨
    (F.properPart (F.source e) a ∧ F.properPart (F.target e) a)

/-- The endpoint-only statement is useful for a boundary witness, but is not
    relational existence of a composite whole. -/
def HasEndpointInteraction (F : Frame System Event) (a : System) : Prop :=
  ∃ b, Interacts F a b

/-- Relational existence of a system at its own level includes interaction
    among its proper subsystems as well as interactions at its boundary. -/
def ExR (F : Frame System Event) (a : System) : Prop :=
  ∃ e, InHistory F a e

/-- Domain membership is the ontic presupposition; no interaction witness required. -/
def ExO (_a : System) : Prop := True

/-! Constructibility is a separate consistency judgment. A non-manifesting
    member of System need not be constructible merely because it is in the
    domain. Inconstructible candidates live outside System. -/

def ConstructiblePosit (System : Type u) := System → Prop
def InconstructibleCandidate (Candidate : Type u) := Candidate → Prop

structure ThreeLevelExistence (System : Type u) (Event : Type v)
    (Candidate : Type u) where
  frame : Frame System Event
  constructible : ConstructiblePosit System
  candidateConsistent : Candidate → Prop
  inconstructible : InconstructibleCandidate Candidate
  inconstructible_iff_inconsistent : ∀ c, inconstructible c ↔ ¬ candidateConsistent c

def OnticLevel {System : Type u} (_a : System) : Prop := True

def RelationalLevel {System : Type u} {Event : Type v}
    (F : Frame System Event) (a : System) : Prop := ExR F a

def ConstructibleLevel {System : Type u} {Event : Type v} {Candidate : Type u}
    (L : ThreeLevelExistence System Event Candidate)
    (a : System) : Prop := L.constructible a

def InconstructibleLevel {System : Type u} {Event : Type v} {Candidate : Type u}
    (L : ThreeLevelExistence System Event Candidate) (c : Candidate) : Prop :=
  L.inconstructible c

theorem relational_level_implies_ontic_level
    {System : Type u} {Event : Type v}
    (F : Frame System Event) (a : System)
    (_h : RelationalLevel F a) : OnticLevel a := by
  exact True.intro

theorem constructible_nonmanifesting_system_is_ontic
    {System : Type u} {Event : Type v} {Candidate : Type u}
    (L : ThreeLevelExistence System Event Candidate) (a : System)
    (hconstructible : ConstructibleLevel L a)
    (_hnonmanifest : ¬ RelationalLevel L.frame a) :
    OnticLevel a ∧ ConstructibleLevel L a :=
  ⟨True.intro, hconstructible⟩

theorem inconstructible_level_is_excluded
    {System : Type u} {Event : Type v} {Candidate : Type u}
    (L : ThreeLevelExistence System Event Candidate) (c : Candidate)
    (h : InconstructibleLevel L c) : ¬ L.candidateConsistent c :=
  (L.inconstructible_iff_inconsistent c).mp h

theorem interacts_symmetric (F : Frame System Event) (a b : System)
    (h : Interacts F a b) : Interacts F b a := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, h.elim Or.inr Or.inl⟩

theorem no_self_interaction (F : Frame System Event) (a : System) :
    ¬ Interacts F a a := by
  intro h
  obtain ⟨e, h⟩ := h
  cases h with
  | inl he => exact F.distinct e (he.1.trans he.2.symm)
  | inr he => exact F.distinct e (he.1.trans he.2.symm)

theorem nested_wholes_do_not_interact (F : Frame System Event) (a b : System)
    (hab : F.properPart a b) : ¬ Interacts F a b := by
  intro h
  obtain ⟨e, he⟩ := h
  cases he with
  | inl h =>
    apply F.noForwardNesting e
    rw [h.1, h.2]
    exact hab
  | inr h =>
    apply F.noBackwardNesting e
    rw [h.1, h.2]
    exact hab

theorem actual_event_has_relational_endpoint (F : Frame System Event) (e : Event) :
    ExR F (F.source e) ∧ ExR F (F.target e) := by
  exact ⟨⟨e, Or.inl (Or.inl rfl)⟩,
    ⟨e, Or.inl (Or.inr rfl)⟩⟩

theorem endpoint_interaction_implies_ExR (F : Frame System Event)
    (a : System) (h : HasEndpointInteraction F a) : ExR F a := by
  rcases h with ⟨b, e, he⟩
  rcases he with he | he
  · exact ⟨e, Or.inl (Or.inl he.1)⟩
  · exact ⟨e, Or.inl (Or.inr he.2)⟩

theorem internal_interaction_implies_ExR (F : Frame System Event)
    (whole : System) (e : Event)
    (sourcePart : F.properPart (F.source e) whole)
    (targetPart : F.properPart (F.target e) whole) : ExR F whole :=
  ⟨e, Or.inr ⟨sourcePart, targetPart⟩⟩

theorem event_composite_has_ExR (F : Frame System Event) (e : Event) :
    ExR F (F.composite e) :=
  internal_interaction_implies_ExR F (F.composite e) e
    (F.sourcePart e) (F.targetPart e)

theorem event_composite_contains_distinct_parts
    (F : Frame System Event) (e : Event) :
    F.source e ≠ F.composite e ∧ F.target e ≠ F.composite e := by
  constructor
  · intro equal
    exact F.properPart_irrefl (F.composite e) (equal ▸ F.sourcePart e)
  · intro equal
    exact F.properPart_irrefl (F.composite e) (equal ▸ F.targetPart e)

theorem relational_implies_ontic (F : Frame System Event) (a : System)
    (_h : ExR F a) : ExO a := True.intro

end ATI.Interaction
