import ATI.Interaction
import ATI.Magnitude

/-!
Paper I, L-IBM at the finite system-history level. The classification of
occurrences uses the event endpoints and the supplied proper-part relation.
The exhaustive-history condition is explicit: it is not a consequence of the
bare interaction frame. An event's physical weight is also supplied.
-/
namespace ATI.PaperI.SystemBoundary

open ATI.Interaction ATI.Magnitude

variable {System Event Value : Type}

/-- Two systems overlap if they coincide, one is part of the other, or they
    share a proper part. -/
def Overlap (F : Frame System Event) (a b : System) : Prop :=
  Interaction.Overlap F a b

def Internal (F : Frame System Event) (a : System) (e : Event) : Prop :=
  F.properPart (F.source e) a ∧ F.properPart (F.target e) a

def Boundary (F : Frame System Event) (a : System) (e : Event) : Prop :=
  (F.source e = a ∧ ¬ Overlap F a (F.target e)) ∨
  (F.target e = a ∧ ¬ Overlap F a (F.source e))

theorem relevant_event_is_internal_or_boundary
    (F : Frame System Event) (a : System) (e : Event)
    (h : InHistory F a e) : Internal F a e ∨ Boundary F a e := by
  rcases h with endpoint | internal
  · rcases endpoint with hs | ht
    · subst a
      exact Or.inr (Or.inl ⟨rfl, actual_endpoints_do_not_overlap F e⟩)
    · subst a
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      intro overlap
      exact actual_endpoints_do_not_overlap F e
        ((overlap_symmetric F (F.source e) (F.target e)).mpr overlap)
  · exact Or.inl internal

structure FiniteSystemHistory (System Event Value : Type) where
  frame : Frame System Event
  system : System
  events : List Event
  carrier : Carrier Value
  weight : Event → Value
  relevant : ∀ e, e ∈ events → InHistory frame system e

theorem history_event_is_internal_or_boundary
    (H : FiniteSystemHistory System Event Value) (e : Event)
    (he : e ∈ H.events) :
    Internal H.frame H.system e ∨ Boundary H.frame H.system e :=
  relevant_event_is_internal_or_boundary H.frame H.system e (H.relevant e he)

theorem internal_boundary_disjoint (H : FiniteSystemHistory System Event Value)
    (e : Event) (hi : Internal H.frame H.system e) :
    ¬ Boundary H.frame H.system e := by
  intro hb
  rcases hb with hb | hb
  · exact H.frame.properPart_irrefl H.system (hb.1 ▸ hi.1)
  · exact H.frame.properPart_irrefl H.system (hb.1 ▸ hi.2)

noncomputable def internalEvents (H : FiniteSystemHistory System Event Value) : List Event := by
  classical
  exact H.events.filter (fun e => decide (Internal H.frame H.system e))

noncomputable def boundaryEvents (H : FiniteSystemHistory System Event Value) : List Event := by
  classical
  exact H.events.filter (fun e => !decide (Internal H.frame H.system e))

theorem boundary_events_iff (H : FiniteSystemHistory System Event Value)
    (e : Event) : e ∈ boundaryEvents H ↔
      e ∈ H.events ∧ Boundary H.frame H.system e := by
  classical
  have hmem : e ∈ boundaryEvents H ↔
      e ∈ H.events ∧ ¬ Internal H.frame H.system e := by
    simp [boundaryEvents]
  rw [hmem]
  constructor
  · rintro ⟨he, hnot⟩
    rcases history_event_is_internal_or_boundary H e he with hi | hb
    · exact False.elim (hnot hi)
    · exact ⟨he, hb⟩
  · rintro ⟨he, hb⟩
    exact ⟨he, fun hi => internal_boundary_disjoint H e hi hb⟩

def magnitude (H : FiniteSystemHistory System Event Value) : Value :=
  total H.carrier H.weight H.events

noncomputable def internalMagnitude (H : FiniteSystemHistory System Event Value) : Value :=
  total H.carrier H.weight (internalEvents H)

noncomputable def boundaryMagnitude (H : FiniteSystemHistory System Event Value) : Value :=
  total H.carrier H.weight (boundaryEvents H)

theorem L_IBM (H : FiniteSystemHistory System Event Value) :
    magnitude H = H.carrier.add (internalMagnitude H) (boundaryMagnitude H) := by
  classical
  unfold magnitude internalMagnitude boundaryMagnitude internalEvents boundaryEvents
  rw [← total_append]
  exact (total_perm H.carrier H.weight
    (List.filter_append_perm (fun e => decide (Internal H.frame H.system e)) H.events)).symm

end ATI.PaperI.SystemBoundary
