import ATI.Interaction

/-!
Theorem 0.2 in a finite complete actual-event model. All physical state
transitions in this model are read from the actual event sequence. Removing a
candidate removes only occurrences relevant to it. If the candidate has no
internal or boundary interaction occurrence, the entire transition history
is unchanged. This is an explicit event-determination model of A2, not a
claim about arbitrary state histories supplied independently of events.
-/
namespace ATI.PaperI.NullEquivalence

open ATI.Interaction

variable {System Event State : Type}

structure CompleteEventWorld (System Event State : Type) where
  frame : Frame System Event
  events : List Event
  nodup : events.Nodup
  complete : ∀ e, e ∈ events
  before : Event → System → State
  after : Event → System → State
  differentiates : ∀ e, e ∈ events → ∀ a,
    InHistory frame a e → before e a ≠ after e a

noncomputable def localEvents (W : CompleteEventWorld System Event State)
    (a : System) : List Event := by
  classical
  exact W.events.filter (fun e => decide (InHistory W.frame a e))

noncomputable def eventsWithout (W : CompleteEventWorld System Event State)
    (x : System) : List Event := by
  classical
  exact W.events.filter (fun e => decide (¬ InHistory W.frame x e))

noncomputable def transitions (W : CompleteEventWorld System Event State)
    (a : System) : List (State × State) :=
  (localEvents W a).map (fun e => (W.before e a, W.after e a))

noncomputable def transitionsWithout (W : CompleteEventWorld System Event State)
    (x a : System) : List (State × State) := by
  classical
  exact ((eventsWithout W x).filter
    (fun e => decide (InHistory W.frame a e))).map
      (fun e => (W.before e a, W.after e a))

def PhysicallyIndistinguishable (W : CompleteEventWorld System Event State)
    (x : System) : Prop :=
  ∀ a, transitions W a = transitionsWithout W x a

theorem no_ExR_has_no_relevant_event
    (W : CompleteEventWorld System Event State) (x : System)
    (noExR : ¬ ExR W.frame x) (e : Event) :
    ¬ InHistory W.frame x e := by
  intro relevant
  exact noExR ⟨e, relevant⟩

theorem no_ExR_removes_no_events
    (W : CompleteEventWorld System Event State) (x : System)
    (noExR : ¬ ExR W.frame x) : eventsWithout W x = W.events := by
  classical
  unfold eventsWithout
  apply List.filter_eq_self.mpr
  intro e _
  exact decide_eq_true (no_ExR_has_no_relevant_event W x noExR e)

/-- Constructibility is a logical admissibility condition; the state-history
    equality follows from the complete event determination and no-ExR facts. -/
theorem theorem_0_2
    (W : CompleteEventWorld System Event State)
    (constructible : System → Prop) (x : System)
    (_allowed : constructible x) (noExR : ¬ ExR W.frame x) :
    PhysicallyIndistinguishable W x := by
  intro a
  unfold transitions transitionsWithout localEvents
  rw [no_ExR_removes_no_events W x noExR]

end ATI.PaperI.NullEquivalence
