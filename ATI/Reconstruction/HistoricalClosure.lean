import ATI.Reconstruction.FiniteClosureContent

/-!
Assembly of the proven finite M-content bridge with the
historical possible-root scope. No P* adoption theorem is claimed here.
The physical endpoint-event interface and successful resolution witnesses remain
explicit; infinite families/history and the full SE-open interpretation remain open.
-/
namespace ATI.Reconstruction.HistoricalClosure
universe u v i j e m

variable {State : Type u} {Goal : Type v} {Index : Type i}
variable {Point : Type j} {Event : Type e} {V : Type m}

abbrev Selected (A : Facts.Frame State Goal Index Point) (stateAt : Index → State)
    (horizon : Index → Prop) := {p // HistoricalRoots.Eligible A stateAt horizon p}

structure Context (A : Facts.Frame State Goal Index Point) (stateAt : Index → State)
    (horizon : Index → Prop) (Event : Type e) where
  timeline : Lifecycle.Timeline Index
  generated : Goal → Index
  birth_scope : ∀ p t, A.afterGeneration p t ↔ timeline.le (generated p) t
  resolved : ∀ r : Selected A stateAt horizon,
    Lifecycle.Resolution A.history timeline generated r.val
  position : State → Index
  /-- The events counted: the actual events on A's forward causal cone (Cor 1.4.2,
  L-IPT), not only A's own interactions. In a connected system this is the
  reachable part of U, so the full amount is M(U) on the relevant window.
  Counting events outside the cone would overcount: they belong to no purpose's
  realization history. -/
  actualUniverseEvent : Event → Prop
  eventPosition : Event → Index
  endpointEvent : Selected A stateAt horizon → Event
  endpoint_actual : ∀ r, actualUniverseEvent (endpointEvent r)
  endpoint_position : ∀ r, eventPosition (endpointEvent r) = (resolved r).endpoint

variable {A : Facts.Frame State Goal Index Point} {stateAt : Index → State}
variable {horizon : Index → Prop}

def closureFrame (K : Context A stateAt horizon Event) :
    FiniteClosureContent.Frame State (Selected A stateAt horizon) Index Point Event where
  timeline := K.timeline
  history := { actual := A.history.actual, target := fun r => A.history.target r.val }
  generated := fun r => K.generated r.val
  resolved := fun r => {
    endpoint := (K.resolved r).endpoint
    after_generation := (K.resolved r).after_generation
    target_at_end := (K.resolved r).target_at_end
    first := (K.resolved r).first
  }
  position := K.position
  actualUniverseEvent := K.actualUniverseEvent
  eventPosition := K.eventPosition
  endpointEvent := K.endpointEvent
  endpoint_actual := K.endpoint_actual
  endpoint_position := K.endpoint_position

/-- Non-selected purposes supply no successful window to this closure.
Selection is factual/retrospective, not a procedure executed by the agent. -/
def achievementSpan (K : Context A stateAt horizon Event) : Achievement.Span State Goal Index where
  within := fun p t => ∃ h : HistoricalRoots.Eligible A stateAt horizon p,
    Lifecycle.Window (K.resolved ⟨p, h⟩) t
  occurred := fun x t => K.timeline.le t (K.position x)

theorem selected_achievement_equivalent (K : Context A stateAt horizon Event)
    (r : Selected A stateAt horizon) (x : State) :
    Achievement.Realized A.history (achievementSpan K) r.val x ↔
      Achievement.Realized (closureFrame K).history
        (FiniteClosureContent.achievementSpan (closureFrame K)) r x := by
  constructor
  · rintro ⟨t, ⟨_, hw⟩, seen, target⟩
    exact ⟨t, hw, seen, target⟩
  · rintro ⟨t, hw, seen, target⟩
    exact ⟨t, ⟨r.property, hw⟩, seen, target⟩

/-- Finite historical norm -> actual numeric closure-content obligation.
No equivalence with M is an input: that equivalence was proved from event
positivity, completed windows and their endpoint events. -/
theorem finite_historical_norm_requires_universe_closure
    (K : Context A stateAt horizon Event) (N : Normative.Layer State)
    (closed : Normative.ConjunctionClosed N) (x : State)
    (norm : HistoricalRoots.EachRequired A N (achievementSpan K) stateAt horizon x)
    (roots : List (Selected A stateAt horizon)) (nonempty : roots ≠ [])
    (complete : ∀ r, r ∈ roots) (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration (FiniteClosureContent.UniverseWindow (closureFrame K)))
    (positive : ∀ event, FiniteClosureContent.UniverseWindow (closureFrame K) event →
      C.lt C.zero (weight event)) :
    N.ought x (FiniteClosureContent.FullAmountReached (closureFrame K) C weight events) := by
  apply FiniteClosureContent.finite_root_obligations_require_full_amount
    (closureFrame K) N closed x _ roots nonempty complete C weight events positive
  intro r
  exact (Normative.ought_equivalent N x _ _ (selected_achievement_equivalent K r)).mp
    (norm r.val r.property)

end ATI.Reconstruction.HistoricalClosure
