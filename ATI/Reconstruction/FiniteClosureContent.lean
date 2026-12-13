import ATI.Reconstruction.HistoricalRoots

/-!
Finite closure-content bridge for the AUTHOR-SELECTED possible-root family,
including later-held roots. W is the union of its generation/achievement windows,
and includes all actual universe events in that union, without a causal filter.

The equivalence between joint achievement and the full M(U)-window total is
proved below, not supplied as a bridge field. Physical history interfaces remain
explicit: resolved targets, actual universe occurrences/positions, and an actual
event at each achievement endpoint. The latter is needed for the reverse direction.
No claim of a complete, infinite-history, or fully physically realized T19 is made.
-/
namespace ATI.Reconstruction.FiniteClosureContent
universe u v i j e m

variable {State : Type u} {Root : Type v} {Index : Type i}
variable {Point : Type j} {Event : Type e} {V : Type m}

structure Frame (State : Type u) (Root : Type v) (Index : Type i)
    (Point : Type j) (Event : Type e) where
  timeline : Lifecycle.Timeline Index
  history : TargetHistory.Frame Index Point Root
  generated : Root → Index
  resolved : ∀ r, Lifecycle.Resolution history timeline generated r
  position : State → Index
  /-- The events counted: the actual events on A's forward causal cone (Cor 1.4.2,
  L-IPT), not only A's own interactions. In a connected system this is the
  reachable part of U, so the full amount is M(U) on the relevant window.
  Counting events outside the cone would overcount: they belong to no purpose's
  realization history. -/
  actualUniverseEvent : Event → Prop
  eventPosition : Event → Index
  endpointEvent : Root → Event
  endpoint_actual : ∀ r, actualUniverseEvent (endpointEvent r)
  endpoint_position : ∀ r, eventPosition (endpointEvent r) = (resolved r).endpoint

def achievementSpan (F : Frame State Root Index Point Event) : Achievement.Span State Root Index where
  within := fun r t => Lifecycle.Window (F.resolved r) t
  occurred := fun x t => F.timeline.le t (F.position x)

def AllAchieved (F : Frame State Root Index Point Event) : Normative.Claim State :=
  fun x => ∀ r, Achievement.Realized F.history (achievementSpan F) r x

def UniverseWindow (F : Frame State Root Index Point Event) : PaperI.History.Record Event :=
  fun event => F.actualUniverseEvent event ∧
    ∃ r, Lifecycle.Window (F.resolved r) (F.eventPosition event)

noncomputable def present (F : Frame State Root Index Point Event) (x : State) (event : Event) : Bool := by
  classical
  exact decide (F.timeline.le (F.eventPosition event) (F.position x))

theorem present_iff (F : Frame State Root Index Point Event) (x : State) (event : Event) :
    present F x event = true ↔ F.timeline.le (F.eventPosition event) (F.position x) := by
  classical
  simp [present]

theorem achieved_iff_endpoint_reached (F : Frame State Root Index Point Event)
    (x : State) (r : Root) :
    Achievement.Realized F.history (achievementSpan F) r x ↔
      F.timeline.le (F.resolved r).endpoint (F.position x) := by
  constructor
  · rintro ⟨t, hw, seen, target⟩
    exact F.timeline.trans ((F.resolved r).first t hw.1 target) seen
  · intro reached
    exact ⟨(F.resolved r).endpoint,
      ⟨(F.resolved r).after_generation, F.timeline.refl _⟩,
      reached, (F.resolved r).target_at_end⟩

theorem all_achieved_iff_window_present (F : Frame State Root Index Point Event) (x : State) :
    AllAchieved F x ↔ ∀ event, UniverseWindow F event → present F x event = true := by
  constructor
  · intro achieved event member
    obtain ⟨r, _, beforeEnd⟩ := member.2
    exact (present_iff F x event).mpr
      (F.timeline.trans beforeEnd ((achieved_iff_endpoint_reached F x r).mp (achieved r)))
  · intro allPresent r
    apply (achieved_iff_endpoint_reached F x r).mpr
    have member : UniverseWindow F (F.endpointEvent r) := by
      refine ⟨F.endpoint_actual r, r, ?_⟩
      rw [F.endpoint_position]
      exact ⟨(F.resolved r).after_generation, F.timeline.refl _⟩
    have reached := (present_iff F x (F.endpointEvent r)).mp (allPresent _ member)
    rwa [F.endpoint_position] at reached

def FullAmountReached (F : Frame State Root Index Point Event) (C : Magnitude.Carrier V)
    (weight : Event → V) (events : PaperI.FiniteMeasure.Enumeration (UniverseWindow F)) :
    Normative.Claim State :=
  fun x => Magnitude.total C weight (events.events.filter (present F x)) =
    PaperI.FiniteMeasure.amount C weight events

/-- The actual numeric-content bridge: completeness iff the full finite total.
Strict positivity rules out missing positive events at an equal total. -/
theorem all_achieved_iff_full_amount (F : Frame State Root Index Point Event)
    (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration (UniverseWindow F))
    (positive : ∀ event, UniverseWindow F event → C.lt C.zero (weight event))
    (x : State) : AllAchieved F x ↔ FullAmountReached F C weight events x := by
  rw [all_achieved_iff_window_present]
  change (∀ event, UniverseWindow F event → present F x event = true) ↔
    Magnitude.total C weight (events.events.filter (present F x)) =
      Magnitude.total C weight events.events
  rw [PaperI.FiniteMeasure.filtered_total_eq_iff_all_events_present C weight _ _
    (fun event he => positive event ((events.represents event).mp he))]
  constructor
  · intro h event he
    exact h event ((events.represents event).mp he)
  · intro h event he
    exact h event ((events.represents event).mpr he)

/-- A finite normative M-content conclusion, NOT a factual success assertion.
The listed domain must be the selected possible-root family; completeness and
finite enumeration are premises, not conclusions about arbitrary histories. -/
theorem finite_root_obligations_require_full_amount
    (F : Frame State Root Index Point Event) (N : Normative.Layer State)
    (closed : Normative.ConjunctionClosed N) (x : State)
    (required : ∀ r, N.ought x (Achievement.Realized F.history (achievementSpan F) r))
    (roots : List Root) (nonempty : roots ≠ []) (complete : ∀ r, r ∈ roots)
    (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration (UniverseWindow F))
    (positive : ∀ event, UniverseWindow F event → C.lt C.zero (weight event)) :
    N.ought x (FullAmountReached F C weight events) := by
  have finiteNorm := Achievement.finite_joint_of_individual_obligations F.history N closed
    (achievementSpan F) x roots nonempty (fun r _ => required r)
  have joint : N.ought x (AllAchieved F) :=
    (Normative.ought_equivalent N x _ _ (by
      intro y
      constructor
      · intro h r
        exact h r (complete r)
      · intro h r _
        exact h r)).mp finiteNorm
  exact (Normative.ought_equivalent N x _ _
    (all_achieved_iff_full_amount F C weight events positive)).mp joint

end ATI.Reconstruction.FiniteClosureContent
