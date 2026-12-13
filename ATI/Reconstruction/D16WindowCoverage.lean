import ATI.Reconstruction.HistoricalClosure
import ATI.Reconstruction.D16
import ATI.Reconstruction.WindowCoverage

namespace ATI.Reconstruction.D16WindowCoverage

universe u v i j e
variable {State : Type u} {Goal : Type v} {Index : Type i}
variable {Point : Type j} {Event : Type e}

theorem d16_time_coverage
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State)
    (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (laws : Lifecycle.Laws A K.timeline stateAt K.generated)
    (rootBearing : ∀ t, horizon t → ∃ p, A.root (stateAt t) p)
    (conformance : ∀ t, horizon t → D16.RootConformance A (stateAt t)) :
    ∀ t, horizon t → ∃ r : HistoricalClosure.Selected A stateAt horizon,
      Lifecycle.Window (K.resolved r) t := by
  intro t ht
  obtain ⟨p, hroot⟩ := rootBearing t ht
  have possible : Facts.Possible A p := conformance t ht p hroot
  let r : HistoricalClosure.Selected A stateAt horizon :=
    ⟨p, HistoricalRoots.held_later_possible_root_is_eligible A stateAt horizon
      t p ht hroot possible⟩
  refine ⟨r, ?_⟩
  exact Lifecycle.operative_within_resolution_window A K.timeline stateAt
    K.generated laws t p (Facts.root_is_operative A (stateAt t) p hroot)
    (K.resolved r)

/-- Actual universe events at horizon positions. -/
def HorizonEvents {A : Facts.Frame State Goal Index Point}
    {stateAt : Index → State} {horizon : Index → Prop}
    (K : HistoricalClosure.Context A stateAt horizon Event) :
    PaperI.History.Record Event :=
  fun ev => K.actualUniverseEvent ev ∧ horizon (K.eventPosition ev)

theorem d16_event_coverage
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State)
    (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (laws : Lifecycle.Laws A K.timeline stateAt K.generated)
    (rootBearing : ∀ t, horizon t → ∃ p, A.root (stateAt t) p)
    (conformance : ∀ t, horizon t → D16.RootConformance A (stateAt t))
    (ev : Event) (hev : HorizonEvents K ev) : FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) ev := by
  obtain ⟨hactual, hpos⟩ := hev
  obtain ⟨r, hw⟩ := d16_time_coverage A stateAt horizon K laws rootBearing
    conformance (K.eventPosition ev) hpos
  exact ⟨hactual, r, hw⟩

/-- Instantiate generic root-window coverage with the actual occurrence relation.
The union is restricted to the horizon, since a root window can extend beyond it. -/
theorem horizon_record_eq_covered
    {A : Facts.Frame State Goal Index Point} {stateAt : Index → State}
    {horizon : Index → Prop} (K : HistoricalClosure.Context A stateAt horizon Event)
    (laws : Lifecycle.Laws A K.timeline stateAt K.generated)
    (rootBearing : ∀ t, horizon t → ∃ p, A.root (stateAt t) p)
    (conformance : ∀ t, horizon t → D16.RootConformance A (stateAt t)) :
    PaperI.History.Same
      (WindowCoverage.During (fun t ev => K.actualUniverseEvent ev ∧ K.eventPosition ev = t) horizon)
      (WindowCoverage.RootCovered
        (fun t ev => K.actualUniverseEvent ev ∧ K.eventPosition ev = t) horizon
        (fun _ : HistoricalClosure.Selected A stateAt horizon => True)
        (fun r t => Lifecycle.Window (K.resolved r) t)) := by
  apply WindowCoverage.root_windows_cover_universe_events
  intro t ht
  obtain ⟨r, hw⟩ := d16_time_coverage A stateAt horizon K laws rootBearing conformance t ht
  exact ⟨r, True.intro, hw⟩

end ATI.Reconstruction.D16WindowCoverage
