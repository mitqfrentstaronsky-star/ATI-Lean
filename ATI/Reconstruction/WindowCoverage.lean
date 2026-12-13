import ATI.PaperI.FiniteMeasure

/-!
Author clarification, 2026-09-27: the realization window includes ALL actual
universe interactions between purpose generation and achievement, including
events causally unrelated to the agent or target. Necessity is constitutive
of this actual history, not counterfactual indispensability for the target.

`occursAt` supplies occurrence membership at history positions, and `window` supplies
the generation/achievement interval. Neither a physical global clock nor the
correctness of these interfaces is derived here. No causal filter is applied.
Root-window coverage is still an explicit premise to connect from D16/L-CC.
-/
namespace ATI.Reconstruction.WindowCoverage
universe u v w z

variable {Position : Type u} {Event : Type v} {Root : Type w} {V : Type z}

def During (occursAt : Position → Event → Prop) (window : Position → Prop) :
    PaperI.History.Record Event := fun e => ∃ t, window t ∧ occursAt t e

/-- Restriction to the common span is explicit; windows may extend beyond it. -/
def RootCovered (occursAt : Position → Event → Prop) (span : Position → Prop)
    (roots : Root → Prop) (window : Root → Position → Prop) :
    PaperI.History.Record Event :=
  fun e => ∃ p, roots p ∧ During occursAt (fun t => span t ∧ window p t) e

/-- Every actual event in the supplied window belongs, with no causal premise. -/
theorem event_in_window (occursAt : Position → Event → Prop) (window : Position → Prop)
    (t : Position) (e : Event) (inside : window t) (actual : occursAt t e) :
    During occursAt window e := ⟨t, inside, actual⟩

theorem root_covered_in_span (occursAt : Position → Event → Prop)
    (span : Position → Prop) (roots : Root → Prop) (window : Root → Position → Prop) :
    PaperI.History.Extends (RootCovered occursAt span roots window) (During occursAt span) := by
  rintro e ⟨_, _, t, ⟨hs, _⟩, he⟩
  exact ⟨t, hs, he⟩

/-- Temporal coverage lifts to every universe event in the span, not merely
agent-endpoint events or events upstream of a target. -/
theorem root_windows_cover_universe_events (occursAt : Position → Event → Prop)
    (span : Position → Prop) (roots : Root → Prop) (window : Root → Position → Prop)
    (cover : ∀ t, span t → ∃ p, roots p ∧ window p t) :
    PaperI.History.Same (During occursAt span) (RootCovered occursAt span roots window) := by
  intro e
  constructor
  · rintro ⟨t, hs, he⟩
    obtain ⟨p, hp, hw⟩ := cover t hs
    exact ⟨p, hp, t, ⟨hs, hw⟩, he⟩
  · exact root_covered_in_span occursAt span roots window e

/-- Actual root governance suffices once active roots are shown to be inside
their realization windows. Those two source connections are not assumed proved. -/
theorem governance_gives_window_cover
    (span : Position → Prop) (roots : Root → Prop)
    (active window : Root → Position → Prop)
    (governance : ∀ t, span t → ∃ p, roots p ∧ active p t)
    (active_within : ∀ p t, roots p → span t → active p t → window p t) :
    ∀ t, span t → ∃ p, roots p ∧ window p t := by
  intro t hs
  obtain ⟨p, hp, ha⟩ := governance t hs
  exact ⟨p, hp, active_within p t hp hs ha⟩

/-- Overlapping root windows count an occurrence once via the union record.
Finite enumeration is required only for this additive quantity statement. -/
theorem finite_covered_amount_eq_universe_amount
    (C : Magnitude.Carrier V) (weight : Event → V)
    (occursAt : Position → Event → Prop) (span : Position → Prop)
    (roots : Root → Prop) (window : Root → Position → Prop)
    (cover : ∀ t, span t → ∃ p, roots p ∧ window p t)
    (universeEvents : PaperI.FiniteMeasure.Enumeration (During occursAt span))
    (coveredEvents : PaperI.FiniteMeasure.Enumeration (RootCovered occursAt span roots window)) :
    PaperI.FiniteMeasure.amount C weight coveredEvents =
      PaperI.FiniteMeasure.amount C weight universeEvents :=
  PaperI.FiniteMeasure.same_history_same_amount C weight coveredEvents universeEvents
    (PaperI.History.same_symm (root_windows_cover_universe_events occursAt span roots window cover))

end ATI.Reconstruction.WindowCoverage
