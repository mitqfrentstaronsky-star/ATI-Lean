import ATI.Reconstruction.ContentConvergence

/-! Compatibility audit of the EXISTING universal direct-generation rule.
This is not a countermodel of ATI. It isolates a conflict between unrestricted
active-root generation, instantaneous satisfaction of the highest compliance
claim, faithful achievement-content representation, and the past-purpose law.
No physical or normative repair is silently chosen here. -/
namespace ATI.Reconstruction.IntegrationAudit
universe u v i j e
variable {State : Type u} {Goal : Type v} {Index : Type i}
variable {Point : Type j} {Event : Type e}

/-- Aligning the two history-position interfaces connects realization to pastness. -/
theorem realized_is_past
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event) (now : Index)
    (position : K.position (stateAt now) = now) (p : Goal)
    (realized : Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p (stateAt now)) :
    Lifecycle.Past A.history K.timeline K.generated p now := by
  obtain ⟨t, ⟨eligible, window⟩, occurred, target⟩ := realized
  have before : K.timeline.le t now := by
    change K.timeline.le t (K.position (stateAt now)) at occurred
    rwa [position] at occurred
  exact ⟨t, window.1, before, target⟩

/-- The universal rule cannot generate an ACTIVE root for a normative content
already satisfied at this state, when content faithfully describes achievement. -/
theorem satisfied_content_cannot_generate_active_root
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (laws : Lifecycle.Laws A K.timeline stateAt K.generated) (now : Index)
    (position : K.position (stateAt now) = now) (claim : Normative.Claim State)
    (satisfied : claim (stateAt now))
    (generated : ∃ p, A.root (stateAt now) p ∧ Normative.Equivalent
      (Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p) claim) : False := by
  obtain ⟨p, root, content⟩ := generated
  have realized := (content (stateAt now)).mpr satisfied
  have past := realized_is_past A stateAt horizon K now position p realized
  exact laws.achieved_is_past now p past (Facts.root_is_operative A _ _ root)

/-- Current O0 satisfies the highest compliance claim. Since that claim is a
constructor of Derives, the old universal active-generation rule generates an
already-achieved root. Hence no coherent integrated model satisfies these inputs. -/
theorem universal_generation_conflicts_with_lifecycle
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (laws : Lifecycle.Laws A K.timeline stateAt K.generated) (now : Index)
    (position : K.position (stateAt now) = now)
    (o0 : D16.RootConformance A (stateAt now))
    (generation : DirectGeneration.Rule A
      (fun p => Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p)
      (T19.Derives A (HistoricalClosure.achievementSpan K) stateAt horizon) (stateAt now)) : False := by
  exact satisfied_content_cannot_generate_active_root A stateAt horizon K laws now position
    (D16.RootConformance A) o0 (generation _ T19.Derives.highest)

end ATI.Reconstruction.IntegrationAudit
