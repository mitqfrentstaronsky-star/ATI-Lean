import ATI.Reconstruction.IntegrationAudit
import ATI.Reconstruction.Models

/-! A nonempty finite-window witness for the common history/lifecycle/O0 core.
It intentionally does NOT claim to instantiate the incompatible old universal
active-generation rule. State changes occur at 0/1; the target is achieved at 1,
after which the token is past and the agent leaves the purpose-bearing class. -/
namespace ATI.Reconstruction.LifecycleModel

def timeline : Lifecycle.Timeline Nat where
  le := Nat.le
  refl := Nat.le_refl
  trans := Nat.le_trans
  total := Nat.le_total

def agent : Facts.Frame Nat Unit Nat Nat where
  operative := fun t _ => t = 0
  root := fun t _ => t = 0
  independent := fun _ _ => True
  faithful := fun t _ => t = 0
  incompatible := fun _ _ _ => False
  history := { actual := fun t => min t 1, target := fun _ => 1 }
  afterGeneration := fun _ t => 0 ≤ t
  root_iff := fun _ _ => ⟨fun h => ⟨h, True.intro⟩, fun h => h.1⟩
  purpose_requires_fidelity := fun _ _ h => h
  conflict_excludes_joint_fidelity := fun _ _ _ h => h.elim

def horizon (t : Nat) : Prop := t = 0

theorem possible (p : Unit) : Facts.Possible agent p := ⟨1, Nat.zero_le _, rfl⟩

theorem conforms (t : Nat) : D16.RootConformance agent t := fun p _ => possible p

def laws : Lifecycle.Laws agent timeline id (fun _ => 0) where
  operative_started := fun _ _ _ => Nat.zero_le _
  achieved_is_past := by
    intro now p past active
    obtain ⟨t, _, before, target⟩ := past
    change t ≤ now at before
    change min t 1 = 1 at target
    change now = 0 at active
    omega

def context : HistoricalClosure.Context agent id horizon Bool where
  timeline := timeline
  generated := fun _ => 0
  birth_scope := fun _ _ => Iff.rfl
  resolved := fun _ => {
    endpoint := 1
    after_generation := Nat.zero_le _
    target_at_end := rfl
    first := by
      intro t _ target
      change min t 1 = 1 at target
      change 1 ≤ t
      omega
  }
  position := id
  actualUniverseEvent := fun _ => True
  eventPosition := fun e => if e then 1 else 0
  endpointEvent := fun _ => true
  endpoint_actual := fun _ => True.intro
  endpoint_position := fun _ => rfl

theorem eligible : HistoricalRoots.Eligible agent id horizon () :=
  ⟨⟨0, rfl, rfl⟩, possible ()⟩

def roots : List (HistoricalClosure.Selected agent id horizon) := [⟨(), eligible⟩]

theorem roots_complete (r : HistoricalClosure.Selected agent id horizon) : r ∈ roots := by
  have same : r = ⟨(), eligible⟩ := Subtype.ext (by cases r.val; rfl)
  simp [roots, same]

theorem event_in_window (e : Bool) :
    FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame context) e := by
  refine ⟨True.intro, ⟨(), eligible⟩, ?_⟩
  change 0 ≤ (if e then 1 else 0) ∧ (if e then 1 else 0) ≤ 1
  cases e <;> decide

def events : PaperI.FiniteMeasure.Enumeration
    (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame context)) where
  events := [false, true]
  nodup := by decide
  represents := by
    intro e
    constructor
    · intro _; exact event_in_window e
    · intro _; cases e <;> simp

theorem active_then_past : agent.root 0 () ∧ ¬ agent.operative 1 () :=
  ⟨rfl, Nat.noConfusion⟩

theorem generated_numeric_norm :
    T19.Derives agent (HistoricalClosure.achievementSpan context) id horizon
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame context)
        Models.natCarrier (fun _ => 1) events) := by
  exact T19.derive_universe_closure agent id horizon context 0 roots
    (by intro h; cases h) roots_complete Models.natCarrier (fun _ => 1) events
    (fun _ _ => by change 0 < 1; decide)

/-- Other core interfaces have a concrete witness; the old generation interface
fails when all of them are combined, even at the initial purpose-bearing state. -/
theorem old_generation_fails_in_nonempty_core :
    ¬ DirectGeneration.Rule agent
      (fun p => Achievement.Realized agent.history (HistoricalClosure.achievementSpan context) p)
      (T19.Derives agent (HistoricalClosure.achievementSpan context) id horizon) 0 := by
  intro generation
  exact IntegrationAudit.universal_generation_conflicts_with_lifecycle agent id horizon context
    laws 0 rfl (conforms 0) generation

end ATI.Reconstruction.LifecycleModel
