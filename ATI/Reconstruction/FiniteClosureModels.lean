import ATI.Reconstruction.FiniteClosureContent
import ATI.Reconstruction.Models

/-! Finite nonempty regression fixture, not a physical model of complete ATI. -/
namespace ATI.Reconstruction.FiniteClosureModels
open FiniteClosureContent

inductive Event where
  | remote | first | last
  deriving DecidableEq

def endpoint (r : Bool) : Nat := if r then 3 else 2

def frame : Frame Nat Bool Nat Nat Event where
  timeline := { le := Nat.le, refl := Nat.le_refl, trans := Nat.le_trans, total := Nat.le_total }
  history := { actual := id, target := endpoint }
  generated := fun r => if r then 1 else 0
  resolved := fun r => {
    endpoint := endpoint r
    after_generation := by cases r <;> simp [endpoint]
    target_at_end := rfl
    first := by intro t _ ht; exact Nat.le_of_eq ht.symm
  }
  position := id
  actualUniverseEvent := fun _ => True
  eventPosition := fun e => match e with
    | .remote => 1
    | .first => 2
    | .last => 3
  endpointEvent := fun r => if r then .last else .first
  endpoint_actual := fun _ => True.intro
  endpoint_position := by intro r; cases r <;> rfl

theorem all_events_in_selected_window (e : Event) : UniverseWindow frame e := by
  refine ⟨True.intro, ?_⟩
  cases e with
  | remote => exact ⟨false, by simp [Lifecycle.Window, frame, endpoint]⟩
  | first => exact ⟨false, by simp [Lifecycle.Window, frame, endpoint]⟩
  | last => exact ⟨true, by simp [Lifecycle.Window, frame, endpoint]⟩

def events : PaperI.FiniteMeasure.Enumeration (UniverseWindow frame) where
  events := [.remote, .first, .last]
  nodup := by decide
  represents := by
    intro e
    constructor
    · intro _; exact all_events_in_selected_window e
    · intro _; cases e <;> simp

def norms : Normative.Layer Nat where
  ought := fun _ claim => claim 3

theorem roots_required (x : Nat) (r : Bool) :
    norms.ought x (Achievement.Realized frame.history (achievementSpan frame) r) := by
  apply (achieved_iff_endpoint_reached frame 3 r).mpr
  cases r <;> simp [frame, endpoint]

theorem partial_window_has_smaller_amount :
    Magnitude.total Models.natCarrier (fun _ : Event => 1)
      (events.events.filter (present frame 2)) = 2 ∧
    PaperI.FiniteMeasure.amount Models.natCarrier (fun _ : Event => 1) events = 3 := by
  simp [events, present, frame, endpoint, Magnitude.total, Models.natCarrier,
    PaperI.FiniteMeasure.amount]

theorem numeric_obligation_does_not_assert_present_completion :
    norms.ought 2 (FullAmountReached frame Models.natCarrier (fun _ => 1) events) ∧
    ¬ FullAmountReached frame Models.natCarrier (fun _ => 1) events 2 := by
  constructor
  · exact finite_root_obligations_require_full_amount frame norms
      (fun _ _ _ hp hq => ⟨hp, hq⟩) 2 (roots_required 2)
      [false, true] (by intro h; cases h) (by intro r; cases r <;> simp)
      Models.natCarrier (fun _ => 1) events (fun _ _ => by change 0 < 1; decide)
  · intro complete
    change Magnitude.total Models.natCarrier (fun _ : Event => 1)
      (events.events.filter (present frame 2)) =
      PaperI.FiniteMeasure.amount Models.natCarrier (fun _ : Event => 1) events at complete
    rw [partial_window_has_smaller_amount.1, partial_window_has_smaller_amount.2] at complete
    cases complete

end ATI.Reconstruction.FiniteClosureModels
