import ATI.Reconstruction.PurposeT19
import ATI.Reconstruction.GoalProgress

/-! The numeric T19 target has a conditional fixed-window representation.
Its recorded progress can be compared across currently represented outcomes
only when those outcomes are calibrated to this SAME window. This is not a
general result that every T19 purpose orders alternative physical futures. -/
namespace ATI.Reconstruction.PurposeT19Argmax
open PurposeStructure GoalProgress

universe s p i j e v t
variable {State : Type s} {Root : Type p} {Index : Type i}
variable {Point : Type j} {Event : Type e} {Value : Type v} {Token : Type t}
variable {A : Facts.Frame State Root Index Point} {stateAt : Index → State}
variable {horizon : Index → Prop} {M : Model State Token State}

/- The canonical representation is constructed from the actual T19 window.
Its magnitude is the amount of that fixed window present at an outcome's
position. Equating it with an independently supplied prospective total remains
a separate physical/semantic calibration obligation. -/
variable (K : HistoricalClosure.Context A stateAt horizon Event)
variable (M : Model State Token State) (meaning : PurposeT19.RootMeaning K M)
variable (C : Magnitude.Carrier Value) (weight : Event → Value)
variable (events : PaperI.FiniteMeasure.Enumeration
  (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
variable (positive : ∀ event,
  FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
    C.lt C.zero (weight event))

noncomputable def fromNumeric : Representation (Event := Event)
    (PurposeT19.numericPurpose K M meaning C weight events positive).target C where
  required := FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)
  events := events
  done := FiniteClosureContent.present (HistoricalClosure.closureFrame K)
  weight := weight
  positive := positive
  target_complete := fun outcome =>
    (FiniteClosureContent.all_achieved_iff_full_amount
      (HistoricalClosure.closureFrame K) C weight events positive outcome).symm.trans
    (FiniteClosureContent.all_achieved_iff_window_present
      (HistoricalClosure.closureFrame K) outcome)
  magnitude := fun outcome => Magnitude.total C weight
    (events.events.filter (FiniteClosureContent.present (HistoricalClosure.closureFrame K) outcome))
  counts_progress := fun _ => rfl

theorem numeric_representation_uses_t19_window :
    (fromNumeric K M meaning C weight events positive).required =
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) := rfl

theorem numeric_target_iff_argmax (x : State) (chosen : Token)
    (reachable : TerminalDecision.Achievable
      (PurposeT19.numericPurpose K M meaning C weight events positive) x) :
    (PurposeT19.numericPurpose K M meaning C weight events positive).target
      (M.predicts x chosen) ↔
    MaximalRepresented (fromNumeric K M meaning C weight events positive)
      M x chosen :=
  target_iff_maximal_represented
    (fromNumeric K M meaning C weight events positive) M x reachable chosen

theorem numeric_terminal_choice_is_argmax (x : State)
    (rule : TerminalDecision.Rule
      (PurposeT19.numericPurpose K M meaning C weight events positive) x)
    (governs : Governs
      (PurposeT19.numericPurpose K M meaning C weight events positive) x)
    (reachable : TerminalDecision.Achievable
      (PurposeT19.numericPurpose K M meaning C weight events positive) x)
    (chosen : Token) (selected : M.selected x chosen) :
    MaximalRepresented (fromNumeric K M meaning C weight events positive)
      M x chosen :=
  terminal_goal_direction_yields_maximality M
    (PurposeT19.numericPurpose K M meaning C weight events positive)
    (fromNumeric K M meaning C weight events positive) x rule governs reachable chosen selected

/-- Transport to a separately specified comparison quantity requires calibration
on every represented candidate, not only on the eventual selected outcome. -/
theorem numeric_target_iff_calibrated_argmax
    (comparison : State → Value) (x : State) (chosen : Token)
    (present : M.present x chosen)
    (calibrated : ∀ token, M.present x token → comparison (M.predicts x token) =
      (fromNumeric K M meaning C weight events positive).magnitude
        (M.predicts x token))
    (reachable : TerminalDecision.Achievable
      (PurposeT19.numericPurpose K M meaning C weight events positive) x) :
    (PurposeT19.numericPurpose K M meaning C weight events positive).target
      (M.predicts x chosen) ↔
    (∀ other, M.present x other →
      ¬ C.lt (comparison (M.predicts x chosen)) (comparison (M.predicts x other))) := by
  rw [numeric_target_iff_argmax K M meaning C weight events positive x chosen reachable]
  unfold MaximalRepresented
  constructor
  · intro maximal other hp
    rw [calibrated chosen present, calibrated other hp]
    exact maximal other hp
  · intro maximal other hp
    have h := maximal other hp
    rw [calibrated chosen present, calibrated other hp] at h
    exact h

end ATI.Reconstruction.PurposeT19Argmax
