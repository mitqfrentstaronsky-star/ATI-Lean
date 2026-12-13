import ATI.Reconstruction.FiniteClosureContent
import ATI.Reconstruction.Models

/-! Deterministic diagnostic of represented means. The current Paper II uses
D21–D24 conditional Qprior and derives the selection structure through
T19-FP-Prior. This module's `Optimal` is a numerical comparison predicate,
not a definition of D7 or D26. It does not follow from retrospective window
completion alone.
-/
namespace ATI.Reconstruction.ProspectiveChoice
universe a

structure Frame (Action : Type a) where
  available : Action → Prop
  /-- Known total M at the same horizon, with action-dependent costs included. -/
  amount : Action → Nat

def Optimal {Action : Type a} (F : Frame Action) (chosen : Action) : Prop :=
  F.available chosen ∧ ∀ alternative, F.available alternative → F.amount alternative ≤ F.amount chosen

/-- Normatively excluded as a means under the explicit maximization rule.
This is not TargetHistory.Impossible and does not assert physical infeasibility. -/
def NormativelyExcluded {Action : Type a} (F : Frame Action) (chosen : Action) : Prop :=
  F.available chosen ∧ ¬ Optimal F chosen

theorem better_available_excludes {Action : Type a} (F : Frame Action) (chosen better : Action)
    (available : F.available chosen) (alternative : F.available better)
    (strict : F.amount chosen < F.amount better) : NormativelyExcluded F chosen := by
  refine ⟨available, ?_⟩
  intro optimal
  have bound := optimal.2 better alternative
  omega

inductive Path where | nine | six deriving DecidableEq

def decision : Frame Path where
  available := fun _ => True
  amount := fun p => match p with | .nine => 9 | .six => 6

/-- Factual classification is indexed by which path was actually selected. -/
def actualHistory (selected : Path) : TargetHistory.Frame Unit Path Path where
  actual := fun _ => selected
  target := id

theorem selected_path_succeeds (selected : Path) :
    TargetHistory.Possible (actualHistory selected) selected := ⟨(), rfl⟩

theorem unselected_path_is_factually_impossible (selected other : Path) (different : selected ≠ other) :
    TargetHistory.Impossible (actualHistory selected) other := fun _ => different

theorem nine_is_unique_optimal (selected : Path) : Optimal decision selected ↔ selected = .nine := by
  cases selected with
  | nine =>
    constructor
    · intro _; rfl
    · intro _
      refine ⟨True.intro, ?_⟩
      intro alternative _
      cases alternative <;> decide
  | six =>
    constructor
    · intro optimal
      have bad := optimal.2 .nine True.intro
      change 9 ≤ 6 at bad
      omega
    · intro bad; cases bad

theorem six_is_normatively_excluded : NormativelyExcluded decision .six :=
  better_available_excludes decision .six .nine True.intro True.intro (by decide)

/-- Even a successful self-fulfilling choice can violate the prior norm. Choosing
6 does not retroactively remove 9 from the PRE-choice admissible means set. -/
theorem successful_six_remains_normatively_excluded :
    TargetHistory.Possible (actualHistory .six) .six ∧
    TargetHistory.Impossible (actualHistory .six) .nine ∧
    NormativelyExcluded decision .six :=
  ⟨selected_path_succeeds .six,
    unselected_path_is_factually_impossible .six .nine (by decide), six_is_normatively_excluded⟩

/-- A one-event completed history for either selected branch, with weight equal
to that branch's stated physical total. Both branches satisfy the old numeric
completion predicate, showing why that predicate alone is not a choice rule. -/
def completedFrame : FiniteClosureContent.Frame Unit Unit Unit Unit Unit where
  timeline := {
    le := fun _ _ => True
    refl := fun _ => True.intro
    trans := fun _ _ => True.intro
    total := fun _ _ => Or.inl True.intro
  }
  history := { actual := id, target := id }
  generated := id
  resolved := fun _ => {
    endpoint := ()
    after_generation := True.intro
    target_at_end := rfl
    first := fun _ _ _ => True.intro
  }
  position := id
  actualUniverseEvent := fun _ => True
  eventPosition := id
  endpointEvent := id
  endpoint_actual := fun _ => True.intro
  endpoint_position := fun _ => rfl

def completedEvents : PaperI.FiniteMeasure.Enumeration
    (FiniteClosureContent.UniverseWindow completedFrame) where
  events := [()]
  nodup := by decide
  represents := by
    intro e
    constructor
    · intro _; exact ⟨True.intro, (), True.intro, True.intro⟩
    · intro _; cases e; simp

theorem both_branches_complete_their_own_actual_window (selected : Path) :
    FiniteClosureContent.FullAmountReached completedFrame Models.natCarrier
      (fun _ => decision.amount selected) completedEvents () := by
  apply (FiniteClosureContent.all_achieved_iff_full_amount completedFrame Models.natCarrier
    (fun _ => decision.amount selected) completedEvents ?_ ()).mp
  · intro r
    exact ⟨(), ⟨True.intro, True.intro⟩, True.intro, rfl⟩
  · intro _ _
    cases selected <;> simp [decision, Models.natCarrier]

end ATI.Reconstruction.ProspectiveChoice
