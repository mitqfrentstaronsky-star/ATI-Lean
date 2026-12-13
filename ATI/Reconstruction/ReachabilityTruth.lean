import ATI.Reconstruction.DecisionTimePossibility

/-! Fact truth, model truth, and purpose/path separation.

`factAchieved` concerns the one actual history.  `modelAssessment` concerns
what a finite subject represents at a decision point; it may be unresolved or
wrong.  Neither is silently substituted for the other.  A root purpose may
abandon an impossible realization path while remaining the governing root.
-/
namespace ATI.Reconstruction.ReachabilityTruth

universe s g r
variable {State : Type s} {Goal : Type g} {Root : Type r}

def FactAchieved (actual : State → Prop) (target : State → Prop) : Prop :=
  ∃ state, actual state ∧ target state

def FactFailed (actual : State → Prop) (target : State → Prop) : Prop :=
  ¬ FactAchieved actual target

inductive ModelAssessment where
  | supported
  | rejected
  | unresolved
  deriving DecidableEq

def ModelSupports (assessment : ModelAssessment) : Prop :=
  assessment = .supported

def ModelRejects (assessment : ModelAssessment) : Prop :=
  assessment = .rejected

def ModelUndetermined (assessment : ModelAssessment) : Prop :=
  assessment = .unresolved

structure ReachabilityView where
  factual : Prop
  modeled : ModelAssessment

def Aligned (view : ReachabilityView) : Prop :=
  (view.factual ∧ ModelSupports view.modeled) ∨
  (¬ view.factual ∧ ModelRejects view.modeled)

def Misaligned (view : ReachabilityView) : Prop :=
  ¬ Aligned view

def Q (achieved : Bool) (magnitude : Nat) : Nat :=
  if achieved then magnitude else 0

/-! A root purpose and one of its realization paths are separate objects. -/
structure RootPathState where
  rootHeld : Bool
  pathActive : Bool

def abandonPath (state : RootPathState) : RootPathState :=
  { state with pathActive := false }

theorem abandoning_path_preserves_root (state : RootPathState) :
    (abandonPath state).rootHeld = state.rootHeld := rfl

theorem abandoning_path_ends_path (state : RootPathState) :
    (abandonPath state).pathActive = false := rfl

def rootPurposeCanRevisePath (state : RootPathState) : Prop :=
  state.rootHeld = true ∧ (abandonPath state).rootHeld = state.rootHeld

theorem root_can_abandon_path_without_abandoning_root (state : RootPathState)
    (held : state.rootHeld = true) :
    rootPurposeCanRevisePath state := by
  exact ⟨held, abandoning_path_preserves_root state⟩

end ATI.Reconstruction.ReachabilityTruth
