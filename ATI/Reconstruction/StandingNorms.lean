import ATI.Reconstruction.IntegrationAudit

/-! Author clarification (2026-09-28): continuing norms remain binding when
satisfied; active pursuit can pause. Explicit representation can be removed while
a previously root-selected policy continues. Completed tokens are not revived.
This replaces the unrestricted active-generation interpretation of D16(ii). -/
namespace ATI.Reconstruction.StandingNorms
universe u v i j e m k
variable {State : Type u} {Goal : Type v} {Index : Type i}
variable {Point : Type j} {Event : Type e} {V : Type m} {Plan : Type k}

structure Layer (State : Type u) where
  binding : State → Normative.Claim State → Prop
  represented : State → Normative.Claim State → Prop

def Demands (L : Layer State) (x : State) (claim : Normative.Claim State) : Prop :=
  L.binding x claim ∧ ¬ claim x

def Uptake (L : Layer State) (valid : Normative.Claim State → Prop) (x : State) : Prop :=
  ∀ claim, valid claim → L.binding x claim

structure Continuation (State : Type u) (Plan : Type k) where
  prior : State → State → Prop
  chosen : State → Plan → Normative.Claim State → Prop
  executing : State → Plan → Prop

def Supported (P : Continuation State Plan) (x : State) (claim : Normative.Claim State) : Prop :=
  ∃ origin plan, P.prior origin x ∧ P.chosen origin plan claim ∧ P.executing x plan

/-- Policies trace back to a choice by an actual independent root. -/
def Authorized (A : Facts.Frame State Goal Index Point) (L : Layer State)
    (serves : Goal → Normative.Claim State → Prop) (P : Continuation State Plan) : Prop :=
  ∀ origin plan claim, P.chosen origin plan claim → L.binding origin claim ∧
    ∃ p, A.root origin p ∧ serves p claim

def Response (A : Facts.Frame State Goal Index Point) (L : Layer State)
    (serves : Goal → Normative.Claim State → Prop) (P : Continuation State Plan) (x : State) : Prop :=
  ∀ claim, Demands L x claim →
    (∃ p, A.root x p ∧ serves p claim) ∨ Supported P x claim

theorem satisfied_is_dormant (L : Layer State) (x : State) (claim : Normative.Claim State)
    (satisfied : claim x) : ¬ Demands L x claim := fun h => h.2 satisfied

theorem violation_reactivates (L : Layer State) (x y : State) (claim : Normative.Claim State)
    (binding : L.binding x claim)
    (persists : L.binding x claim → L.binding y claim) (violated : ¬ claim y) :
    Demands L y claim := ⟨persists binding, violated⟩

theorem derepresentation_can_preserve_response
    (A : Facts.Frame State Goal Index Point) (L : Layer State)
    (serves : Goal → Normative.Claim State → Prop) (P : Continuation State Plan)
    (authorized : Authorized A L serves P) (x : State) (claim : Normative.Claim State)
    (implicit : ¬ L.represented x claim) (supported : Supported P x claim) :
    ¬ L.represented x claim ∧
    ∃ origin plan, P.prior origin x ∧ P.executing x plan ∧ L.binding origin claim ∧
      ∃ p, A.root origin p ∧ serves p claim := by
  obtain ⟨origin, plan, prior, chosen, executing⟩ := supported
  have source := authorized origin plan claim chosen
  exact ⟨implicit, origin, plan, prior, executing, source⟩

/-- Unified lifecycle/time/standing-norm interface. De-representation may exit
SE-open while a previously selected policy continues, as in the appendix. -/
structure System (A : Facts.Frame State Goal Index Point) (stateAt : Index → State)
    (horizon : Index → Prop) (Event : Type e) (Plan : Type k) where
  history : HistoricalClosure.Context A stateAt horizon Event
  lifecycle : Lifecycle.Laws A history.timeline stateAt history.generated
  position_sound : ∀ t, history.position (stateAt t) = t
  norms : Layer State
  continuation : Continuation State Plan
  /-- A new restoration task need not equal a continuing condition at all times. -/
  serves : Goal → Normative.Claim State → Prop
  restoration_sound : ∀ p claim, serves p claim → ∀ t,
    A.afterGeneration p t → A.history.actual t = A.history.target p → claim (stateAt t)
  authorized : Authorized A norms serves continuation
  openAt : Index → Prop
  purposeBearing : ∀ t, openAt t → Facts.PurposeBearing A (stateAt t)
  rootSupport : ∀ t, openAt t → ∃ p, A.root (stateAt t) p
  o0 : ∀ t, openAt t → D16.RootConformance A (stateAt t)
  uptake : ∀ t, openAt t → Uptake norms
    (T19.Derives A (HistoricalClosure.achievementSpan history) stateAt horizon) (stateAt t)
  response : ∀ t, openAt t → Response A norms serves continuation (stateAt t)

theorem t19_standing_norm
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (S : System A stateAt horizon Event Plan) (t : Index) (openNow : S.openAt t)
    (roots : List (HistoricalClosure.Selected A stateAt horizon)) (nonempty : roots ≠ [])
    (complete : ∀ r, r ∈ roots) (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame S.history)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame S.history) event →
      C.lt C.zero (weight event)) :
    S.norms.binding (stateAt t)
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame S.history) C weight events) :=
  S.uptake t openNow _ (T19.derive_universe_closure A stateAt horizon S.history (stateAt t)
    roots nonempty complete C weight events positive)

/-- Once adopted, continuing authority persists along a run without requiring
the same active token at every stage. This does not force physical execution. -/
theorem binding_persists_along_run (L : Layer State) (run : Nat → State)
    (claim : Normative.Claim State) (initial : L.binding (run 0) claim)
    (persist : ∀ n, L.binding (run n) claim → L.binding (run (n + 1)) claim) :
    ∀ n, L.binding (run n) claim := by
  intro n
  induction n with
  | zero => exact initial
  | succ k ih => exact persist k ih

end ATI.Reconstruction.StandingNorms
