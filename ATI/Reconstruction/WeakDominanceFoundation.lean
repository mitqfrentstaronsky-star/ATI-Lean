import ATI.Reconstruction.D7Action

/-! Stage 1: audit pure weak dominance using the existing D7 interface.
No new axioms, no change to D7, no numerical preference rule.
All predictions are representations. Terminal closure is not actual attainment.
The semantic premise CompletionOnly identifies the pure weak reading; it is
NOT derived from D7. The results establish vacuity of the D7 constraints,
not absence of every conceivable causal effect. -/
namespace ATI.Reconstruction.WeakDominanceFoundation

universe u v w

/-- Pre-choice data: deliberately no selected or actual outcome field. The
caller must justify that these data really precede selection. -/
structure PreChoice (Action : Type u) (Outcome : Type v) where
  represented : Action → Prop
  predicted : Action → Outcome

def PureWeakTarget {Action : Type u} {Outcome : Type v}
    (G : D7Action.Goal Outcome) (C : PreChoice Action Outcome) : Prop :=
  ∀ m, C.represented m → G.target (C.predicted m)

/-- A strict comparison based ONLY on completion status cannot distinguish
identical completion statuses. This is a premise of the weak interpretation. -/
def CompletionOnly {Action : Type u} {Outcome : Type v}
    (G : D7Action.Goal Outcome) (C : PreChoice Action Outcome)
    (advances : Action → Action → Prop) : Prop :=
  ∀ hi lo, C.represented hi → C.represented lo →
    (G.target (C.predicted hi) ↔ G.target (C.predicted lo)) →
    ¬ advances hi lo

def Admits {Action : Type u} {Outcome : Type v}
    (G : D7Action.Goal Outcome) (C : PreChoice Action Outcome)
    (advances : Action → Action → Prop) (m : Action) : Prop :=
  C.represented m ∧ G.condition (C.predicted m) ∧
    ∀ hi, C.represented hi → ¬ advances hi m

/-- No justified D7(a) prerequisite can reject a predicted success. -/
theorem weak_no_prerequisite_exclusion {Action : Type u} {Outcome : Type v}
    {G : D7Action.Goal Outcome} {C : PreChoice Action Outcome}
    (weak : PureWeakTarget G C) :
    ∀ m, C.represented m → G.condition (C.predicted m) := by
  intro m hm
  exact G.necessary _ (weak m hm)

/-- Applies directly to the existing repository predicate. -/
theorem universal_target_no_destruction {Action : Type u} {Outcome : Type v}
    (G : D7Action.Goal Outcome) (D : D7Action.Decision Action Outcome)
    (weak : ∀ m, D.represented m → G.target (D.predicted m)) :
    ∀ m, ¬ D7Action.Destroys G D m := by
  intro m hm
  exact D7Action.predicted_achievement_prevents_destruction G D m
    (weak m hm.1) hm

theorem weak_no_comparison {Action : Type u} {Outcome : Type v}
    {G : D7Action.Goal Outcome} {C : PreChoice Action Outcome}
    {advances : Action → Action → Prop}
    (weak : PureWeakTarget G C) (only : CompletionOnly G C advances) :
    ∀ hi lo, C.represented hi → C.represented lo → ¬ advances hi lo := by
  intro hi lo hhi hlo
  exact only hi lo hhi hlo ⟨fun _ => weak lo hlo, fun _ => weak hi hhi⟩

/-- Both D7 clauses are vacuous on the represented domain, not just D7(b). -/
theorem weak_admits_iff_represented {Action : Type u} {Outcome : Type v}
    {G : D7Action.Goal Outcome} {C : PreChoice Action Outcome}
    {advances : Action → Action → Prop}
    (weak : PureWeakTarget G C) (only : CompletionOnly G C advances)
    (m : Action) : Admits G C advances m ↔ C.represented m := by
  constructor
  · intro h
    exact h.1
  · intro hm
    exact ⟨hm, weak_no_prerequisite_exclusion weak m hm,
      fun hi hhi => weak_no_comparison weak only hi m hhi hm⟩

theorem weak_no_constraint_effect {Action : Type u} {Outcome : Type v}
    {G : D7Action.Goal Outcome} {C : PreChoice Action Outcome}
    {advances : Action → Action → Prop}
    (weak : PureWeakTarget G C) (only : CompletionOnly G C advances) :
    ¬ ∃ m, C.represented m ∧ ¬ Admits G C advances m := by
  intro h
  obtain ⟨m, hm, hn⟩ := h
  exact hn ((weak_admits_iff_represented weak only m).mpr hm)

/-- One record constructed from fixed pre-choice data. `actual` is not
asserted equal to the prediction: factual execution is a separate issue. -/
def decisionFor {Action : Type u} {Outcome : Type v}
    (C : PreChoice Action Outcome) (m : Action) (hm : C.represented m)
    (actual : Outcome) : D7Action.Decision Action Outcome where
  represented := C.represented
  predicted := C.predicted
  selected := m
  selected_represented := hm
  actual := actual

/-- Stronger interface audit: with the very SAME pre-choice data and strict
comparison, every represented selection admits a certificate of current D7.
This does not construct a genuine causally operative purpose. -/
def weakD7AnySelection {Action : Type u} {Outcome : Type v}
    {G : D7Action.Goal Outcome} {C : PreChoice Action Outcome}
    {advances : Action → Action → Prop}
    (weak : PureWeakTarget G C) (only : CompletionOnly G C advances)
    (m : Action) (hm : C.represented m) (actual : Outcome) :
    D7Action.PurposeDominance G (decisionFor C m hm actual) where
  respects_condition := weak_no_prerequisite_exclusion weak m hm
  advances := advances
  strict_direction := by
    intro hi lo hhi hlo ha
    exact False.elim (weak_no_comparison weak only hi lo hhi hlo ha)

/-- Explicitly connect the result to constraint-mediated action-direction.
If a choice mechanism receives the same context and only the permitted-set
predicate from the purpose, removing this weak restriction changes no output.
This is conditional on that mechanism, not a derivation of all L-DEFR. -/
theorem weak_constraint_channel_inert {Action : Type u} {Outcome : Type v}
    {Result : Type w} {G : D7Action.Goal Outcome} {C : PreChoice Action Outcome}
    {advances : Action → Action → Prop}
    (weak : PureWeakTarget G C) (only : CompletionOnly G C advances)
    (choose : (Action → Prop) → Result) :
    choose (Admits G C advances) = choose C.represented := by
  have same : Admits G C advances = C.represented := by
    funext m
    exact propext (weak_admits_iff_represented weak only m)
  rw [same]

/-- Reuse the actual 6/9 repository audit rather than replacing its target. -/
def sixNineContext : PreChoice ProspectiveChoice.Path Nat where
  represented := fun _ => True
  predicted := ProspectiveChoice.decision.amount

def noAdvance {Action : Type u} : Action → Action → Prop := fun _ _ => False

theorem sixNineWeak : PureWeakTarget D7Action.closureGoal sixNineContext := by
  intro m hm
  cases m with
  | six => exact TargetContentAudit.completion_accepts_six
  | nine => exact TargetContentAudit.completion_accepts_nine

theorem noAdvanceCompletionOnly {Action : Type u} {Outcome : Type v}
    (G : D7Action.Goal Outcome) (C : PreChoice Action Outcome) :
    CompletionOnly G C noAdvance := by
  intro hi lo hhi hlo same h
  exact h

theorem sixNineBothAdmitted :
    Admits D7Action.closureGoal sixNineContext noAdvance .six ∧
    Admits D7Action.closureGoal sixNineContext noAdvance .nine :=
  ⟨(weak_admits_iff_represented sixNineWeak
      (noAdvanceCompletionOnly _ _) .six).mpr True.intro,
   (weak_admits_iff_represented sixNineWeak
      (noAdvanceCompletionOnly _ _) .nine).mpr True.intro⟩

/-- Toy diagnostic only: stop is represented as a feasible terminal closure.
Its full amount is zero ADDITIONAL accumulation in this decision window.
These are cognitive descriptions, not a family of actual histories. -/
inductive TerminalMeans where | stop | six | nine deriving DecidableEq

structure TerminalDescription where
  accumulated : Nat
  ownFull : Nat

def terminalContext : PreChoice TerminalMeans TerminalDescription where
  represented := fun _ => True
  predicted := fun m =>
    match m with
    | .stop => ⟨0, 0⟩
    | .six => ⟨6, 6⟩
    | .nine => ⟨9, 9⟩

def terminalGoal : D7Action.Goal TerminalDescription :=
  D7Action.permissiveGoal (fun d => d.accumulated = d.ownFull)

theorem terminalWeak : PureWeakTarget terminalGoal terminalContext := by
  intro m hm
  cases m <;> rfl

/-- Any justified prerequisite (not only the trivial one) accepts stop if
its terminal description satisfies the weak target. -/
theorem stop_no_justified_prerequisite_rejection
    (G : D7Action.Goal TerminalDescription)
    (weak : PureWeakTarget G terminalContext) :
    G.condition (terminalContext.predicted .stop) :=
  weak_no_prerequisite_exclusion weak .stop True.intro

theorem stop_admitted : Admits terminalGoal terminalContext noAdvance .stop :=
  (weak_admits_iff_represented terminalWeak
    (noAdvanceCompletionOnly _ _) .stop).mpr True.intro

/-- Boundary: nonvacuity, even on a fully admissible domain, does not imply
maximization. A threshold of 6 excludes 0 but admits both 6 and 9. -/
def thresholdContext : PreChoice Nat Nat where
  represented := fun _ => True
  predicted := id

def thresholdGoal : D7Action.Goal Nat :=
  D7Action.permissiveGoal (fun n => 6 ≤ n)

def thresholdAdvances (hi lo : Nat) : Prop := 6 ≤ hi ∧ ¬ 6 ≤ lo

theorem threshold_rejects_zero : ¬ Admits thresholdGoal thresholdContext thresholdAdvances 0 := by
  intro h
  exact h.2.2 6 True.intro (by change 6 ≤ 6 ∧ ¬ 6 ≤ 0; decide : thresholdAdvances 6 0)

theorem threshold_accepts_six : Admits thresholdGoal thresholdContext thresholdAdvances 6 := by
  refine ⟨True.intro, True.intro, ?_⟩
  intro hi hhi ha
  exact ha.2 (Nat.le_refl 6)

theorem threshold_accepts_nine : Admits thresholdGoal thresholdContext thresholdAdvances 9 := by
  refine ⟨True.intro, True.intro, ?_⟩
  intro hi hhi ha
  exact ha.2 (by decide : 6 ≤ 9)

end ATI.Reconstruction.WeakDominanceFoundation
