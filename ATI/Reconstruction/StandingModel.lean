import ATI.Reconstruction.StandingNorms
import ATI.Reconstruction.Models

/-! One finite, nonempty instance of the unified interface. G is represented and
active at 0, chooses a policy, is de-represented at 1 while that policy executes,
and reaches its target at 2. The standing norm persists; the completed token is
not active. This witnesses the de-representation mechanism, not a full physical
tyrant detector or an optimization comparison between alternative histories. -/
namespace ATI.Reconstruction.StandingModel
open StandingNorms

inductive Event where | origin | middle | finish deriving DecidableEq

def timeline : Lifecycle.Timeline Nat :=
  ⟨Nat.le, Nat.le_refl, Nat.le_trans, Nat.le_total⟩

def agent : Facts.Frame Nat Unit Nat Nat where
  operative := fun t _ => t = 0
  root := fun t _ => t = 0
  independent := fun _ _ => True
  faithful := fun t _ => t = 0
  incompatible := fun _ _ _ => False
  history := { actual := fun t => min t 2, target := fun _ => 2 }
  afterGeneration := fun _ t => 0 ≤ t
  root_iff := fun _ _ => ⟨fun h => ⟨h, True.intro⟩, fun h => h.1⟩
  purpose_requires_fidelity := fun _ _ h => h
  conflict_excludes_joint_fidelity := fun _ _ _ h => h.elim

def horizon (t : Nat) : Prop := t = 0

theorem possible (p : Unit) : Facts.Possible agent p := ⟨2, Nat.zero_le _, rfl⟩
theorem conforms (t : Nat) : D16.RootConformance agent t := fun p _ => possible p

def laws : Lifecycle.Laws agent timeline id (fun _ => 0) where
  operative_started := fun _ _ _ => Nat.zero_le _
  achieved_is_past := by
    intro now p past active
    obtain ⟨t, _, before, target⟩ := past
    change t ≤ now at before
    change min t 2 = 2 at target
    change now = 0 at active
    omega

def context : HistoricalClosure.Context agent id horizon Event where
  timeline := timeline
  generated := fun _ => 0
  birth_scope := fun _ _ => Iff.rfl
  resolved := fun _ => {
    endpoint := 2
    after_generation := Nat.zero_le _
    target_at_end := rfl
    first := by
      intro t _ target
      change min t 2 = 2 at target
      change 2 ≤ t
      omega
  }
  position := id
  actualUniverseEvent := fun _ => True
  eventPosition := fun e => match e with | .origin => 0 | .middle => 1 | .finish => 2
  endpointEvent := fun _ => .finish
  endpoint_actual := fun _ => True.intro
  endpoint_position := fun _ => rfl

theorem eligible : HistoricalRoots.Eligible agent id horizon () :=
  ⟨⟨0, rfl, rfl⟩, possible ()⟩

def roots : List (HistoricalClosure.Selected agent id horizon) := [⟨(), eligible⟩]

theorem roots_complete (r : HistoricalClosure.Selected agent id horizon) : r ∈ roots := by
  have same : r = ⟨(), eligible⟩ := Subtype.ext (by cases r.val; rfl)
  simp [roots, same]

theorem event_in_window (e : Event) :
    FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame context) e := by
  refine ⟨True.intro, ⟨(), eligible⟩, ?_⟩
  cases e
  · change 0 ≤ 0 ∧ 0 ≤ 2; decide
  · change 0 ≤ 1 ∧ 1 ≤ 2; decide
  · change 0 ≤ 2 ∧ 2 ≤ 2; decide

def events : PaperI.FiniteMeasure.Enumeration
    (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame context)) where
  events := [.origin, .middle, .finish]
  nodup := by decide
  represents := by
    intro e
    constructor
    · intro _; exact event_in_window e
    · intro _; cases e <;> simp

def goalContent : Normative.Claim Nat :=
  Achievement.Realized agent.history (HistoricalClosure.achievementSpan context) ()

theorem goal_content (t : Nat) : goalContent t ↔ 2 ≤ t := by
  exact (HistoricalClosure.selected_achievement_equivalent context ⟨(), eligible⟩ t).trans
    (FiniteClosureContent.achieved_iff_endpoint_reached (HistoricalClosure.closureFrame context) t ⟨(), eligible⟩)

theorem goal_derivable : T19.Derives agent (HistoricalClosure.achievementSpan context) id horizon goalContent :=
  .possibleRoot .highest eligible

/-- Checks ALL conclusions of the calculus, not only the chosen M conclusion. -/
theorem derived_content_classification (claim : Normative.Claim Nat)
    (proof : T19.Derives agent (HistoricalClosure.achievementSpan context) id horizon claim) :
    Normative.Equivalent claim (fun _ => True) ∨ Normative.Equivalent claim goalContent := by
  induction proof with
  | highest => exact Or.inl (fun t => ⟨fun _ => True.intro, fun _ => conforms t⟩)
  | @possibleRoot p _ _ _ => cases p; exact Or.inr (fun _ => Iff.rfl)
  | conjunction _ _ ihp ihq =>
    rcases ihp with hp | hp
    · rcases ihq with hq | hq
      · exact Or.inl (fun t => ⟨fun _ => True.intro,
          fun _ => ⟨(hp t).mpr True.intro, (hq t).mpr True.intro⟩⟩)
      · exact Or.inr (fun t => ⟨fun h => (hq t).mp h.2,
          fun h => ⟨(hp t).mpr True.intro, (hq t).mpr h⟩⟩)
    · rcases ihq with hq | hq
      · exact Or.inr (fun t => ⟨fun h => (hp t).mp h.1,
          fun h => ⟨(hp t).mpr h, (hq t).mpr True.intro⟩⟩)
      · exact Or.inr (fun t => ⟨fun h => (hp t).mp h.1,
          fun h => ⟨(hp t).mpr h, (hq t).mpr h⟩⟩)
  | equivalent _ same ih =>
    rcases ih with h | h
    · exact Or.inl (fun t => (same t).symm.trans (h t))
    · exact Or.inr (fun t => (same t).symm.trans (h t))

def norms : Layer Nat where
  binding := fun _ claim => T19.Derives agent (HistoricalClosure.achievementSpan context) id horizon claim
  represented := fun x claim => x = 0 ∧ Normative.Equivalent goalContent claim

def continuation : Continuation Nat Unit where
  prior := Nat.le
  chosen := fun origin _ claim => origin = 0 ∧ Normative.Equivalent goalContent claim
  executing := fun x _ => x = 1

theorem authorized : Authorized agent norms (fun _ claim => Normative.Equivalent goalContent claim) continuation := by
  intro origin plan claim chosen
  obtain ⟨atZero, same⟩ := chosen
  subst origin
  exact ⟨T19.Derives.equivalent goal_derivable same, (), rfl, same⟩

theorem response (x : Nat) : Response agent norms (fun _ claim => Normative.Equivalent goalContent claim) continuation x := by
  intro claim demand
  rcases derived_content_classification claim demand.1 with trivialContent | target
  · exact False.elim (demand.2 ((trivialContent x).mpr True.intro))
  · have unfinished : ¬ goalContent x := fun h => demand.2 ((target x).mpr h)
    have before : x < 2 := by
      have h : ¬ 2 ≤ x := fun hx => unfinished ((goal_content x).mpr hx)
      omega
    have same : Normative.Equivalent goalContent claim := fun t => (target t).symm
    by_cases zero : x = 0
    · exact Or.inl ⟨(), zero, same⟩
    · have one : x = 1 := by omega
      exact Or.inr ⟨0, (), Nat.zero_le _, ⟨rfl, same⟩, one⟩

def system : System agent id horizon Event Unit where
  history := context
  lifecycle := laws
  position_sound := fun _ => rfl
  norms := norms
  continuation := continuation
  serves := fun _ claim => Normative.Equivalent goalContent claim
  restoration_sound := by
    intro p claim same t _ target
    change min t 2 = 2 at target
    apply (same t).mp
    apply (goal_content t).mpr
    omega
  authorized := authorized
  openAt := fun t => t = 0
  purposeBearing := fun _ h => ⟨(), h⟩
  rootSupport := fun _ h => ⟨(), h⟩
  o0 := fun t _ => conforms t
  uptake := fun _ _ _ proof => proof
  response := fun t _ => response t

theorem unified_system_is_nonempty : Nonempty (System agent id horizon Event Unit) := ⟨system⟩

theorem t19_numeric_norm (x : Nat) : norms.binding x
    (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame context)
      Models.natCarrier (fun _ => 1) events) := by
  exact T19.derive_universe_closure agent id horizon context x roots
    (by intro h; cases h) roots_complete Models.natCarrier (fun _ => 1) events
    (fun _ _ => by change 0 < 1; decide)

theorem de_represented_but_still_pursued :
    norms.binding 1 goalContent ∧ ¬ norms.represented 1 goalContent ∧
    Supported continuation 1 goalContent ∧ ¬ goalContent 1 ∧ goalContent 2 := by
  refine ⟨goal_derivable, ?_, ⟨0, (), Nat.zero_le _, ⟨rfl, fun _ => Iff.rfl⟩, rfl⟩, ?_, ?_⟩
  · intro represented
    have bad : 1 = 0 := represented.1
    cases bad
  · intro achieved
    have bad := (goal_content 1).mp achieved
    omega
  · exact (goal_content 2).mpr (by decide)

theorem completed_token_is_past_but_norm_remains :
    ¬ agent.operative 2 () ∧ norms.binding 2 goalContent ∧ ¬ Demands norms 2 goalContent :=
  ⟨Nat.noConfusion, goal_derivable,
    satisfied_is_dormant norms 2 goalContent ((goal_content 2).mpr (by decide))⟩

theorem highest_norm_is_binding_without_an_active_task :
    norms.binding 0 (D16.RootConformance agent) ∧ ¬ Demands norms 0 (D16.RootConformance agent) :=
  ⟨T19.Derives.highest, satisfied_is_dormant norms 0 _ (conforms 0)⟩

theorem norm_persists (x y : Nat) (claim : Normative.Claim Nat)
    (binding : norms.binding x claim) : norms.binding y claim := binding

/-- The sole goal represents the joint requirement including itself. -/
theorem goal_is_self_closure : Normative.Equivalent goalContent
    (HistoricalRoots.JointRealization agent (HistoricalClosure.achievementSpan context) id horizon) := by
  intro x
  constructor
  · intro h p _
    cases p
    exact h
  · intro h
    exact h () eligible

theorem goal_is_numeric_closure : Normative.Equivalent goalContent
    (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame context)
      Models.natCarrier (fun _ => 1) events) := by
  intro x
  exact (goal_is_self_closure x).trans
    (DirectGeneration.joint_iff_amount agent id horizon context Models.natCarrier
      (fun _ => 1) events (fun _ _ => by change 0 < 1; decide) x)

/-- All standing requirements together, not merely the active token set, retain
G/P* content at every state including after de-representation and achievement. -/
theorem standing_joint_content (x : Nat) :
    Normative.Equivalent (fun z => ∀ claim, norms.binding x claim → claim z) goalContent := by
  intro z
  constructor
  · intro all
    exact all goalContent goal_derivable
  · intro goal claim binding
    rcases derived_content_classification claim binding with satisfied | same
    · exact (satisfied z).mpr True.intro
    · exact (same z).mpr goal

theorem physical_amount_is_nonzero :
    PaperI.FiniteMeasure.amount Models.natCarrier (fun _ : Event => 1) events = 3 := rfl

theorem numeric_completion_survives_derepresentation :
    ¬ FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame context)
      Models.natCarrier (fun _ => 1) events 1 ∧
    FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame context)
      Models.natCarrier (fun _ => 1) events 2 := by
  constructor
  · intro amount
    exact de_represented_but_still_pursued.2.2.2.1 ((goal_is_numeric_closure 1).mpr amount)
  · exact (goal_is_numeric_closure 2).mp de_represented_but_still_pursued.2.2.2.2

end ATI.Reconstruction.StandingModel
