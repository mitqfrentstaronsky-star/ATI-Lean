import ATI.Reconstruction.RootUpdateProspective

/-! A finite factual-history instance of T19 in which the derived P* is
retained together with a different compatible root. Both roots are unmet at
the reflective decision point; their targets occur later on ONE actual
history. This witnesses compatibility at the T19/D16 interface, not a
complete SE-open physical implementation of D7 or of probabilistic choice. -/
namespace ATI.Reconstruction.PStarCompatibleModel

abbrev State := Models.Config × Nat
abbrev Goal := Models.Goal

def active (x : State) (p : Goal) : Prop :=
  Models.held x.1 p

def agent : Facts.Frame State Goal Nat Nat where
  operative := active
  root := active
  independent := fun _ _ => True
  faithful := active
  incompatible := fun _ _ _ => False
  history := {
    actual := fun t => min t 2
    target := fun p => match p with
      | .good => 2
      | .otherPossible => 1
      | .impossible => 3
  }
  afterGeneration := fun _ t => 0 ≤ t
  root_iff := by
    intro x p
    exact ⟨fun h => ⟨h, True.intro⟩, fun h => h.1⟩
  purpose_requires_fidelity := by
    intro x p h
    exact h
  conflict_excludes_joint_fidelity := by
    intro x p q h
    exact False.elim h

def before : State := (.unsettled, 0)
def after : State := (.enriched, 0)
def terminal : State := (.enriched, 2)
def stateAt (t : Nat) : State := (if t = 0 then .unsettled else .enriched, t)
def horizon (t : Nat) : Prop := t = 0 ∨ t = 1

def timeline : Lifecycle.Timeline Nat :=
  ⟨Nat.le, Nat.le_refl, Nat.le_trans, Nat.le_total⟩

theorem good_possible : Facts.Possible agent .good :=
  ⟨2, Nat.zero_le _, rfl⟩

theorem other_possible : Facts.Possible agent .otherPossible :=
  ⟨1, Nat.zero_le _, rfl⟩

theorem impossible_not_possible : ¬ Facts.Possible agent .impossible := by
  rintro ⟨t, _, target⟩
  change min t 2 = 3 at target
  omega

theorem eligible_good : HistoricalRoots.Eligible agent stateAt horizon .good :=
  ⟨⟨1, Or.inr rfl, by simp [agent, active, stateAt, Models.held]⟩, good_possible⟩

theorem eligible_other : HistoricalRoots.Eligible agent stateAt horizon .otherPossible :=
  ⟨⟨1, Or.inr rfl, by simp [agent, active, stateAt, Models.held]⟩, other_possible⟩

def resolution (p : Goal) (possible : Facts.Possible agent p) :
    Lifecycle.Resolution agent.history timeline (fun _ => 0) p := by
  cases p with
  | good =>
    exact {
      endpoint := 2
      after_generation := Nat.zero_le _
      target_at_end := rfl
      first := by
        intro t _ target
        change min t 2 = 2 at target
        change 2 ≤ t
        omega
    }
  | otherPossible =>
    exact {
      endpoint := 1
      after_generation := Nat.zero_le _
      target_at_end := rfl
      first := by
        intro t _ target
        change min t 2 = 1 at target
        change 1 ≤ t
        omega
    }
  | impossible =>
    exact False.elim (impossible_not_possible possible)

def context : HistoricalClosure.Context agent stateAt horizon Bool where
  timeline := timeline
  generated := fun _ => 0
  birth_scope := by
    intro p t
    exact Iff.rfl
  resolved := fun r => resolution r.val r.property.2
  position := Prod.snd
  actualUniverseEvent := fun _ => True
  eventPosition := fun event => if event then 2 else 1
  endpointEvent := fun r => match r.val with
    | .good => true
    | .otherPossible => false
    | .impossible => false
  endpoint_actual := fun _ => True.intro
  endpoint_position := by
    rintro ⟨p, hp⟩
    cases p with
    | good => rfl
    | otherPossible => rfl
    | impossible =>
      exact False.elim (impossible_not_possible hp.2)

def goodRoot : HistoricalClosure.Selected agent stateAt horizon :=
  ⟨.good, eligible_good⟩

def otherRoot : HistoricalClosure.Selected agent stateAt horizon :=
  ⟨.otherPossible, eligible_other⟩

def roots : List (HistoricalClosure.Selected agent stateAt horizon) :=
  [goodRoot, otherRoot]

theorem roots_nonempty : roots ≠ [] := by
  intro empty
  cases empty

theorem roots_complete (r : HistoricalClosure.Selected agent stateAt horizon) :
    r ∈ roots := by
  cases h : r.val with
  | good =>
    have same : r = goodRoot := Subtype.ext h
    simp [same, roots]
  | otherPossible =>
    have same : r = otherRoot := Subtype.ext h
    simp [same, roots]
  | impossible =>
    exact False.elim (impossible_not_possible (h ▸ r.property.2))

theorem event_in_window (event : Bool) :
    FiniteClosureContent.UniverseWindow
      (HistoricalClosure.closureFrame context) event := by
  refine ⟨True.intro, goodRoot, ?_⟩
  cases event
  · change 0 ≤ 1 ∧ 1 ≤ 2
    decide
  · change 0 ≤ 2 ∧ 2 ≤ 2
    decide

def events : PaperI.FiniteMeasure.Enumeration
    (FiniteClosureContent.UniverseWindow
      (HistoricalClosure.closureFrame context)) where
  events := [false, true]
  nodup := by decide
  represents := by
    intro event
    constructor
    · intro _
      exact event_in_window event
    · intro _
      cases event <;> simp

def weight (_ : Bool) : Nat := 1

theorem positive (event : Bool)
    (_ : FiniteClosureContent.UniverseWindow
      (HistoricalClosure.closureFrame context) event) :
    Models.natCarrier.lt Models.natCarrier.zero (weight event) := by
  change 0 < 1
  decide

def norms : Normative.Layer State :=
  T19.derivationLayer agent (HistoricalClosure.achievementSpan context)
    stateAt horizon

theorem sourceRules :
    T19.SourceRules agent norms (HistoricalClosure.achievementSpan context)
      stateAt horizon where
  possible_root_achievement := by
    intro x rootNorm p eligible
    exact T19.Derives.possibleRoot rootNorm eligible
  conjunction := by
    intro x p q hp hq
    exact T19.Derives.conjunction hp hq

theorem highest : D16.RootPossibilityNorm agent norms before :=
  T19.Derives.highest

def reflection : ContentReflection.Reflection State Goal where
  targetContent := fun p => match p with
    | .good => FiniteClosureContent.FullAmountReached
        (HistoricalClosure.closureFrame context) Models.natCarrier weight events
    | .otherPossible =>
        Achievement.Realized agent.history
          (HistoricalClosure.achievementSpan context) .otherPossible
    | .impossible => fun _ => False
  recognizes := fun _ p => p = .good ∨ p = .otherPossible
  step := fun x y => x = before ∧ y = after

theorem recognized : reflection.recognizes before .good := Or.inl rfl

theorem completed :
    T19.CompletedIndependentReflection agent
      (HistoricalClosure.achievementSpan context) stateAt horizon
      reflection before after := by
  constructor
  · exact ⟨rfl, rfl⟩
  · intro p _ recognizedP
    rcases recognizedP with h | h
    · subst p
      exact ⟨by simp [agent, active, after, Models.held], True.intro⟩
    · subst p
      exact ⟨by simp [agent, active, after, Models.held], True.intro⟩

theorem other_root_content_derived :
    T19.Derives agent (HistoricalClosure.achievementSpan context)
      stateAt horizon (reflection.targetContent .otherPossible) := by
  exact T19.Derives.possibleRoot T19.Derives.highest eligible_other

theorem derived_pstar_and_compatible_root :
    norms.ought before (reflection.targetContent .good) ∧
    agent.root after .good ∧
    agent.root after .otherPossible ∧
    ¬ agent.incompatible after .good .otherPossible ∧
    agent.history.target .good ≠ agent.history.target .otherPossible := by
  have t19 := T19.t19_after_completed_independent_reflection
    agent stateAt horizon context norms sourceRules
    before after highest roots roots_nonempty roots_complete
    Models.natCarrier weight events positive reflection .good
    (fun _ => Iff.rfl) recognized completed
  refine ⟨t19.1, t19.2.1, ?_, ?_, ?_⟩
  · simp [agent, active, after, Models.held]
  · intro conflict
    exact conflict
  · decide

theorem both_roots_unmet_at_reflection :
    agent.history.actual 0 ≠ agent.history.target .good ∧
    agent.history.actual 0 ≠ agent.history.target .otherPossible := by
  decide

theorem both_targets_occur_later_on_one_history :
    agent.history.actual 1 = agent.history.target .otherPossible ∧
    agent.history.actual 2 = agent.history.target .good := by
  exact ⟨rfl, rfl⟩

theorem terminal_achieves_pstar :
    reflection.targetContent .good terminal := by
  simp only [reflection]
  apply (FiniteClosureContent.all_achieved_iff_full_amount
    (HistoricalClosure.closureFrame context) Models.natCarrier weight events
    positive terminal).mp
  rintro ⟨p, hp⟩
  cases p with
  | good =>
    apply (FiniteClosureContent.achieved_iff_endpoint_reached
      (HistoricalClosure.closureFrame context) terminal ⟨.good, hp⟩).mpr
    change 2 ≤ 2
    decide
  | otherPossible =>
    apply (FiniteClosureContent.achieved_iff_endpoint_reached
      (HistoricalClosure.closureFrame context) terminal ⟨.otherPossible, hp⟩).mpr
    change 1 ≤ 2
    decide
  | impossible =>
    exact False.elim (impossible_not_possible hp.2)

theorem terminal_achieves_compatible_root :
    Achievement.Realized agent.history
      (HistoricalClosure.achievementSpan context) .otherPossible terminal := by
  apply (HistoricalClosure.selected_achievement_equivalent
    context otherRoot terminal).mpr
  apply (FiniteClosureContent.achieved_iff_endpoint_reached
    (HistoricalClosure.closureFrame context) terminal otherRoot).mpr
  change 1 ≤ 2
  decide

theorem reflected_root_conformance : D16.RootConformance agent after := by
  intro p held
  have h : p = .good ∨ p = .otherPossible := by
    simpa [agent, active, after, Models.held] using held
  rcases h with h | h
  · subst p
    exact good_possible
  · subst p
    exact other_possible

end ATI.Reconstruction.PStarCompatibleModel
