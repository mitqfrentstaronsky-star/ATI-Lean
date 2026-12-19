import ATI.Reconstruction.RootReadout
namespace ATI.Reconstruction.NoTruncationTrace
open NormativeDirection NoTruncation T19Closure Coupling
open Classical
noncomputable section

abbrev Event := Unit × Bool

def agent : Facts.Frame Nat Unit Nat Nat where
  operative := fun t _ => t = 0
  root := fun t _ => t = 0
  independent := fun _ _ => True
  faithful := fun t _ => t = 0
  incompatible := fun _ _ _ => False
  history := { actual := fun t => min t 1, target := fun _ => 1 }
  afterGeneration := fun _ t => 0 ≤ t
  root_iff := fun _ _ => ⟨fun h => ⟨h,True.intro⟩,fun h => h.1⟩
  purpose_requires_fidelity := fun _ _ h => h
  conflict_excludes_joint_fidelity := fun _ _ _ h => h.elim

def clock : Lifecycle.Timeline Nat := ⟨Nat.le,Nat.le_refl,Nat.le_trans,Nat.le_total⟩
def horizon (t : Nat) : Prop := t = 0

theorem eligible : HistoricalRoots.Eligible agent id horizon () :=
  ⟨⟨0,rfl,rfl⟩,⟨1,Nat.zero_le _,rfl⟩⟩
def onlyRoot : HistoricalClosure.Selected agent id horizon := ⟨(),eligible⟩
def roots : List (HistoricalClosure.Selected agent id horizon) := [onlyRoot]

theorem roots_complete (r : HistoricalClosure.Selected agent id horizon) : r ∈ roots := by
  have h : r = onlyRoot := Subtype.ext (by cases r.val; rfl)
  simp [roots,h]

/-- c is fixed by the actual command, not by the trial index. -/
def context (c : Bool) : HistoricalClosure.Context agent id horizon Event where
  timeline := clock
  generated := fun _ => 0
  birth_scope := fun _ _ => Iff.rfl
  resolved := fun _ => {
    endpoint := 1
    after_generation := Nat.zero_le _
    target_at_end := rfl
    first := by
      intro t _ h
      change min t 1 = 1 at h
      change 1 ≤ t
      omega
  }
  position := id
  actualUniverseEvent := fun e => e.2 = c
  eventPosition := fun _ => 1
  endpointEvent := fun _ => ((),c)
  endpoint_actual := fun _ => rfl
  endpoint_position := fun _ => rfl

theorem window_iff (c : Bool) (e : Event) :
    FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame (context c)) e ↔ e.2 = c := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h,onlyRoot,?_⟩
    change 0 ≤ 1 ∧ 1 ≤ 1
    decide

def events (c : Bool) : PaperI.FiniteMeasure.Enumeration
    (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame (context c))) where
  events := [((),c)]
  nodup := by simp
  represents := by
    rintro ⟨u,b⟩
    cases u
    rw [window_iff]
    simp

def weight (e : Event) : Rat := if e.2 then 9 else 6

def ratCarrier : Magnitude.Carrier Rat where
  zero := 0
  add := (· + ·)
  lt := (· < ·)
  add_assoc := by intros; grind
  add_comm := by intros; grind
  zero_add := by intros; grind
  add_zero := by intros; grind
  lt_irrefl := by intros; grind
  lt_trans := by intros; grind
  add_lt_add_right := by intros; grind

theorem weight_positive (e : Event) : 0 < weight e := by
  cases h : e.2 <;> simp [weight,h] <;> decide

def norms (c : Bool) : Normative.Layer Nat :=
  T19.derivationLayer agent (HistoricalClosure.achievementSpan (context c)) id horizon

theorem rules (c : Bool) : T19.SourceRules agent (norms c)
    (HistoricalClosure.achievementSpan (context c)) id horizon where
  possible_root_achievement := fun _ h _ eligible => T19.Derives.possibleRoot h eligible
  conjunction := fun _ _ _ hp hq => T19.Derives.conjunction hp hq

def readout (c : Bool) : RootReadout Nat Unit Nat Nat Event where
  A := agent
  stateAt := id
  horizon := horizon
  context := context c
  N := norms c
  rules := rules c
  x := 0
  highest := T19.Derives.highest
  roots := roots
  nonempty := by simp [roots]
  complete := roots_complete
  carrier := ratCarrier
  weight := weight
  events := events c
  positive := fun e _ => weight_positive e
  numericalPositive := fun e _ => weight_positive e
  stage := id
  finish := 1
  advance := fun _ _ h => h
  completed := by
    apply (FiniteClosureContent.all_achieved_iff_window_present _ _).mpr
    intro e _
    apply (FiniteClosureContent.present_iff _ _ _).mpr
    change 1 ≤ 1
    decide

theorem initial_q (c : Bool) : Q (rootChain (readout c)) 0 = 0 := by
  have hf : FiniteClosureContent.present (HistoricalClosure.closureFrame (context c)) 0 ((),c) = false := by
    cases h : FiniteClosureContent.present (HistoricalClosure.closureFrame (context c)) 0 ((),c)
    · rfl
    · have bad := (FiniteClosureContent.present_iff _ _ _).mp h
      change 1 ≤ 0 at bad
      omega
  change accumulated weight (FiniteClosureContent.present (HistoricalClosure.closureFrame (context c)) 0) [((),c)] = 0
  simp [accumulated,hf] <;> grind only

theorem terminal_q (c : Bool) : Q (rootChain (readout c)) 1 = weight ((),c) := by
  have ht : FiniteClosureContent.present (HistoricalClosure.closureFrame (context c)) 1 ((),c) = true :=
    (FiniteClosureContent.present_iff _ _ _).mpr (by change 1 ≤ 1; decide)
  change accumulated weight (FiniteClosureContent.present (HistoricalClosure.closureFrame (context c)) 1) [((),c)] = weight ((),c)
  simp [accumulated,ht] <;> grind only

end
end ATI.Reconstruction.NoTruncationTrace
