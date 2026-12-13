import ATI.Reconstruction.D24InformationFormation

namespace ATI.Reconstruction.PhysicalInformationTransition

open D24InformationFormation FirstOrderPolicy

/-- Finite represented physical processes. A step emits actual interaction
records in the model; the fair observation node branches on its returned
signal. Each means can supply its own tree. -/
inductive Process (State Event : Type*) where
  | finish (state : State)
  | step (events : List Event) (next : Process State Event)
  | observe (no yes : Process State Event)

private def prependEvents {S E : Type*} (events : List E) (r : Branch S E) : Branch S E :=
  { r with events := events ++ r.events }

private def half {S E : Type*} (r : Branch S E) : Branch S E :=
  { r with probability := r.probability / 2 }

def branches {S E : Type*} : Process S E → List (Branch S E)
  | .finish s => [⟨1, s, []⟩]
  | .step events next => (branches next).map (prependEvents events)
  | .observe no yes => ((branches no).map half) ++ ((branches yes).map half)

private theorem half_sum {S E : Type*} (rows : List (Branch S E)) :
    ((rows.map half).map Branch.probability).sum =
      (rows.map Branch.probability).sum / 2 := by
  induction rows with
  | nil => norm_num
  | cons r rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, half]
    ring

theorem branches_normalized {S E : Type*} (p : Process S E) :
    ((branches p).map Branch.probability).sum = 1 := by
  induction p with
  | finish s => simp [branches]
  | step events next ih => simpa [branches, List.map_map, Function.comp_def, prependEvents] using ih
  | observe no yes hn hy =>
    rw [branches, List.map_append, List.sum_append, half_sum, half_sum, hn, hy]
    norm_num

theorem branches_nonnegative {S E : Type*} (p : Process S E) :
    ∀ r ∈ branches p, 0 ≤ r.probability := by
  induction p with
  | finish s => simp [branches]
  | step es next ih =>
    intro r hr
    obtain ⟨row, hm, rfl⟩ := List.mem_map.mp hr
    exact ih row hm
  | observe no yes hn hy =>
    intro r hr
    simp only [branches] at hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨row, hm, rfl⟩ := List.mem_map.mp h
      exact div_nonneg (hn row hm) (by norm_num)
    · obtain ⟨row, hm, rfl⟩ := List.mem_map.mp h
      exact div_nonneg (hy row hm) (by norm_num)

def processOutcome {Means S E : Type*} (run : Means → Process S E)
    (window : E → Bool) (weight : E → ℚ) : OutcomeModel Means :=
  outcome (fun m => branches (run m)) window weight
    (fun m => branches_nonnegative (run m)) (fun m => branches_normalized (run m))

theorem process_readout {Means S E : Type*} [Fintype Means] [DecidableEq Means]
    (V : PureQEvaluator) (run : Means → Process S E)
    (window : E → Bool) (weight : E → ℚ) (m : Means) :
    qhat V (processOutcome run window weight) m =
      localValue (branches (run m)) window weight :=
  localValue_eq_D24 V _ window weight _ _ m

/-- Missing projections carry no value claim. A formed zero is kept as a
record even though it places no lower bound on the cutoff. -/
def formed (records : List (ℕ × Option ℚ)) : List (ℕ × ℚ) :=
  records.filterMap fun (t, result) => result.map fun d => (t, d)

theorem complete_cut_iff (records : List (ℕ × Option ℚ)) (cut : ℕ) :
    valueFrontier (formed records) ≤ cut ↔
      ∀ r ∈ formed records, r.2 ≠ 0 → r.1 ≤ cut :=
  frontier_le_iff _ _

/-- Appending a common contribution preserves comparisons of all means.
This identity is required for the complete represented tail, not just one block. -/
theorem common_tail_order {Means : Type*} (prefixValue fullValue : Means → ℚ)
    (tail : ℚ) (same : ∀ m, fullValue m = prefixValue m + tail) (a b : Means) :
    prefixValue a < prefixValue b ↔ fullValue a < fullValue b := by
  rw [same a, same b]
  exact (add_lt_add_iff_right tail).symm

structure Snapshot where
  time : ℕ
  energy : ℕ
  signal : Option Bool
  checked : Bool
  projection : Option ℚ

abbrev Interaction := ℕ × ℚ

/-- The updated state controls whether the high-energy action is feasible.
The continuation encoded here is the forecast of a later choice. -/
def laterAction (s : Snapshot) : Process Snapshot Interaction :=
  .step [(s.time, if s.energy ≥ 1 && s.signal == some true then 16 else 10)]
    (.finish {s with time := s.time + 1})

def observeAt (s : Snapshot) : Process Snapshot Interaction :=
  if s.energy ≥ 1 then
    .step [(s.time, 1 / 4)] (.observe
      (laterAction {s with time := s.time + 1, energy := s.energy - 1, signal := some false, projection := some 0})
      (laterAction {s with time := s.time + 1, energy := s.energy - 1, signal := some true, projection := some 6}))
  else laterAction s

/-- The first interaction checks whether observation is useful. On a negative
signal the later plan acts; on a positive one it can spend energy observing. -/
def checkThenObserve (s : Snapshot) : Process Snapshot Interaction :=
  if s.energy ≥ 1 then
    .step [(s.time, 1 / 4)] (.observe
      (laterAction {s with time := s.time + 1, energy := s.energy - 1, checked := true, projection := some 0})
      (observeAt {s with time := s.time + 1, energy := s.energy - 1, checked := true}))
  else laterAction s

def start : Snapshot := ⟨0, 3, none, false, none⟩

def comparisonWindow (e : Interaction) : Bool := decide (e.1 ≤ 2)

def exampleValues : ℚ × ℚ × ℚ :=
  (localValue (branches (laterAction start)) comparisonWindow Prod.snd,
   localValue (branches (observeAt start)) comparisonWindow Prod.snd,
   localValue (branches (checkThenObserve start)) comparisonWindow Prod.snd)

theorem two_layers_example : exampleValues = (10, 53 / 4, 95 / 8) := by
  norm_num [exampleValues, laterAction, observeAt, checkThenObserve, start,
    branches, localValue, comparisonWindow, prependEvents, half]

/-- A locally zero block does not remove a later formed difference. -/
theorem zero_block_example :
    valueFrontier (formed [(1, some 0), (2, none), (3, some 1)]) = 3 := by decide

/-- The second immediate action has the same payoff as the first at the
initial state; sensing creates a difference by changing the later state. -/
theorem zero_ordinary_gap_does_not_bound_observation :
    let block := fun e : Interaction => decide (e.1 = 1)
    let ordinary := localValue (branches (laterAction start)) block Prod.snd
    let alternative := localValue (branches (laterAction {start with signal := some false}))
      block Prod.snd
    let informed := localValue (branches (observeAt start)) block Prod.snd
    alternative - ordinary = 0 ∧ informed - ordinary = 13 := by
  norm_num [laterAction, observeAt, start, branches, localValue, prependEvents, half]

/-- Over the entire declared window the extra check is worthwhile against
immediate action, but loses to observing directly. -/
theorem check_tradeoff :
    exampleValues.2.2 - exampleValues.1 = 15 / 8 ∧
      exampleValues.2.1 - exampleValues.2.2 = 11 / 8 := by
  rw [two_layers_example]
  norm_num

end ATI.Reconstruction.PhysicalInformationTransition
