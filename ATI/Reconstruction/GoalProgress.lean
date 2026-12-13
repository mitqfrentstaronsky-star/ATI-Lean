import ATI.Reconstruction.TerminalDecision
import ATI.PaperI.FiniteMeasure

/-! Conditional goal-progress representation theorem.
A fixed required structure is specified by the pre-existing goal, not by which
means is eventually selected. Positivity/additivity are physical premises.
`target_complete` and `counts_progress` are the substantive representation
obligations; this file proves consequences, NOT that arbitrary ATI goals or
universe histories satisfy them. No numerical preference is a source premise.
-/
namespace ATI.Reconstruction.GoalProgress
open PurposeStructure
universe o e v s t
variable {Outcome : Type o} {Event : Type e} {Value : Type v}

structure Representation (target : Outcome → Prop) (C : Magnitude.Carrier Value) where
  required : Event → Prop
  events : PaperI.FiniteMeasure.Enumeration required
  done : Outcome → Event → Bool
  weight : Event → Value
  positive : ∀ event, required event → C.lt C.zero (weight event)
  /-- The SAME target is complete exactly when its required structure is. -/
  target_complete : ∀ outcome, target outcome ↔ ∀ event, required event → done outcome event = true
  magnitude : Outcome → Value
  /-- Physical scope bridge: the compared M counts this progress. Variable
  irrelevant contributions cannot be silently added to the comparison. -/
  counts_progress : ∀ outcome, magnitude outcome =
    Magnitude.total C weight (events.events.filter (done outcome))

variable {target : Outcome → Prop} {C : Magnitude.Carrier Value}
variable (R : Representation (Event := Event) target C)

def full : Value := PaperI.FiniteMeasure.amount C R.weight R.events

theorem target_iff_full (outcome : Outcome) : target outcome ↔ R.magnitude outcome = full R := by
  rw [R.counts_progress outcome]
  have eq := PaperI.FiniteMeasure.filtered_total_eq_iff_all_events_present C R.weight
    R.events.events (R.done outcome) (fun e he => R.positive e ((R.events.represents e).mp he))
  apply (R.target_complete outcome).trans
  apply Iff.trans ?_ eq.symm
  constructor
  · intro h e he
    exact h e ((R.events.represents e).mp he)
  · intro h e he
    exact h e ((R.events.represents e).mpr he)

theorem unfinished_is_strictly_below_full (outcome : Outcome) (unfinished : ¬ target outcome) :
    C.lt (R.magnitude outcome) (full R) := by
  have missing : ∃ e, e ∈ R.events.events ∧ R.done outcome e = false := by
    apply Classical.byContradiction
    intro absent
    apply unfinished
    apply (R.target_complete outcome).mpr
    intro e he
    cases h : R.done outcome e with
    | true => rfl
    | false => exact False.elim (absent ⟨e, (R.events.represents e).mpr he, h⟩)
  rw [R.counts_progress outcome]
  exact PaperI.FiniteMeasure.omitted_event_strictly_lowers_total C R.weight
    R.events.events (R.done outcome) (fun e he => R.positive e ((R.events.represents e).mp he)) missing

/-- Explicit normative transport: a goal obligation, not monotonicity, is
what supplies the ought. The quantity is a representation of that goal. -/
theorem goal_obligation_is_full_progress_obligation (N : Normative.Layer Outcome)
    (x : Outcome) (required : N.ought x target) :
    N.ought x (fun outcome => R.magnitude outcome = full R) :=
  (Normative.ought_equivalent N x target _ (target_iff_full R)).mp required

/-- Representation has a strong, inspectable consequence: all completions
have the SAME compared quantity. Different-cost successful realizations of an
ordinary goal cannot instantiate this bridge for their unadjusted total M. -/
theorem completed_results_have_same_magnitude (left right : Outcome)
    (hl : target left) (hr : target right) : R.magnitude left = R.magnitude right :=
  ((target_iff_full R left).mp hl).trans ((target_iff_full R right).mp hr).symm

theorem different_successful_magnitudes_block_representation
    (left right : Outcome) (hl : target left) (hr : target right)
    (different : R.magnitude left ≠ R.magnitude right) : False :=
  different (completed_results_have_same_magnitude R left right hl hr)

/-- This is a comparison predicate used in the CONCLUSION, not a policy axiom. -/
def MaximalRepresented {State : Type s} {Token : Type t}
    (M : Model State Token Outcome) (x : State) (chosen : Token) : Prop :=
  ∀ other, M.present x other → ¬ C.lt (R.magnitude (M.predicts x chosen)) (R.magnitude (M.predicts x other))

/-- Given a represented complete realization, goal achievement and numerical
maximality coincide. No arbitrary possible worlds and no value preference are
introduced: only currently represented outcome contents are compared. -/
theorem target_iff_maximal_represented {State : Type s} {Token : Type t}
    (M : Model State Token Outcome) (x : State)
    (reachable : ∃ token, M.present x token ∧ target (M.predicts x token)) (chosen : Token) :
    target (M.predicts x chosen) ↔ MaximalRepresented R M x chosen := by
  constructor
  · intro achieves other _ better
    have chosenFull := (target_iff_full R _).mp achieves
    rw [chosenFull] at better
    by_cases otherComplete : target (M.predicts x other)
    · rw [(target_iff_full R _).mp otherComplete] at better
      exact C.lt_irrefl _ better
    · have below := unfinished_is_strictly_below_full R _ otherComplete
      exact C.lt_irrefl _ (C.lt_trans _ _ _ better below)
  · intro maximal
    apply Classical.byContradiction
    intro unfinished
    obtain ⟨witness, present, achieved⟩ := reachable
    have below := unfinished_is_strictly_below_full R _ unfinished
    have complete := (target_iff_full R _).mp achieved
    rw [← complete] at below
    exact maximal witness present below

/-- Author-confirmed terminal D7 rule plus the proved representation theorem
produces maximality. No comparison rule occurs among the normative premises. -/
theorem terminal_goal_direction_yields_maximality {State : Type s} {Token : Type t}
    (M : Model State Token Outcome) (P : Purpose M)
    (G : Representation (Event := Event) P.target C) (x : State)
    (rule : TerminalDecision.Rule P x) (governs : Governs P x)
    (reachable : TerminalDecision.Achievable P x) (chosen : Token) (selected : M.selected x chosen) :
    MaximalRepresented G M x chosen :=
  (target_iff_maximal_represented G M x reachable chosen).mp (rule governs reachable chosen selected)

end ATI.Reconstruction.GoalProgress
