import ATI.Dominance
import ATI.Reflection
import ATI.Calling
import ATI.Coverage
import ATI.TargetHistory
import ATI.Interaction
import ATI.FiniteClosure

/-!
Constructive witnesses and regression tests for phase 2, not a model of all ATI.
Concrete roles below are finite assignments, not claims about physical agents.
-/
namespace ATI.Models

def natCarrier : Magnitude.Carrier Nat where
  zero := 0
  add := Nat.add
  lt := Nat.lt
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  lt_irrefl := Nat.lt_irrefl
  lt_trans := fun _ _ _ => Nat.lt_trans
  add_lt_add_right := fun _ _ c h => Nat.add_lt_add_right h c

/-- A genuinely non-total strict additive order. Positive events grow both axes. -/
def pairCarrier : Magnitude.Carrier (Nat × Nat) where
  zero := (0, 0)
  add := fun a b => (a.1 + b.1, a.2 + b.2)
  lt := fun a b => a.1 < b.1 ∧ a.2 < b.2
  add_assoc := by intros; exact Prod.ext (Nat.add_assoc ..) (Nat.add_assoc ..)
  add_comm := by intros; exact Prod.ext (Nat.add_comm ..) (Nat.add_comm ..)
  zero_add := by intros; exact Prod.ext (Nat.zero_add _) (Nat.zero_add _)
  add_zero := by intros; exact Prod.ext (Nat.add_zero _) (Nat.add_zero _)
  lt_irrefl := by intro a h; exact Nat.lt_irrefl a.1 h.1
  lt_trans := by intros _ _ _ h₁ h₂; exact ⟨Nat.lt_trans h₁.1 h₂.1, Nat.lt_trans h₁.2 h₂.2⟩
  add_lt_add_right := by
    intro _ _ c h
    exact ⟨Nat.add_lt_add_right h.1 c.1, Nat.add_lt_add_right h.2 c.2⟩

theorem positive_magnitudes_need_not_be_globally_comparable :
    pairCarrier.lt pairCarrier.zero (1, 2) ∧
    pairCarrier.lt pairCarrier.zero (2, 1) ∧
    ¬ Magnitude.LE pairCarrier (1, 2) (2, 1) ∧
    ¬ Magnitude.LE pairCarrier (2, 1) (1, 2) := by
  change (0 < 1 ∧ 0 < 2) ∧ (0 < 2 ∧ 0 < 1) ∧
    ¬ ((1, 2) = (2, 1) ∨ (1 < 2 ∧ 2 < 1)) ∧
    ¬ ((2, 1) = (1, 2) ∨ (2 < 1 ∧ 1 < 2))
  decide

theorem chain_is_comparable_in_non_total_carrier (i j : Nat) :
    Magnitude.LE pairCarrier (Magnitude.cumulative pairCarrier (fun _ => (1, 2)) i)
      (Magnitude.cumulative pairCarrier (fun _ => (1, 2)) j) ∨
    Magnitude.LE pairCarrier (Magnitude.cumulative pairCarrier (fun _ => (1, 2)) j)
      (Magnitude.cumulative pairCarrier (fun _ => (1, 2)) i) := by
  apply Magnitude.history_values_comparable
  intro _
  exact ⟨by decide, by decide⟩

/-- Additive size need not be an injective code of entire histories. -/
theorem different_histories_same_total :
    ([1, 2] : List Nat) ≠ [3] ∧
    Magnitude.total natCarrier id [1, 2] = Magnitude.total natCarrier id [3] := by
  exact ⟨by decide, rfl⟩

theorem failed_purpose_does_not_erase_seven_units :
    Quantity.Q natCarrier id .failed [3, 4] = 0 ∧
    Magnitude.total natCarrier id [3, 4] = 7 := ⟨rfl, rfl⟩

theorem successful_history_counts_seven_units :
    Quantity.Q natCarrier id .succeeded [3, 4] = 7 := rfl

/-- Two overlapping root histories do not count the event-list twice. -/
theorem overlapping_cover_counts_events_once :
    Magnitude.total natCarrier id
      (Coverage.coveredHistory [4, 7] [true, false] (fun _ _ => true)) = 11 := rfl

inductive ControlState where
  | ready
  | externallyBlocked
  | noSelection
  deriving DecidableEq

def controller : Dominance.Frame ControlState Bool Bool where
  represented := fun _ _ => True
  models := fun _ _ => True
  evaluates := fun _ _ => True
  causallyDirects := fun _ _ => True
  independent := fun _ _ => True
  selected := fun x => match x with
    | .ready => some true
    | .externallyBlocked => some true
    | .noSelection => none
  policyFaithful := fun _ p a => p = a

def executed (x : ControlState) (a : Bool) : Prop := x = .ready ∧ a = true

theorem effective_root_witness : Dominance.Root controller .ready true :=
  ⟨⟨True.intro, True.intro, True.intro, True.intro, true, rfl, rfl⟩, True.intro⟩

theorem representation_with_no_selection_is_not_purpose :
    controller.represented .noSelection true ∧
    ¬ ∃ p, Dominance.Purpose controller .noSelection p := by
  exact ⟨True.intro, Dominance.no_selection_no_purpose controller .noSelection rfl⟩

theorem external_block_does_not_erase_formed_purpose :
    Dominance.Purpose controller .externallyBlocked true ∧
    ¬ ∃ a, executed .externallyBlocked a := by
  constructor
  · exact ⟨True.intro, True.intro, True.intro, True.intro, true, rfl, rfl⟩
  · intro h
    obtain ⟨_, h, _⟩ := h
    cases h

theorem controller_conflict : Dominance.Incompatible controller .ready true false := by
  intro a h
  have bad : true = false := h.1.trans h.2.symm
  cases bad

theorem conflicting_controller_root_is_not_effective :
    ¬ Dominance.Root controller .ready false := by
  intro h
  exact Dominance.incompatible_roots_excluded controller .ready true false
    controller_conflict ⟨effective_root_witness, h⟩

/-- T19 uptake remains supplied, even when the constitutive interface is discharged. -/
def controllerT19 : T19Interface (Dominance.signature controller) where
  star := true
  eligible := fun x => x = .ready
  establishes := by intro x hx; subst x; exact effective_root_witness

theorem refined_interface_excludes_rival :
    ¬ (Dominance.signature controller).root .ready false := by
  exact eligible_excludes_incompatible_root (Dominance.constitutiveLaws controller)
    controllerT19 .ready false rfl controller_conflict

def calling : Calling.Frame Bool Bool where
  represented := fun _ _ => True
  root := fun _ p => p = true
  call := fun _ child parent => child = false ∧ parent = true
  gate := fun active _ _ => active = true

theorem failed_instrumental_target_still_supported :
    Calling.Supported calling true false ∧ Quantity.attributed natCarrier .failed 7 = 0 := by
  apply Calling.failed_target_keeps_authorized_status natCarrier 7 calling true false true
  · exact ⟨True.intro, ⟨rfl, rfl⟩, rfl⟩
  · exact Calling.Supported.root rfl

theorem inactive_gate_has_no_local_authority : ¬ Calling.Active calling false false true := by
  apply Calling.closed_gate_deactivates
  intro h
  cases h

def rootlessCycle : Calling.Frame Unit Bool where
  represented := fun _ _ => True
  root := fun _ _ => False
  call := fun _ child parent => child ≠ parent
  gate := fun _ _ _ => True

theorem rootless_cycle_has_no_supported_purpose :
    Calling.Active rootlessCycle () true false ∧
    Calling.Active rootlessCycle () false true ∧
    ¬ ∃ p, Calling.Supported rootlessCycle () p := by
  refine ⟨⟨True.intro, ?_, True.intro⟩, ⟨True.intro, ?_, True.intro⟩, ?_⟩
  · change true ≠ false; decide
  · change false ≠ true; decide
  · exact Calling.rootless_configuration_has_no_support rootlessCycle () (fun _ h => h)

def realizedHistory : TargetHistory.Frame Unit Bool Bool where
  actual := fun _ => true
  target := id

theorem false_target_never_reached : TargetHistory.Impossible realizedHistory false := by
  intro _ h
  cases h

theorem impossible_idp_with_nonzero_physical_history :
    Calling.Supported calling true false ∧
    TargetHistory.Impossible realizedHistory false ∧
    TargetHistory.Q natCarrier id realizedHistory false [3, 4] = 0 ∧
    Magnitude.total natCarrier id [3, 4] = 7 := by
  exact ⟨failed_instrumental_target_still_supported.1, false_target_never_reached,
    TargetHistory.impossible_quantity_zero natCarrier id realizedHistory false [3, 4]
      false_target_never_reached, rfl⟩

/-- An inhabited ontic domain need not supply any interaction event. -/
def eventless : Interaction.Frame Unit Empty where
  source := fun e => nomatch e
  target := fun e => nomatch e
  properPart := fun _ _ => False
  properPart_irrefl := fun _ h => h
  composite := fun e => nomatch e
  sourcePart := fun e => nomatch e
  targetPart := fun e => nomatch e
  distinct := fun e => nomatch e
  noForwardNesting := fun e => nomatch e
  noBackwardNesting := fun e => nomatch e
  noCommonPart := fun e _ => nomatch e

theorem ontic_does_not_force_relational : Interaction.ExO () ∧ ¬ Interaction.ExR eventless () := by
  constructor
  · trivial
  · intro h
    obtain ⟨e, _⟩ := h
    cases e

/-- Nonempty end-to-end closure through an IDP, with two positive events. -/
theorem finite_closure_example :
    Magnitude.total natCarrier (fun (_ : Nat) => 1)
      (Coverage.coveredHistory (FiniteClosure.historyPrefix id 2) [true] (fun r _ => r)) =
      Magnitude.cumulative natCarrier (fun _ => 1) 2 ∧
    ∀ k, k ≤ 2 → Magnitude.LE natCarrier
      (Magnitude.total natCarrier (fun (_ : Nat) => 1) (FiniteClosure.historyPrefix id k))
      (Magnitude.total natCarrier (fun (_ : Nat) => 1)
        (Coverage.coveredHistory (FiniteClosure.historyPrefix id 2) [true] (fun r _ => r))) := by
  apply FiniteClosure.successful_root_history_closure natCarrier (fun (_ : Nat) => 1) id 2
    (positive := by intros; change 0 < 1; decide)
    (F := calling) (x := true)
    (governs := fun _ _ => True) (realized := fun r _ => r = true)
    (successful := fun r => r = true)
  · intros
    exact ⟨false, failed_instrumental_target_still_supported.1, True.intro⟩
  · intros; trivial
  · intro r hr; exact hr
  · intro r e hr _ _; exact hr
  · intro r hr
    change r = true at hr
    subst r
    exact List.mem_cons_self
  · intro r e hr; exact hr

end ATI.Models
