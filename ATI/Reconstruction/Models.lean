import ATI.Reconstruction.D16

/-!
Non-vacuous regression fixtures for the normative/factual distinction, not a
physical model of complete ATI and not a derivation of P*. Configurations below
share ONE supplied actual target history. The unsettled configuration has not
completed reflection; it is not a stable SE-open refusal of a recognized norm.
The concrete interpretation of ought is a witness, not a required ATI semantics.
-/
namespace ATI.Reconstruction.Models
open D16

inductive Config where
  | unsettled | aligned | enriched
  deriving DecidableEq

inductive Goal where
  | good | otherPossible | impossible
  deriving DecidableEq

def held : Config → Goal → Prop
  | .unsettled, p => p = .impossible
  | .aligned, p => p = .good
  | .enriched, p => p = .good ∨ p = .otherPossible

def agent : Facts.Frame Config Goal Bool Nat where
  afterGeneration := fun _ _ => True
  operative := held
  root := held
  independent := fun _ _ => True
  faithful := held
  incompatible := fun _ _ _ => False
  root_iff := by
    intro x p
    constructor
    · intro h; exact ⟨h, True.intro⟩
    · intro h; exact h.1
  purpose_requires_fidelity := by intro _ _ h; exact h
  conflict_excludes_joint_fidelity := by intro _ _ _ h; exact False.elim h
  history := {
    actual := fun t => if t then 1 else 0
    target := fun p => match p with
      | .good => 0
      | .otherPossible => 1
      | .impossible => 2
  }

theorem root_iff_held (x : Config) (p : Goal) : agent.root x p ↔ held x p := by
  exact Iff.rfl

theorem operative_iff_held (x : Config) (p : Goal) : agent.operative x p ↔ held x p := by
  exact Iff.rfl

theorem good_possible : TargetHistory.Possible agent.history .good := ⟨false, rfl⟩

theorem other_possible : TargetHistory.Possible agent.history .otherPossible := ⟨true, rfl⟩

theorem impossible_target : TargetHistory.Impossible agent.history .impossible := by
  intro t h
  cases t <;> cases h

theorem aligned_conforms : RootConformance agent .aligned := by
  intro p hp
  have heq : p = .good := (root_iff_held .aligned p).1 hp
  subst p
  exact ⟨false, True.intro, rfl⟩

theorem enriched_conforms : RootConformance agent .enriched := by
  intro p hp
  have h : p = .good ∨ p = .otherPossible := (root_iff_held .enriched p).1 hp
  rcases h with h | h
  · subst p; exact ⟨false, True.intro, rfl⟩
  · subst p; exact ⟨true, True.intro, rfl⟩

def norms : Normative.Layer Config where
  ought := fun _ claim => claim .aligned ∧ claim .enriched

theorem root_norm_holds (x : Config) : RootPossibilityNorm agent norms x :=
  ⟨aligned_conforms, enriched_conforms⟩

theorem normative_interface_is_nonvacuous (x : Config) :
    ¬ norms.ought x (fun _ => False) := by
  intro h
  exact h.1

theorem ought_does_not_imply_actual_root_conformity :
    RootPossibilityNorm agent norms .unsettled ∧
    ¬ RootConformance agent .unsettled := by
  refine ⟨root_norm_holds _, ?_⟩
  intro h
  have hp := h .impossible ((root_iff_held _ _).2 rfl)
  exact (TargetHistory.impossible_iff_not_possible agent.history .impossible).1
    impossible_target (Facts.possible_has_target_occurrence agent .impossible hp)

theorem should_pursue_iff_good (x : Config) (p : Goal) :
    ShouldPursue agent norms x p ↔ p = .good := by
  constructor
  · intro h
    exact (operative_iff_held .aligned p).1 h.1
  · intro h
    subst p
    exact ⟨(operative_iff_held _ _).2 rfl, (operative_iff_held _ _).2 (Or.inl rfl)⟩

theorem not_every_possible_purpose_is_held_or_required :
    RootPossibilityNorm agent norms .aligned ∧ RootConformance agent .aligned ∧
    TargetHistory.Possible agent.history .otherPossible ∧
    ¬ agent.operative .aligned .otherPossible ∧
    ¬ ShouldPursue agent norms .aligned .otherPossible := by
  refine ⟨root_norm_holds _, aligned_conforms, other_possible, ?_, ?_⟩
  · intro h
    have hbad := (operative_iff_held .aligned .otherPossible).1 h
    cases hbad
  · intro h
    have hbad := (should_pursue_iff_good .aligned .otherPossible).1 h
    cases hbad

def review : Config → Config
  | .unsettled => .aligned
  | .aligned => .aligned
  | .enriched => .enriched

def reflection : Reflection Config Goal where
  recognizes := fun _ _ => True
  step := fun x y => y = review x

theorem review_completes (x : Config) :
    CompletedReflection agent norms reflection x (review x) := by
  refine ⟨rfl, ?_⟩
  intro p hp
  have heq := (should_pursue_iff_good x p).1 hp.1
  subst p
  apply (operative_iff_held _ _).2
  cases x
  · exact rfl
  · exact rfl
  · exact Or.inl rfl

theorem capacity_does_not_imply_present_uptake :
    GenerationCapacity agent norms reflection .unsettled ∧
    Ready agent norms reflection .unsettled .good ∧
    ¬ agent.operative .unsettled .good := by
  refine ⟨completed_reflection_has_capacity agent norms reflection _ _ (review_completes _),
    ⟨(should_pursue_iff_good _ _).2 rfl, True.intro⟩, ?_⟩
  intro h
  have hbad := (operative_iff_held .unsettled .good).1 h
  cases hbad

theorem before_is_not_a_completed_fixed_point :
    ¬ CompletedReflection agent norms reflection .unsettled .unsettled := by
  exact absent_ready_purpose_excludes_completed_fixed_point agent norms reflection _ _
    capacity_does_not_imply_present_uptake.2.1 capacity_does_not_imply_present_uptake.2.2

theorem pointwise_clauses_do_not_assert_actual_compliance :
    ClausesAt agent norms reflection (agent.incompatible) .unsettled ∧
    ¬ RootConformance agent .unsettled := by
  constructor
  · exact {
      purpose_bearing := ⟨.impossible, (operative_iff_held _ _).2 rfl⟩
      generation_capacity := capacity_does_not_imply_present_uptake.1
      no_identified_root_conflict := by
        intro p q hc
        exact Facts.incompatible_roots_excluded agent _ p q hc
      root_possibility_norm := root_norm_holds _
    }
  · exact ought_does_not_imply_actual_root_conformity.2

theorem compliant_roots_can_be_retained_without_inventing_a_conflict :
    RootConformance agent .enriched ∧ review .enriched = .enriched ∧
    agent.root .enriched .good ∧ agent.root .enriched .otherPossible :=
  ⟨enriched_conforms, rfl, (root_iff_held _ _).2 (Or.inl rfl),
    (root_iff_held _ _).2 (Or.inr rfl)⟩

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

theorem failure_has_zero_Q_not_zero_M_or_no_purpose :
    agent.operative .unsettled .impossible ∧
    TargetHistory.Q natCarrier id agent.history .impossible [3, 4] = 0 ∧
    Magnitude.total natCarrier id [3, 4] = 7 :=
  ⟨(operative_iff_held _ _).2 rfl,
    TargetHistory.impossible_quantity_zero natCarrier id agent.history .impossible [3, 4]
      impossible_target, rfl⟩

end ATI.Reconstruction.Models
