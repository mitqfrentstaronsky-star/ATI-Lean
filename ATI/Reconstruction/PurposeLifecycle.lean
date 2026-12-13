import ATI.Reconstruction.PurposeStructure
import ATI.Reconstruction.GoalProgress
import ATI.PaperI.History

namespace ATI.Reconstruction.PurposeLifecycle
open PurposeStructure

universe s t o e v

/-- One purpose episode, with an actual history and a generation time.
Possibility here is D8's full-history classification, not subjective support. -/
structure Episode {State : Type s} {Token : Type t} {Outcome : Type o}
    {M : Model State Token Outcome} (P : Purpose M) where
  actual : Nat → Outcome
  generated : Nat

variable {State : Type s} {Token : Type t} {Outcome : Type o}
variable {M : Model State Token Outcome} {P : Purpose M}

def Possible (H : Episode P) : Prop :=
  ∃ time, H.generated ≤ time ∧ P.target (H.actual time)

def Impossible (H : Episode P) : Prop := ¬ Possible H

/-- Achievement of this episode is retained after its first realization. -/
def AchievedBy (H : Episode P) (now : Nat) : Prop :=
  ∃ time, H.generated ≤ time ∧ time ≤ now ∧ P.target (H.actual time)

def Pending (H : Episode P) (now : Nat) : Prop :=
  Possible H ∧ ¬ AchievedBy H now

theorem achieved_is_possible (H : Episode P) (now : Nat)
    (achieved : AchievedBy H now) : Possible H := by
  obtain ⟨time, start, _, target⟩ := achieved
  exact ⟨time, start, target⟩

theorem classification (H : Episode P) (now : Nat) :
    Impossible H ∨ AchievedBy H now ∨ Pending H now := by
  classical
  by_cases possible : Possible H
  · by_cases achieved : AchievedBy H now
    · exact Or.inr (Or.inl achieved)
    · exact Or.inr (Or.inr ⟨possible, achieved⟩)
  · exact Or.inl possible

theorem achievement_persists (H : Episode P) (now later : Nat)
    (achieved : AchievedBy H now) (forward : now ≤ later) : AchievedBy H later := by
  obtain ⟨time, start, before, target⟩ := achieved
  exact ⟨time, start, Nat.le_trans before forward, target⟩

/-- User-approved autonomous-purpose rule. Holding is distinct from success;
no knowledge of eventual success is required to retain direction.
Delegated purposes require their caller to keep them active instead. -/
structure AutonomousPursuit (H : Episode P) where
  state : Nat → State
  held : Nat → Prop
  unfinished_governs : ∀ now, held now → ¬ AchievedBy H now → Governs P (state now)

theorem pending_held_purpose_governs (H : Episode P) (A : AutonomousPursuit H)
    (now : Nat) (held : A.held now) (pending : Pending H now) : Governs P (A.state now) :=
  A.unfinished_governs now held pending.2

theorem pending_selection_preserves_presupposition (H : Episode P)
    (A : AutonomousPursuit H) (now : Nat) (held : A.held now)
    (pending : Pending H now) (token : Token) (selected : M.selected (A.state now) token) :
    P.condition (A.state now) (M.predicts (A.state now) token) :=
  selected_preserves_condition P _ (pending_held_purpose_governs H A now held pending) token selected

/-- Successful episodes supply their actual first achievement endpoint.
This is a resolved history, not a prediction that every episode succeeds. -/
structure Resolution (H : Episode P) where
  finish : Nat
  after_generation : H.generated ≤ finish
  target_at_finish : P.target (H.actual finish)
  first : ∀ time, H.generated ≤ time → time < finish → ¬ P.target (H.actual time)

theorem achieved_iff_endpoint_reached (H : Episode P) (R : Resolution H) (now : Nat) :
    AchievedBy H now ↔ R.finish ≤ now := by
  constructor
  · intro h
    obtain ⟨time, start, before, target⟩ := h
    have lower : R.finish ≤ time := by
      apply Nat.le_of_not_gt
      intro early
      exact R.first time start early target
    exact Nat.le_trans lower before
  · intro h
    exact ⟨R.finish, R.after_generation, h, R.target_at_finish⟩

/-- Window accounting freezes at the actual achievement endpoint. -/
def windowQuantity {Value : Type v} (H : Episode P) (R : Resolution H)
    (accumulated : Nat → Value) (now : Nat) : Value :=
  accumulated (min now R.finish)

theorem achieved_quantity_is_fixed {Value : Type v} (H : Episode P) (R : Resolution H)
    (accumulated : Nat → Value) (now : Nat) (achieved : AchievedBy H now) :
    windowQuantity H R accumulated now = accumulated R.finish := by
  unfold windowQuantity
  rw [Nat.min_eq_right ((achieved_iff_endpoint_reached H R now).mp achieved)]

/-- Retrospective D10 attribution; this is not the online progress estimate. -/
noncomputable def factualQuantity (H : Episode P) (windowAmount : Nat) : Nat := by
  classical
  exact if Possible H then windowAmount else 0

theorem impossible_quantity_zero (H : Episode P) (windowAmount : Nat)
    (impossible : Impossible H) : factualQuantity H windowAmount = 0 := by
  change ¬ Possible H at impossible
  simp [factualQuantity, impossible]

/-- Reuses the existing explicit target/quantity representation theorem.
The numerical equivalence is not added to the definition of a purpose. -/
theorem peak_now_realizes_target {Event : Type e} {Value : Type v}
    {C : Magnitude.Carrier Value}
    (R : GoalProgress.Representation (Event := Event) P.target C)
    (H : Episode P) (now : Nat) (started : H.generated ≤ now)
    (peak : R.magnitude (H.actual now) = GoalProgress.full R) : AchievedBy H now :=
  ⟨now, started, Nat.le_refl _, (GoalProgress.target_iff_full R _).mpr peak⟩

theorem window_peak_iff_achieved {Event : Type e} {Value : Type v}
    {C : Magnitude.Carrier Value}
    (R : GoalProgress.Representation (Event := Event) P.target C)
    (H : Episode P) (resolved : Resolution H) (now : Nat)
    (started : H.generated ≤ now) :
    windowQuantity H resolved (fun t => R.magnitude (H.actual t)) now =
      GoalProgress.full R ↔ AchievedBy H now := by
  rw [achieved_iff_endpoint_reached H resolved now]
  unfold windowQuantity
  by_cases reached : resolved.finish ≤ now
  · rw [Nat.min_eq_right reached]
    exact ⟨fun _ => reached, fun _ =>
      (GoalProgress.target_iff_full R _).mp resolved.target_at_finish⟩
  · have early : now < resolved.finish := Nat.lt_of_not_ge reached
    rw [Nat.min_eq_left (Nat.le_of_lt early)]
    constructor
    · intro peak
      exact False.elim (resolved.first now started early
        ((GoalProgress.target_iff_full R _).mpr peak))
    · intro h
      exact False.elim (reached h)

/-- L-NS concerns identity of the realized history, independently of D7's C. -/
theorem L_NS_constituent_cannot_be_erased {Event : Type e}
    (history : PaperI.History.Record Event) (event : Event) (occurred : history event) :
    ¬ PaperI.History.Same history (PaperI.History.erase history event) :=
  PaperI.History.erasing_constituent_changes_record history event occurred

namespace Example
def model : Model Unit Unit Nat where
  present := fun _ _ => True
  predicts := fun _ _ => 1
  selected := fun _ _ => True
  selected_present := fun _ _ _ => True.intro

def purpose : Purpose model where
  target := fun n => n = 1
  condition := fun _ n => n = 1
  necessary := fun _ _ h => h
  directs := fun _ _ => True
  evaluation := fun _ _ _ => ⟨fun _ => rfl, fun _ => True.intro⟩

def history : Episode purpose := ⟨id, 0⟩

theorem future_success_is_not_present_achievement :
    Possible history ∧ Pending history 0 ∧ AchievedBy history 1 := by
  have possible : Possible history := ⟨1, by decide, rfl⟩
  refine ⟨possible, ⟨possible, ?_⟩, ⟨1, by decide, by decide, rfl⟩⟩
  intro h
  obtain ⟨time, _, before, target⟩ := h
  change time ≤ 0 at before
  change time = 1 at target
  omega
end Example

end ATI.Reconstruction.PurposeLifecycle
