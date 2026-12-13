import ATI.Reconstruction.GoalProgress
import ATI.Reconstruction.Models

namespace ATI.Reconstruction.MinimalArgmax

universe u
variable {Outcome : Type u}

def Maximal (candidate : Outcome → Prop) (amount : Outcome → Nat)
    (outcome : Outcome) : Prop :=
  candidate outcome ∧ ∀ other, candidate other → amount other ≤ amount outcome

/-- The target is supplied independently of the numerical comparison. -/
structure Conditions (candidate target : Outcome → Prop) (amount : Outcome → Nat) : Prop where
  complete_exists : ∃ outcome, candidate outcome ∧ target outcome
  complete_equal : ∀ left right, candidate left → candidate right →
    target left → target right → amount left = amount right
  incomplete_lower : ∀ unfinished complete, candidate unfinished → candidate complete →
    ¬ target unfinished → target complete → amount unfinished < amount complete

theorem target_iff_maximal
    {candidate target : Outcome → Prop} {amount : Outcome → Nat}
    (h : Conditions candidate target amount) (outcome : Outcome)
    (present : candidate outcome) :
    target outcome ↔ Maximal candidate amount outcome := by
  constructor
  · intro achieved
    refine ⟨present, ?_⟩
    intro other hp
    by_cases ht : target other
    · exact Nat.le_of_eq (h.complete_equal other outcome hp present ht achieved)
    · exact Nat.le_of_lt (h.incomplete_lower other outcome hp present ht achieved)
  · intro maximal
    apply Classical.byContradiction
    intro unfinished
    obtain ⟨complete, hc, ht⟩ := h.complete_exists
    have lower := h.incomplete_lower outcome complete present hc unfinished ht
    have upper := maximal.2 complete hc
    omega

/-- With a complete candidate, these conditions are also necessary.
They expose the remaining obligation; they are not a derivation from P1. -/
theorem conditions_iff_equivalence
    (candidate target : Outcome → Prop) (amount : Outcome → Nat)
    (existsComplete : ∃ outcome, candidate outcome ∧ target outcome) :
    Conditions candidate target amount ↔
      ∀ outcome, candidate outcome → (target outcome ↔ Maximal candidate amount outcome) := by
  constructor
  · intro h outcome hp
    exact target_iff_maximal h outcome hp
  · intro equivalent
    refine ⟨existsComplete, ?_, ?_⟩
    · intro left right hl hr tl tr
      have ml := ((equivalent left hl).mp tl).2 right hr
      have mr := ((equivalent right hr).mp tr).2 left hl
      omega
    · intro unfinished complete hu hc tu tc
      have mc := (equivalent complete hc).mp tc
      have upper := mc.2 unfinished hu
      apply Classical.byContradiction
      intro notLower
      have eq : amount unfinished = amount complete := by omega
      apply tu
      apply (equivalent unfinished hu).mpr
      refine ⟨hu, ?_⟩
      intro other ho
      rw [eq]
      exact mc.2 other ho

/-- Representation bridge from the existing event proof; no new argmax axiom. -/
theorem conditions_from_representation
    {Event : Type} {target candidate : Outcome → Prop}
    (R : GoalProgress.Representation (Event := Event) target Models.natCarrier)
    (existsComplete : ∃ outcome, candidate outcome ∧ target outcome) :
    Conditions candidate target R.magnitude := by
  refine ⟨existsComplete, ?_, ?_⟩
  · intro left right _ _ hl hr
    exact GoalProgress.completed_results_have_same_magnitude R left right hl hr
  · intro unfinished complete _ _ hu hc
    have lower := GoalProgress.unfinished_is_strictly_below_full R unfinished hu
    have full := (GoalProgress.target_iff_full R complete).mp hc
    change R.magnitude unfinished < GoalProgress.full R at lower
    rw [← full] at lower
    exact lower

/-- Candidate-wise calibration is sufficient to transfer the result to raw M. -/
theorem calibrated_target_iff_maximal
    {candidate target : Outcome → Prop} {progress raw : Outcome → Nat}
    (h : Conditions candidate target progress)
    (calibrated : ∀ outcome, candidate outcome → raw outcome = progress outcome)
    (outcome : Outcome) (present : candidate outcome) :
    target outcome ↔ Maximal candidate raw outcome := by
  rw [target_iff_maximal h outcome present]
  unfold Maximal
  constructor <;> intro maximal <;> refine ⟨maximal.1, ?_⟩ <;> intro other ho
  · rw [calibrated other ho, calibrated outcome present]
    exact maximal.2 other ho
  · have bound := maximal.2 other ho
    rw [calibrated other ho, calibrated outcome present] at bound
    exact bound

theorem selected_is_maximal
    {candidate target selected : Outcome → Prop} {amount : Outcome → Nat}
    (h : Conditions candidate target amount)
    (selection : ∀ outcome, selected outcome → candidate outcome ∧ target outcome)
    (outcome : Outcome) (chosen : selected outcome) :
    Maximal candidate amount outcome :=
  (target_iff_maximal h outcome (selection outcome chosen).1).mp
    (selection outcome chosen).2

theorem lower_than_complete_is_incomplete
    {candidate target : Outcome → Prop} {amount : Outcome → Nat}
    (h : Conditions candidate target amount) (low complete : Outcome)
    (hl : candidate low) (hc : candidate complete) (tc : target complete)
    (lower : amount low < amount complete) : ¬ target low := by
  intro tl
  have eq := h.complete_equal low complete hl hc tl tc
  omega

namespace Counterexamples

def candidates : Bool → Prop := fun _ => True
def unequal : Bool → Nat := fun b => if b then 9 else 6

theorem no_complete_candidate :
    (∀ a b : Bool, candidates a → candidates b → False → False → unequal a = unequal b) ∧
    (∀ a b : Bool, candidates a → candidates b → ¬ False → False → unequal a < unequal b) ∧
    Maximal candidates unequal true ∧ ¬ (False : Prop) := by
  refine ⟨by simp, by simp, ?_, by simp⟩
  refine ⟨trivial, ?_⟩
  intro other _
  cases other <;> decide

theorem unequal_successes :
    (∃ b : Bool, candidates b ∧ True) ∧
    (∀ a b : Bool, candidates a → candidates b → ¬ True → True → unequal a < unequal b) ∧
    (True ∧ ¬ Maximal candidates unequal false) := by
  refine ⟨⟨true, trivial, trivial⟩, by simp, trivial, ?_⟩
  intro h
  have bound := h.2 true trivial
  change 9 ≤ 6 at bound
  omega

theorem failure_ties_success :
    (∃ b : Bool, candidates b ∧ b = true) ∧
    (∀ a b : Bool, candidates a → candidates b → a = true → b = true →
      (0 : Nat) = 0) ∧
    (Maximal candidates (fun _ => 0) false ∧ ¬ (false = true)) := by
  exact ⟨⟨true, trivial, rfl⟩, by intros; rfl,
    ⟨trivial, by intros; exact Nat.le_refl 0⟩, Bool.noConfusion⟩

end Counterexamples
end ATI.Reconstruction.MinimalArgmax
