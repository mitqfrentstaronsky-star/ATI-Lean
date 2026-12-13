import ATI.TargetHistory

/-!
An interface to ACTUAL purpose structure, without a type of alternative actions
or policies. Constitutive conditions are explicit supplied evidence, not results
derived here from a full physical implementation of D7/D17. Incompatibility is
not defined by quantifying over an invented policy space. No T19 conclusion or
specific M-content is among the fields.
-/
namespace ATI.Reconstruction.Facts
universe u v i j

structure Frame (State : Type u) (Goal : Type v) (Index : Type i) (Point : Type j) where
  operative : State → Goal → Prop
  root : State → Goal → Prop
  independent : State → Goal → Prop
  faithful : State → Goal → Prop
  incompatible : State → Goal → Goal → Prop
  history : TargetHistory.Frame Index Point Goal
  /-- Positions at or after this purpose token's birth. -/
  afterGeneration : Goal → Index → Prop
  root_iff : ∀ x p, root x p ↔ operative x p ∧ independent x p
  purpose_requires_fidelity : ∀ x p, operative x p → faithful x p
  conflict_excludes_joint_fidelity : ∀ x p q, incompatible x p q →
    ¬ (faithful x p ∧ faithful x q)

variable {State : Type u} {Goal : Type v} {Index : Type i} {Point : Type j}

/-- Token-scoped factual possibility, excluding target occurrences before birth. -/
def Possible (F : Frame State Goal Index Point) (p : Goal) : Prop :=
  ∃ t, F.afterGeneration p t ∧ F.history.actual t = F.history.target p

def Impossible (F : Frame State Goal Index Point) (p : Goal) : Prop := ¬ Possible F p

theorem possible_has_target_occurrence (F : Frame State Goal Index Point) (p : Goal)
    (h : Possible F p) : TargetHistory.Possible F.history p := by
  obtain ⟨t, _, target⟩ := h
  exact ⟨t, target⟩

def PurposeBearing (F : Frame State Goal Index Point) (x : State) : Prop :=
  ∃ p, F.operative x p

theorem root_is_operative (F : Frame State Goal Index Point) (x : State) (p : Goal)
    (h : F.root x p) : F.operative x p := ((F.root_iff x p).1 h).1

theorem incompatible_roots_excluded (F : Frame State Goal Index Point)
    (x : State) (p q : Goal) (hi : F.incompatible x p q) : ¬ (F.root x p ∧ F.root x q) := by
  intro h
  exact F.conflict_excludes_joint_fidelity x p q hi
    ⟨F.purpose_requires_fidelity x p (root_is_operative F x p h.1),
      F.purpose_requires_fidelity x q (root_is_operative F x q h.2)⟩

end ATI.Reconstruction.Facts
