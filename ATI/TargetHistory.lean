import ATI.Quantity

/-!
D8/D9 against a supplied actual-history domain. The history domain must contain
the whole intended resolution horizon, not merely the currently observed prefix.
Classical reachability classification is retrospective and NOT an executable
procedure for predicting whether an arbitrary target will eventually occur.
-/
namespace ATI.TargetHistory
universe u v w z k

structure Frame (Index : Type u) (Point : Type v) (Goal : Type w) where
  actual : Index → Point
  target : Goal → Point

variable {Index : Type u} {Point : Type v} {Goal : Type w}

def Possible (H : Frame Index Point Goal) (p : Goal) : Prop :=
  ∃ t, H.actual t = H.target p

/-! In a supplied complete actual-history domain, `Possible` is an eventual
fact-truth predicate: it says that the target occurs somewhere in that one
history.  It is not the decision-time continuation predicate; that distinction
is provided by `ATI.Reconstruction.DecisionTimePossibility.ObjectivePossibleAt`.
-/
abbrev FactuallyEventuallyAchieved (H : Frame Index Point Goal) (p : Goal) : Prop :=
  Possible H p

def Impossible (H : Frame Index Point Goal) (p : Goal) : Prop :=
  ∀ t, H.actual t ≠ H.target p

def Achieved (H : Frame Index Point Goal) (now : Index) (p : Goal) : Prop :=
  Possible H p ∧ H.actual now = H.target p

def Unachieved (H : Frame Index Point Goal) (now : Index) (p : Goal) : Prop :=
  Possible H p ∧ H.actual now ≠ H.target p

theorem impossible_iff_not_possible (H : Frame Index Point Goal) (p : Goal) :
    Impossible H p ↔ ¬ Possible H p := by
  constructor
  · intro h hp
    obtain ⟨t, ht⟩ := hp
    exact h t ht
  · intro h t ht
    exact h ⟨t, ht⟩

/-- Ppos contains Pach and Punach; these four names are not four disjoint classes. -/
theorem achieved_is_possible (H : Frame Index Point Goal) (now : Index) (p : Goal)
    (h : Achieved H now p) : Possible H p := h.1

theorem actual_target_is_achieved (H : Frame Index Point Goal) (now : Index) (p : Goal)
    (h : H.actual now = H.target p) : Achieved H now p := ⟨⟨now, h⟩, h⟩

theorem classification_exhaustive (H : Frame Index Point Goal) (now : Index) (p : Goal) :
    Impossible H p ∨ Achieved H now p ∨ Unachieved H now p := by
  cases Classical.em (Possible H p) with
  | inl hp =>
    cases Classical.em (H.actual now = H.target p) with
    | inl h => exact Or.inr (Or.inl ⟨hp, h⟩)
    | inr h => exact Or.inr (Or.inr ⟨hp, h⟩)
  | inr hp => exact Or.inl ((impossible_iff_not_possible H p).2 hp)

theorem impossible_excludes_achieved (H : Frame Index Point Goal) (now : Index) (p : Goal)
    (h : Impossible H p) : ¬ Achieved H now p := by
  intro ha
  exact h now ha.2

theorem impossible_excludes_unachieved (H : Frame Index Point Goal) (now : Index) (p : Goal)
    (h : Impossible H p) : ¬ Unachieved H now p := by
  intro ha
  exact (impossible_iff_not_possible H p).1 h ha.1

theorem achieved_excludes_unachieved (H : Frame Index Point Goal) (now : Index) (p : Goal)
    (h : Achieved H now p) : ¬ Unachieved H now p := by
  intro hu
  exact hu.2 h.2

noncomputable def outcome (H : Frame Index Point Goal) (p : Goal) : Quantity.Outcome := by
  classical
  exact if Possible H p then .succeeded else .failed

theorem possible_outcome (H : Frame Index Point Goal) (p : Goal) (hp : Possible H p) :
    outcome H p = .succeeded := by
  unfold outcome
  exact ite_eq_left hp

theorem impossible_outcome (H : Frame Index Point Goal) (p : Goal) (hp : Impossible H p) :
    outcome H p = .failed := by
  unfold outcome
  exact ite_eq_right ((impossible_iff_not_possible H p).1 hp)

noncomputable def Q {V : Type z} {Event : Type k} (C : Magnitude.Carrier V)
    (weight : Event → V) (H : Frame Index Point Goal) (p : Goal) (window : List Event) : V :=
  Quantity.Q C weight (outcome H p) window

theorem impossible_quantity_zero {V : Type z} {Event : Type k} (C : Magnitude.Carrier V)
    (weight : Event → V) (H : Frame Index Point Goal) (p : Goal) (window : List Event)
    (hp : Impossible H p) : Q C weight H p window = C.zero := by
  unfold Q
  rw [impossible_outcome H p hp]
  rfl

theorem possible_quantity_full {V : Type z} {Event : Type k} (C : Magnitude.Carrier V)
    (weight : Event → V) (H : Frame Index Point Goal) (p : Goal) (window : List Event)
    (hp : Possible H p) : Q C weight H p window = Magnitude.total C weight window := by
  unfold Q
  rw [possible_outcome H p hp]
  rfl

end ATI.TargetHistory
