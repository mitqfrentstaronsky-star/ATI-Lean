import ATI.Reconstruction.HistoricalRoots

/-!
Regression fixtures for historical selection and temporal coverage ONLY.
Not a model or countermodel of full ATI or its normative dynamics. The example
isolates why later successful windows do not automatically cover earlier times.
-/
namespace ATI.Reconstruction.HistoricalRootsModels

inductive Goal where
  | impossible | later
  deriving DecidableEq

def history : TargetHistory.Frame Nat Nat Goal where
  actual := fun t => if t < 3 then 0 else 1
  target := fun p => match p with
    | .impossible => 2
    | .later => 1

def current (t : Nat) (p : Goal) : Prop :=
  (t < 2 ∧ p = .impossible) ∨ (t = 2 ∧ p = .later)

def agent : Facts.Frame Nat Goal Nat Nat where
  afterGeneration := fun p t => match p with
    | .impossible => True
    | .later => 2 ≤ t
  operative := current
  root := current
  independent := fun _ _ => True
  faithful := current
  incompatible := fun _ _ _ => False
  history := history
  root_iff := fun _ _ => ⟨fun h => ⟨h, True.intro⟩, fun h => h.1⟩
  purpose_requires_fidelity := fun _ _ h => h
  conflict_excludes_joint_fidelity := fun _ _ _ h => h.elim

def horizon (t : Nat) : Prop := t < 3

theorem impossible_target : TargetHistory.Impossible history .impossible := by
  intro t
  change (if t < 3 then 0 else 1) ≠ 2
  split <;> decide

theorem later_possible : TargetHistory.Possible history .later := ⟨3, rfl⟩

theorem later_root_selected_while_not_current :
    HistoricalRoots.Eligible agent id horizon .later ∧ ¬ agent.root 0 .later := by
  constructor
  · exact ⟨⟨2, by unfold horizon; decide, Or.inr ⟨rfl, rfl⟩⟩, ⟨3, by change 2 ≤ 3; decide, rfl⟩⟩
  · simp [agent, current]

theorem current_roots_can_all_be_excluded :
    (∃ p, agent.root 0 p) ∧
    ¬ ∃ p, agent.root 0 p ∧ HistoricalRoots.Eligible agent id horizon p := by
  refine ⟨⟨.impossible, Or.inl ⟨by decide, rfl⟩⟩, ?_⟩
  rintro ⟨p, hp, he⟩
  have eq : p = .impossible := by simpa [agent, current] using hp
  subst p
  exact HistoricalRoots.impossible_root_excluded agent id horizon .impossible impossible_target he

def window (p : Goal) (t : Nat) : Prop :=
  match p with
  | .impossible => t < 2
  | .later => 2 ≤ t ∧ t ≤ 3

def earlyEvent (t : Nat) (_ : Unit) : Prop := t = 1

theorem earlier_event_not_covered_by_possible_root_windows :
    WindowCoverage.During earlyEvent horizon () ∧
    ¬ WindowCoverage.RootCovered earlyEvent horizon
      (HistoricalRoots.Eligible agent id horizon) window () := by
  refine ⟨⟨1, by unfold horizon; decide, rfl⟩, ?_⟩
  rintro ⟨p, eligible, t, ⟨_, inside⟩, occurred⟩
  cases p with
  | impossible =>
    exact HistoricalRoots.impossible_root_excluded agent id horizon .impossible impossible_target eligible
  | later =>
    have eq : t = 1 := occurred
    have lower : 2 ≤ t := inside.1
    omega

/-- The target occurred only before this token's birth. -/
def pastOnly : Facts.Frame Unit Unit Nat Nat where
  operative := fun _ _ => False
  root := fun _ _ => False
  independent := fun _ _ => False
  faithful := fun _ _ => False
  incompatible := fun _ _ _ => False
  history := { actual := id, target := fun _ => 0 }
  afterGeneration := fun _ t => 1 ≤ t
  root_iff := fun _ _ => ⟨False.elim, fun h => h.1⟩
  purpose_requires_fidelity := fun _ _ h => h
  conflict_excludes_joint_fidelity := fun _ _ _ h => h.elim

theorem prebirth_occurrence_does_not_make_token_possible :
    TargetHistory.Possible pastOnly.history () ∧ Facts.Impossible pastOnly () := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro ⟨t, born, target⟩
  change 1 ≤ t at born
  change t = 0 at target
  omega

end ATI.Reconstruction.HistoricalRootsModels
