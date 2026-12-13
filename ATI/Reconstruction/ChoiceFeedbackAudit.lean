import ATI.Reconstruction.D7Action

/-! SUPERSEDED TASK EXPERIMENT: not the requested fixed-P* self-prediction.
A reduced simultaneous-equation audit, not a countermodel to full ATI.
The unknown includes the selected action. Conditional outcome representations
are fixed; the actual history, factual-success classification and the possible-
root joint target depend on that SAME unknown. A fixed goal-directed selector
must reproduce the unknown. We do not assert two actual histories coexist.

This tests the historical-success-filter / joint-achievement / D7 means-constraint
feedback. It does not instantiate the whole StandingNorms.System or prove that
this feedback target is the full P* of the manuscript. No maximizing rule is used.
-/
namespace ATI.Reconstruction.ChoiceFeedbackAudit
open ProspectiveChoice

/-- Conditional outcome representations are fixed before solving for choice. -/
def outcome : Path → Nat := decision.amount

def succeeds (chosen p : Path) : Prop :=
  TargetHistory.Possible (actualHistory chosen) p

theorem succeeds_iff (chosen p : Path) : succeeds chosen p ↔ p = chosen := by
  constructor
  · rintro ⟨_, h⟩
    exact h.symm
  · intro h
    subst p
    exact selected_path_succeeds chosen

/-- Reduced possible-root achievement content: preserve each successful root's
own target, rather than replace all targets with the truth value `True`. -/
def jointTarget (chosen : Path) (amount : Nat) : Prop :=
  ∀ p, succeeds chosen p → amount = outcome p

theorem joint_target_iff (chosen : Path) (amount : Nat) :
    jointTarget chosen amount ↔ amount = outcome chosen := by
  constructor
  · intro joint
    exact joint chosen ((succeeds_iff chosen chosen).mpr rfl)
  · intro same p success
    exact (succeeds_iff chosen p).mp success ▸ same

/-- A SINGLE fixed selector for a represented goal: try 6, otherwise 9.
This is a target-satisfaction search procedure, not an M preference rule.
Its very weakness is being audited; it is not claimed to implement full P*. -/
noncomputable def selectFor (target : Nat → Prop) : Path := by
  classical
  exact if target (outcome .six) then .six else .nine

theorem selector_attains_when_represented_target_exists (target : Nat → Prop)
    (reachable : ∃ p, target (outcome p)) : target (outcome (selectFor target)) := by
  classical
  by_cases six : target (outcome .six)
  · simp [selectFor, six]
  · obtain ⟨p, hp⟩ := reachable
    cases p with
    | six => exact False.elim (six hp)
    | nine => simpa [selectFor, six] using hp

/-- Candidate physical/normative feedback condition. No choice is filled in
here; the chosen action must be produced by evaluating its induced goal. -/
def Consistent (chosen : Path) : Prop :=
  selectFor (jointTarget chosen) = chosen

/-- Actual selection remains an unknown component of a solution record. -/
structure Solution where
  chosen : Path
  closed : Consistent chosen

/-- Analyze the simultaneous equation for an arbitrary unknown. -/
theorem feedback_equation (chosen : Path) : Consistent chosen := by
  classical
  cases chosen with
  | six =>
    have h : jointTarget .six (outcome .six) := (joint_target_iff _ _).mpr rfl
    simp [Consistent, selectFor, h]
  | nine =>
    have h : ¬ jointTarget .nine (outcome .six) := by
      intro joint
      have bad := (joint_target_iff _ _).mp joint
      change 6 = 9 at bad
      cases bad
    simp [Consistent, selectFor, h]

/-- This is a value satisfying the joint constraints, not an assumption that
an arbitrary completion must be admitted by full ATI. -/
def sixSolution : Solution := ⟨.six, feedback_equation .six⟩
def nineSolution : Solution := ⟨.nine, feedback_equation .nine⟩

theorem each_solution_has_exactly_one_successful_path (S : Solution) :
    succeeds S.chosen S.chosen ∧ ∀ p, p ≠ S.chosen → ¬ succeeds S.chosen p :=
  ⟨(succeeds_iff _ _).mpr rfl, fun _ different success =>
    different ((succeeds_iff _ _).mp success)⟩

def feedbackGoal (chosen : Path) : D7Action.Goal Nat where
  target := jointTarget chosen
  condition := jointTarget chosen
  necessary := fun _ h => h

/-- Connect the selector output, rather than an unrelated decision variable,
to D7's goal constraint. Prediction and actual branch amount agree. -/
theorem solution_respects_goal (S : Solution) :
    D7Action.Respects (feedbackGoal S.chosen)
      (D7Action.paths (selectFor (jointTarget S.chosen))) := by
  exact selector_attains_when_represented_target_exists _
    ⟨S.chosen, (joint_target_iff _ _).mpr rfl⟩

theorem six_solution_checks :
    sixSolution.chosen = .six ∧ Consistent sixSolution.chosen ∧
    succeeds sixSolution.chosen .six ∧ ¬ succeeds sixSolution.chosen .nine ∧
    D7Action.Respects (feedbackGoal sixSolution.chosen)
      (D7Action.paths (selectFor (jointTarget sixSolution.chosen))) := by
  refine ⟨rfl, sixSolution.closed, (succeeds_iff _ _).mpr rfl, ?_, solution_respects_goal _⟩
  intro h
  have bad := (succeeds_iff _ _).mp h
  cases bad

/-- The equation passes a reduced target-dependence test: for candidate 6,
the inferred goal REJECTS outcome 9; for candidate 9 it rejects outcome 6.
Thus the feedback target follows success classification, not a stable common
numeric evaluation direction. This locates an encoding boundary. -/
theorem feedback_changes_target_content :
    ¬ jointTarget .six 9 ∧ ¬ jointTarget .nine 6 := by
  constructor
  · intro h
    have bad := (joint_target_iff _ _).mp h
    change 9 = 6 at bad
    cases bad
  · intro h
    have bad := (joint_target_iff _ _).mp h
    change 6 = 9 at bad
    cases bad

end ATI.Reconstruction.ChoiceFeedbackAudit
