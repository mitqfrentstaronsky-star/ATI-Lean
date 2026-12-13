import ATI.Reconstruction.Achievement

/-!
Local witnesses for the achievement/conjunction interpretation.
Not a model of full ATI, causal coverage, SE-open dynamics, or T19's M-content.
-/
namespace ATI.Reconstruction.AchievementModels
open Achievement

inductive Stage where
  | before | middle | after

def history : TargetHistory.Frame Bool Bool Bool where
  actual := id
  target := id

def span : Span Stage Bool Bool where
  within := fun _ _ => True
  occurred := fun x t => match x with
    | .before => False
    | .middle => t = false
    | .after => True

def agent : Facts.Frame Stage Bool Bool Bool where
  afterGeneration := fun _ _ => True
  operative := fun x p => ¬ Realized history span p x
  root := fun x p => ¬ Realized history span p x
  independent := fun _ _ => True
  faithful := fun x p => ¬ Realized history span p x
  incompatible := fun _ _ _ => False
  history := history
  root_iff := fun _ _ => ⟨fun h => ⟨h, True.intro⟩, fun h => h.1⟩
  purpose_requires_fidelity := fun _ _ h => h
  conflict_excludes_joint_fidelity := fun _ _ _ h => h.elim

def norms : Normative.Layer Stage where
  ought := fun _ claim => claim .after

theorem conjunction_rule_holds : Normative.ConjunctionClosed norms :=
  fun _ _ _ hp hq => ⟨hp, hq⟩

theorem root_achievement_norm (x : Stage) : RootAchievementNorm agent norms span x :=
  fun p _ => ⟨p, True.intro, True.intro, rfl⟩

theorem initially_current_root (p : Bool) : agent.root .before p := by
  rintro ⟨_, _, impossible, _⟩
  exact impossible

theorem completed_goals_are_past (p : Bool) : ¬ agent.operative .after p := by
  intro active
  exact active ⟨p, True.intro, True.intro, rfl⟩

theorem joint_obligation_does_not_assert_current_success :
    norms.ought .before (JointRealization agent.history span [false, true]) ∧
    ¬ JointRealization agent.history span [false, true] .before := by
  constructor
  · exact roots_require_joint_realization agent norms conjunction_rule_holds span
      .before (root_achievement_norm _) [false, true] (by intro h; cases h)
      (fun p _ => initially_current_root p)
  · intro h
    obtain ⟨_, _, impossible, _⟩ := h false List.mem_cons_self
    exact impossible

theorem joint_success_does_not_require_simultaneous_targets :
    JointRealization history span [false, true] .after ∧
    ¬ ∃ t, history.actual t = history.target false ∧
      history.actual t = history.target true := by
  constructor
  · intro p _
    exact ⟨p, True.intro, True.intro, rfl⟩
  · rintro ⟨t, hf, ht⟩
    have bad : false = true := hf.symm.trans ht
    cases bad

theorem achievement_norms_do_not_require_false (x : Stage) :
    ¬ norms.ought x (fun _ => False) := fun h => h

end ATI.Reconstruction.AchievementModels
