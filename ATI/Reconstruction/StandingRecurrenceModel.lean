import ATI.Reconstruction.StandingNorms

/-! Regression for a continuing condition that becomes satisfied, violated,
restored, and violated again. Different purpose tokens handle the two repairs;
no completed token is revived. This is a response/lifecycle fixture, not a second
T19 closure model. -/
namespace ATI.Reconstruction.StandingRecurrenceModel
open StandingNorms

def condition (t : Nat) : Prop := t ≠ 1 ∧ t ≠ 3

def active (t : Nat) (p : Bool) : Prop := (t = 1 ∧ p = false) ∨ (t = 3 ∧ p = true)

def birth (p : Bool) : Nat := if p then 3 else 1

def timeline : Lifecycle.Timeline Nat := ⟨Nat.le, Nat.le_refl, Nat.le_trans, Nat.le_total⟩

def agent : Facts.Frame Nat Bool Nat Nat where
  operative := active
  root := active
  independent := fun _ _ => True
  faithful := active
  incompatible := fun _ _ _ => False
  history := { actual := id, target := fun p => if p then 4 else 2 }
  afterGeneration := fun p t => birth p ≤ t
  root_iff := fun _ _ => ⟨fun h => ⟨h, True.intro⟩, fun h => h.1⟩
  purpose_requires_fidelity := fun _ _ h => h
  conflict_excludes_joint_fidelity := fun _ _ _ h => h.elim

def laws : Lifecycle.Laws agent timeline id birth where
  operative_started := by
    intro t p h
    cases p <;> simp [agent, active] at h <;> subst t <;> simp [timeline, birth, condition]
  achieved_is_past := by
    intro now p past held
    obtain ⟨t, _, before, target⟩ := past
    change t ≤ now at before
    cases p <;> simp [agent, active] at held target <;> omega

def norms : Layer Nat where
  binding := fun _ claim => Normative.Equivalent claim condition
  represented := fun _ claim => Normative.Equivalent claim condition

def continuation : Continuation Nat Unit where
  prior := Nat.le
  chosen := fun _ _ _ => False
  executing := fun _ _ => False

def serves (_ : Bool) (claim : Normative.Claim Nat) : Prop := Normative.Equivalent claim condition

theorem restoration_sound (p : Bool) (claim : Normative.Claim Nat) (meaning : serves p claim)
    (t : Nat) (target : agent.history.actual t = agent.history.target p) : claim t := by
  apply (meaning t).mpr
  cases p <;> simp [agent] at target <;> subst t <;> simp [timeline, birth, condition]

theorem response (t : Nat) : Response agent norms serves continuation t := by
  intro claim demand
  have violated : ¬ condition t := fun h => demand.2 ((demand.1 t).mpr h)
  by_cases first : t = 1
  · exact Or.inl ⟨false, Or.inl ⟨first, rfl⟩, demand.1⟩
  · have second : t = 3 := by
      apply Classical.byContradiction
      intro other
      exact violated ⟨first, other⟩
    exact Or.inl ⟨true, Or.inr ⟨second, rfl⟩, demand.1⟩

theorem dormant_then_active_then_dormant_then_active :
    ¬ Demands norms 0 condition ∧ Demands norms 1 condition ∧
    ¬ Demands norms 2 condition ∧ Demands norms 3 condition := by
  refine ⟨satisfied_is_dormant norms 0 condition (by simp [timeline, birth, condition]), ?_,
    satisfied_is_dormant norms 2 condition (by simp [timeline, birth, condition]), ?_⟩
  · exact ⟨fun _ => Iff.rfl, by simp [timeline, birth, condition]⟩
  · exact ⟨fun _ => Iff.rfl, by simp [timeline, birth, condition]⟩

theorem new_task_without_reviving_old_token :
    Lifecycle.Past agent.history timeline birth false 3 ∧
    ¬ agent.operative 3 false ∧ agent.root 3 true := by
  refine ⟨⟨2, by simp [timeline, birth, condition], by simp [timeline, birth, condition], rfl⟩, ?_, Or.inr ⟨rfl, rfl⟩⟩
  simp [agent, active]

end ATI.Reconstruction.StandingRecurrenceModel
