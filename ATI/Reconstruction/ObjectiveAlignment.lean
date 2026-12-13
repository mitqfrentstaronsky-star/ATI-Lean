import ATI.Reconstruction.EvidenceUpdate

/-! Epistemic support for the source-scoped prospective rule. A subjective
S-model is usable for objective comparison only when evidence can align it
with the objective M-model. This file formalizes the
finite aligned stage; Bayesian convergence itself remains a temporal theorem
about an evidence sequence, not an automatic fact of one posterior. -/
namespace ATI.Reconstruction.ObjectiveAlignment

structure Model (Action Scenario : Type) where
  cases : List Scenario
  subjectiveWeight : Action → Scenario → Nat
  objectiveWeight : Action → Scenario → Nat
  subjectiveEffect : Action → Scenario → Nat
  objectiveM : Action → Scenario → Nat

def expected (weights effects : Action → Scenario → Nat)
    (cases : List Scenario) (a : Action) : Nat :=
  (cases.map (fun s => weights a s * effects a s)).sum

def Aligned (M : Model Action Scenario) : Prop :=
  ∀ a s, M.subjectiveWeight a s * M.subjectiveEffect a s =
    M.objectiveWeight a s * M.objectiveM a s

theorem aligned_expected_eq_objective
    (M : Model Action Scenario) (aligned : Aligned M) (a : Action) :
    expected M.subjectiveWeight M.subjectiveEffect M.cases a =
      expected M.objectiveWeight M.objectiveM M.cases a := by
  unfold expected
  induction M.cases with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [aligned a s, ih]

def SubjectiveOptimal (M : Model Action Scenario) (chosen : Action) : Prop :=
  ∀ a, expected M.subjectiveWeight M.subjectiveEffect M.cases a ≤
    expected M.subjectiveWeight M.subjectiveEffect M.cases chosen

def ObjectiveOptimal (M : Model Action Scenario) (chosen : Action) : Prop :=
  ∀ a, expected M.objectiveWeight M.objectiveM M.cases a ≤
    expected M.objectiveWeight M.objectiveM M.cases chosen

theorem aligned_subjective_o5_is_objective
    (M : Model Action Scenario) (aligned : Aligned M) (chosen : Action)
    (subjective : SubjectiveOptimal M chosen) : ObjectiveOptimal M chosen := by
  intro action
  rw [← aligned_expected_eq_objective M aligned action,
    ← aligned_expected_eq_objective M aligned chosen]
  exact subjective action

end ATI.Reconstruction.ObjectiveAlignment
