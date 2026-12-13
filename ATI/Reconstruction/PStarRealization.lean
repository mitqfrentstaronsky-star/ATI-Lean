import ATI.Reconstruction.ProspectiveChoice

/-! Fixed P* realization and the distinction between conditional certainty and
ex ante success probability. A branch may contain its decision event and still
violate the already-fixed P* target; event inclusion alone is not normative
compliance. -/
namespace ATI.Reconstruction.PStarRealization

open ProspectiveChoice

structure BranchHistory (Event : Type) where
  events : List Event
  decisionEvent : Event
  decision_mem : decisionEvent ∈ events
  terminalM : Nat

def PStarAchieves (targetM : Nat) (H : BranchHistory Event) : Prop :=
  H.terminalM = targetM

def PStarCompliant (targetM : Nat) (H : BranchHistory Event) : Prop :=
  H.decisionEvent ∈ H.events ∧ PStarAchieves targetM H

theorem decision_event_does_not_imply_PStar_compliance
    (targetM : Nat) (H : BranchHistory Event) :
    PStarCompliant targetM H ↔ H.terminalM = targetM := by
  simp [PStarCompliant, PStarAchieves, H.decision_mem]

theorem lower_terminal_M_cannot_achieve_fixed_PStar
    (H : BranchHistory Event) :
    H.terminalM < 9 → ¬ PStarAchieves 9 H := by
  intro lower equal
  change H.terminalM = 9 at equal
  omega

theorem no_post_hoc_retargeting
    (H : BranchHistory Event) :
    PStarAchieves 9 H → ¬ PStarAchieves 6 H := by
  intro nine six
  change H.terminalM = 9 at nine
  change H.terminalM = 6 at six
  omega

/- A method can be believed successful conditional on being selected while the
unconditional ex ante probability of success remains below one. -/
structure SuccessBelief where
  denominator : Nat
  successNumerator : Nat
  positive : 0 < denominator
  bounded : successNumerator ≤ denominator
  conditionalSuccess : Prop

def ExAnteSuccess (B : SuccessBelief) : Prop :=
  B.successNumerator = B.denominator

def ConditionalCertainty (B : SuccessBelief) : Prop := B.conditionalSuccess

theorem conditional_certainty_does_not_imply_ex_ante_certainty
    (B : SuccessBelief) (conditional : ConditionalCertainty B)
    (uncertain : B.successNumerator < B.denominator) :
    ConditionalCertainty B ∧ ¬ ExAnteSuccess B :=
  ⟨conditional, by
    intro h
    change B.successNumerator = B.denominator at h
    omega⟩

end ATI.Reconstruction.PStarRealization
