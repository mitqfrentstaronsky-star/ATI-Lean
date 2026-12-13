import ATI.Reconstruction.GoalProgress

/-! Exact calibration of a candidate comparison amount to the T19 window.

The simulation assumption is explicit: same event enumeration, same completion
map, and same weights.  Under exact simulation, the candidate amount is the
same finite filtered total used by the T19 representation.
-/
namespace ATI.Reconstruction.T19SimulationCalibration
open GoalProgress

universe o e v
variable {Outcome : Type o} {Event : Type e} {Value : Type v}

structure ExactSimulation
    {target : Outcome → Prop} {C : Magnitude.Carrier Value}
    (R : Representation (Event := Event) target C)
    (candidateWeight : Event → Value)
    (candidateDone : Outcome → Event → Bool) where
  same_events : candidateWeight = R.weight
  same_done : candidateDone = R.done
  /-- The candidate's comparison amount is the simulated filtered total. -/
  candidateAmount : Outcome → Value
  candidateAmount_def : ∀ outcome,
    candidateAmount outcome =
      Magnitude.total C candidateWeight
        (R.events.events.filter (candidateDone outcome))

theorem candidate_amount_eq_t19_amount
    {target : Outcome → Prop} {C : Magnitude.Carrier Value}
    (R : Representation (Event := Event) target C)
    (candidateWeight : Event → Value)
    (candidateDone : Outcome → Event → Bool)
    (S : ExactSimulation R candidateWeight candidateDone)
    (outcome : Outcome) :
    S.candidateAmount outcome = R.magnitude outcome := by
  rw [S.candidateAmount_def outcome, R.counts_progress outcome]
  rw [S.same_events, S.same_done]

theorem target_iff_calibrated_candidate_maximal
    {target : Outcome → Prop} {C : Magnitude.Carrier Value}
    (R : Representation (Event := Event) target C)
    (candidateWeight : Event → Value)
    (candidateDone : Outcome → Event → Bool)
    (S : ExactSimulation R candidateWeight candidateDone)
    {State : Type} {Token : Type}
    (M : PurposeStructure.Model State Token Outcome) (x : State)
    (reachable : ∃ token, M.present x token ∧ target (M.predicts x token))
    (chosen : Token) :
    target (M.predicts x chosen) ↔
      ∀ other, M.present x other →
        ¬ C.lt (S.candidateAmount (M.predicts x chosen))
          (S.candidateAmount (M.predicts x other)) := by
  rw [candidate_amount_eq_t19_amount R candidateWeight candidateDone S]
  constructor
  · intro h other present lower
    rw [candidate_amount_eq_t19_amount R candidateWeight candidateDone S
      (M.predicts x other)] at lower
    exact (GoalProgress.target_iff_maximal_represented R M x reachable chosen).mp h
      other present lower
  · intro h
    apply (GoalProgress.target_iff_maximal_represented R M x reachable chosen).mpr
    intro other present lower
    have h' := h other present
    rw [candidate_amount_eq_t19_amount R candidateWeight candidateDone S
      (M.predicts x other)] at h'
    exact h' lower

end ATI.Reconstruction.T19SimulationCalibration
