import ATI.Reconstruction.SubjectiveEvaluation

namespace ATI.Reconstruction.FullInformationAudit

/-- Approved A: full information fixes the actual scenario's weight to one.
No restriction on other weights is hidden in this interface. -/
structure ActualWeightRule {Scenario : Type}
    (fullInformation : Prop) (weight : Scenario → Nat) (actual : Scenario) : Prop where
  actual_one : fullInformation → weight actual = 1

def weightedSum {Scenario : Type} (cases : List Scenario)
    (weight quantity : Scenario → Nat) : Nat :=
  (cases.map (fun s => weight s * quantity s)).sum

theorem actual_plus_remaining {Scenario : Type}
    (actual : Scenario) (remaining : List Scenario)
    (weight quantity : Scenario → Nat) (actualOne : weight actual = 1) :
    weightedSum (actual :: remaining) weight quantity =
      quantity actual + weightedSum remaining weight quantity := by
  simp [weightedSum, actualOne]

/-- Exact equality needs zero remaining contribution, not necessarily
zero remaining weights. This is a characterization, not an extra axiom. -/
theorem equals_actual_iff_remaining_zero {Scenario : Type}
    (actual : Scenario) (remaining : List Scenario)
    (weight quantity : Scenario → Nat) (actualOne : weight actual = 1) :
    weightedSum (actual :: remaining) weight quantity = quantity actual ↔
      weightedSum remaining weight quantity = 0 := by
  rw [actual_plus_remaining actual remaining weight quantity actualOne]
  omega

theorem approved_A_characterization {Scenario : Type}
    {fullInformation : Prop} (actual : Scenario) (remaining : List Scenario)
    (weight quantity : Scenario → Nat)
    (rule : ActualWeightRule fullInformation weight actual)
    (full : fullInformation) :
    weightedSum (actual :: remaining) weight quantity = quantity actual ↔
      weightedSum remaining weight quantity = 0 :=
  equals_actual_iff_remaining_zero actual remaining weight quantity (rule.actual_one full)

theorem actual_weight_one_alone_insufficient :
    (fun _ : Bool => (1 : Nat)) true = 1 ∧
    weightedSum [true, false] (fun _ => 1) (fun _ => 9) ≠ 9 := by
  decide

/-- Fully known achievement can be false. Knowledge does not imply success. -/
theorem known_failure_has_zero_purpose_amount (meaning : Nat) :
    0 * meaning = 0 := Nat.zero_mul meaning

/-- Both fields were approved: only at full information does the actual case
have unit weight and each other epistemic case have zero weight. -/
structure FullInformationWeights {Scenario : Type}
    (fullInformation : Prop) (weight : Scenario → Nat) (actual : Scenario) : Prop where
  actual_one : fullInformation → weight actual = 1
  excluded_zero : fullInformation → ∀ s, s ≠ actual → weight s = 0

/-- Count the actual case once; the remaining list contains only other cases.
This fixes enumeration, not an epistemic assumption about probability. -/
def scenarioList {Scenario : Type} [DecidableEq Scenario]
    (actual : Scenario) (cases : List Scenario) : List Scenario :=
  actual :: cases.filter (fun s => s != actual)

theorem remaining_contribution_zero {Scenario : Type} [DecidableEq Scenario]
    (actual : Scenario) (cases : List Scenario) (weight quantity : Scenario → Nat)
    {fullInformation : Prop}
    (rule : FullInformationWeights fullInformation weight actual)
    (full : fullInformation) :
    weightedSum (cases.filter (fun s => s != actual)) weight quantity = 0 := by
  induction cases with
  | nil => rfl
  | cons s rest ih =>
    by_cases same : s = actual
    · subst s
      simpa [List.filter, weightedSum] using ih
    · have zero := rule.excluded_zero full s same
      have different : (s != actual) = true := by simp [same]
      simpa [List.filter, weightedSum, different, zero] using ih

theorem full_information_expectation_eq_actual
    {Scenario : Type} [DecidableEq Scenario]
    (actual : Scenario) (cases : List Scenario) (weight quantity : Scenario → Nat)
    {fullInformation : Prop}
    (rule : FullInformationWeights fullInformation weight actual)
    (full : fullInformation) :
    weightedSum (scenarioList actual cases) weight quantity = quantity actual := by
  unfold scenarioList
  rw [actual_plus_remaining actual _ weight quantity (rule.actual_one full)]
  rw [remaining_contribution_zero actual cases weight quantity rule full, Nat.add_zero]

/-- The actual achievement indicator is not assumed to equal one. -/
theorem full_information_purpose_expectation
    {Scenario : Type} [DecidableEq Scenario]
    (actual : Scenario) (cases : List Scenario)
    (weight achieved meaning : Scenario → Nat) {fullInformation : Prop}
    (rule : FullInformationWeights fullInformation weight actual)
    (full : fullInformation) :
    weightedSum (scenarioList actual cases) weight (fun s => achieved s * meaning s) =
      achieved actual * meaning actual :=
  full_information_expectation_eq_actual actual cases weight _ rule full

/-- Algebraic specialization to the existing score. The RHS remains a model
product; identifying it with factual Q needs the corresponding observed data.
Concentrated weights alone do not establish prediction correctness. -/
theorem subjectiveValue_of_canonical_full_information
    {Action Scenario : Type} [DecidableEq Scenario]
    (S : SubjectiveEvaluation.System Action Scenario) (actual : Scenario)
    {fullInformation : Prop}
    (rule : FullInformationWeights fullInformation S.probability.weight actual)
    (full : fullInformation) (action : Action) :
    SubjectiveEvaluation.subjectiveValue
      { S with probability :=
          { S.probability with cases := scenarioList actual S.probability.cases } } action =
      S.projection.cognizability action actual *
        S.projection.predictedAmount action actual := by
  exact full_information_purpose_expectation actual S.probability.cases
    S.probability.weight (S.projection.cognizability action)
    (S.projection.predictedAmount action) rule full

end ATI.Reconstruction.FullInformationAudit
