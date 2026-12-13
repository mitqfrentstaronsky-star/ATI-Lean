import ATI.Reconstruction.WeightNormalization
import ATI.Reconstruction.ProspectivePhysicalM
import ATI.Reconstruction.D7Action

/-! First-order prospective layer from ATI_Formalization.docx.

The conditional model gives each represented means a prospective value (the
expectation of the one posterior factual Q). The strengthened functional D7
interpretation must explain why its purpose-owned evaluator rejects strictly
inferior means; the older necessary-condition-only D7 interface cannot prove
that field. Given this interpretation and an actual output that passes the
evaluator, F3 and then `maximal` follow. No alternative history or time
normalisation is added.
-/
namespace ATI.Reconstruction.ProspectiveDominance

open ProspectivePhysicalM

structure ConditionalModel (Action Outcome : Type) where
  candidates : List Action
  predicted : Action → List (Nat × Outcome)
  q : Action → Outcome → Nat

def indexedConditionalModel
    {Purpose Action Scenario Outcome System Event State : Type}
    (F : IndexedFrame Purpose Action Scenario Outcome System Event State)
    (candidates : List Action)
    (achieved : Action → Scenario → Outcome → Bool) :
    ConditionalModel Action (Scenario × Outcome) where
  candidates := candidates
  predicted := fun action => F.scenarios.map (fun scenario =>
    (F.subjectiveWeight action scenario, (scenario, F.predicted action scenario)))
  q := fun action pair =>
    if achieved action pair.1 pair.2 then indexedS F action pair.1 pair.2 else 0

def indexedExpectedQ
    {Purpose Action Scenario Outcome System Event State : Type}
    (F : IndexedFrame Purpose Action Scenario Outcome System Event State)
    (achieved : Action → Scenario → Outcome → Bool) (action : Action) : Nat :=
  (F.scenarios.map (fun scenario =>
    F.subjectiveWeight action scenario *
      (if achieved action scenario (F.predicted action scenario) then
        indexedS F action scenario (F.predicted action scenario) else 0))).sum

def prospectiveValue {Action Outcome : Type}
    (M : ConditionalModel Action Outcome) (a : Action) : Nat :=
  ((M.predicted a).map (fun pq => pq.1 * M.q a pq.2)).sum

theorem indexed_model_value_is_window_expected_Q
    {Purpose Action Scenario Outcome System Event State : Type}
    (F : IndexedFrame Purpose Action Scenario Outcome System Event State)
    (candidates : List Action)
    (achieved : Action → Scenario → Outcome → Bool) (action : Action) :
    prospectiveValue (indexedConditionalModel F candidates achieved) action =
      indexedExpectedQ F achieved action := by
  unfold prospectiveValue indexedConditionalModel indexedExpectedQ
  induction F.scenarios with
  | nil => rfl
  | cons scenario rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]

theorem indexed_expectedQ_eq_expectedM_if_achieved
    {Purpose Action Scenario Outcome System Event State : Type}
    (F : IndexedFrame Purpose Action Scenario Outcome System Event State)
    (achieved : Action → Scenario → Outcome → Bool) (action : Action)
    (all_achieved : ∀ scenario, scenario ∈ F.scenarios →
      achieved action scenario (F.predicted action scenario) = true) :
    indexedExpectedQ F achieved action = indexedExpectedS F action := by
  unfold indexedExpectedQ indexedExpectedS
  apply congrArg List.sum
  apply List.map_congr_left
  intro scenario member
  simp [all_achieved scenario member]

def StrictlyHigher {Action Outcome : Type}
    (M : ConditionalModel Action Outcome) (higher lower : Action) : Prop :=
  prospectiveValue M lower < prospectiveValue M higher

/- Explicit D7/L-DEFR bridge obligation: genuinely dominant P* excludes a
  represented means that its complete current model ranks strictly lower. -/

/- L-DEFR's action-direction at the general-purpose level. `advances` is a
target-directed strict ordering, independent of any probability or Q-value.
The operative dominance clause says a selected means cannot be strictly lower
in that ordering; ties and incomparability are not decided here. This is the
strengthened interpretation of the paper's functional-role language, not a
consequence of D7(a)'s necessary-condition clause in isolation. -/


def maximal {Action Outcome : Type}
    (M : ConditionalModel Action Outcome) (a : Action) : Prop :=
  a ∈ M.candidates ∧
    ∀ b, b ∈ M.candidates → prospectiveValue M b ≤ prospectiveValue M a


/- Finite mixture calculation for pure-Q prospective evaluation. -/
def mixtureValue (q : Nat → Nat) (mixture : List (Nat × Nat)) : Nat :=
  (mixture.map (fun pq => pq.1 * q pq.2)).sum

/- A finite pure-Q evaluator.  `step` is the finite mixture-consistency
  condition in common-denominator form; it says that adding one represented
  outcome contributes exactly its weight times its posterior Q. -/
structure PureQEvaluator where
  value : List (Nat × Nat) → Nat
  empty : value [] = 0
  step : ∀ weight outcome rest,
    value ((weight, outcome) :: rest) = weight * outcome + value rest

theorem pureQ_value_eq_weighted_sum
    (E : PureQEvaluator) (mixture : List (Nat × Nat)) :
    E.value mixture = mixtureValue id mixture := by
  induction mixture with
  | nil => simpa [mixtureValue] using E.empty
  | cons head rest ih =>
    cases head with
    | mk weight outcome =>
      rw [E.step, ih]
      rfl

theorem pureQ_point_mass_calibration
    (E : PureQEvaluator) (weight outcome : Nat)
    (unit : weight = 1) :
    E.value [(weight, outcome)] = outcome := by
  rw [E.step, E.empty, unit]
  simp

/- Semantic bridge: once the conditional result map is calibrated to the
  posterior factual quantity of the fixed root purpose, the abstract value is
  exactly the conditional expected Q(P*). -/
theorem prospectiveValue_is_conditional_pstar_Q
    {Purpose Action Outcome : Type} (pStar : Purpose)
    (M : ConditionalModel Action Outcome)
    (posteriorQ : Purpose → Action → Outcome → Nat)
    (calibrated : ∀ action outcome, M.q action outcome = posteriorQ pStar action outcome)
    (action : Action) :
    prospectiveValue M action =
      ((M.predicted action).map
        (fun pq : Nat × Outcome => pq.1 * posteriorQ pStar action pq.2)).sum := by
  have h : ∀ xs : List (Nat × Outcome),
      (xs.map (fun pq => pq.1 * M.q action pq.2)).sum =
        (xs.map (fun pq => pq.1 * posteriorQ pStar action pq.2)).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons pair rest ih =>
      cases pair with
      | mk weight outcome =>
        simp only [List.map_cons, List.sum_cons]
        rw [calibrated action outcome, ih]
  exact h (M.predicted action)

def conditionalExpectedQ {Purpose Action Outcome : Type}
    (pStar : Purpose) (M : ConditionalModel Action Outcome)
    (posteriorQ : Purpose → Action → Outcome → Nat) (action : Action) : Nat :=
  ((M.predicted action).map
    (fun pq : Nat × Outcome => pq.1 * posteriorQ pStar action pq.2)).sum

structure FirstOrderChoice (Purpose Action Outcome : Type) where
  pStar : Purpose
  model : ConditionalModel Action Outcome
  posteriorQ : Purpose → Action → Outcome → Nat
  calibrated : ∀ action outcome, model.q action outcome = posteriorQ pStar action outcome

/- Stage A: the pure-Q evaluator is applied to each action-indexed
distribution after its outcomes have been labeled with posterior factual Q.
This is the evaluator-representation theorem; it makes no claim about which
action is selected. -/
def pStarQMixture
    {Purpose Action Outcome : Type} (F : FirstOrderChoice Purpose Action Outcome)
    (action : Action) : List (Nat × Nat) :=
  (F.model.predicted action).map
    (fun pq => (pq.1, F.posteriorQ F.pStar action pq.2))

theorem evaluator_representation
    {Purpose Action Outcome : Type} (F : FirstOrderChoice Purpose Action Outcome)
    (E : PureQEvaluator) (action : Action) :
    E.value (pStarQMixture F action) =
      conditionalExpectedQ F.pStar F.model F.posteriorQ action := by
  rw [pureQ_value_eq_weighted_sum]
  simp only [mixtureValue, pStarQMixture, conditionalExpectedQ, List.map_map]
  rfl

theorem firstOrderChoice_value_is_conditional_Q
    {Purpose Action Outcome : Type} (F : FirstOrderChoice Purpose Action Outcome)
    (action : Action) :
    prospectiveValue F.model action =
      conditionalExpectedQ F.pStar F.model F.posteriorQ action := by
  exact prospectiveValue_is_conditional_pstar_Q F.pStar F.model
    F.posteriorQ F.calibrated action


/- Stage C: after stage A identifies the evaluator and stage B
(`d7_pairwise_exclusion`) excludes each strictly lower candidate, maximality
is only the set-theoretic description of the surviving selected action. -/

def normalizedConditionalQ
    {Purpose Action Outcome : Type} (F : FirstOrderChoice Purpose Action Outcome)
    (total : Nat) (positive : 0 < total) (action : Action) :
    WeightNormalization.Fraction :=
  WeightNormalization.normalize
    (conditionalExpectedQ F.pStar F.model F.posteriorQ action) total positive


theorem mixtureValue_is_weighted_sum
    (q : Nat → Nat) (mixture : List (Nat × Nat)) :
    mixtureValue q mixture =
      (mixture.map (fun pq => pq.1 * q pq.2)).sum := rfl

/- A point-mass conditional model is the deterministic special case. -/
theorem prospectiveValue_point_mass
    {Action Outcome : Type} (M : ConditionalModel Action Outcome)
    (a : Action) (q : Action → Outcome → Nat) (outcome : Outcome)
    (point : M.predicted a = [(1, outcome)]) (same : M.q = q) :
    prospectiveValue M a = q a outcome := by
  simp [prospectiveValue, point, same]

/- Deterministic 6/9 instance.  `false` denotes m₆ and `true` denotes m₉;
  the list is the represented means set, while only `selected` is actual. -/
def sixNine : ConditionalModel Bool Nat where
  candidates := [false, true]
  predicted := fun action => if action then [(1, 9)] else [(1, 6)]
  q := fun _ n => n

theorem sixNine_values :
    prospectiveValue sixNine false = 6 ∧
    prospectiveValue sixNine true = 9 := by
  simp [prospectiveValue, sixNine]


/- Regression witness for the superseded L-DEFR wording: a higher selection
likelihood alone allows a lower-valued means on a particular occasion. The
revised Paper II uses strict target-ordering for selected means instead. -/
def moreLikelyToSelectNine (weight : Bool → Nat) : Prop :=
  weight true > weight false

theorem higher_selection_likelihood_does_not_exclude_six :
    ∃ weight : Bool → Nat,
      moreLikelyToSelectNine weight ∧
      0 < weight false ∧
      StrictlyHigher sixNine true false := by
  refine ⟨fun action => if action then 2 else 1, ?_, ?_, ?_⟩
  · simp [moreLikelyToSelectNine]
  · decide
  · simp [StrictlyHigher, prospectiveValue, sixNine]

/- External limitation or implementation noise may change which means is
physically executed. The dominance theorem constrains `decision.selected`,
not `executed`. No claim about achievement follows from this record. -/
structure SelectionAndExecution {Action Outcome : Type}
    (M : ConditionalModel Action Outcome) where
  selected : Action
  executed : Action


def nineSelectedSixExecuted : SelectionAndExecution sixNine where
  selected := true
  executed := false

theorem nine_selected_can_fail_in_execution :
    nineSelectedSixExecuted.selected = true ∧
      nineSelectedSixExecuted.executed = false := by
  decide

end ATI.Reconstruction.ProspectiveDominance
