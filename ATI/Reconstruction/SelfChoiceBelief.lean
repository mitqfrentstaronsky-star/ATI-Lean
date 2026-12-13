import ATI.Reconstruction.ProspectiveChoice

/-! Epistemic diagnostic for the deterministic 6/9 case. There is one actual
history, but before selection the subject may assign weight to either history.
The mapping from selected action to actual history is deterministic, so the
belief weight of each history equals that of selecting its action. This model
does not assume or prove an expected-M choice rule. -/
namespace ATI.Reconstruction.SelfChoiceBelief

abbrev Action := ProspectiveChoice.Path

inductive HistoryTag where
  | wSix
  | wNine
  deriving DecidableEq

def historyOf : Action → HistoryTag
  | .six => .wSix
  | .nine => .wNine

structure Belief where
  sixWeight : Nat
  nineWeight : Nat
  denominator : Nat
  normalized : sixWeight + nineWeight = denominator
  positive : 0 < denominator
  actualChoice : Action

def actualHistory (B : Belief) : HistoryTag := historyOf B.actualChoice

def choiceWeight (B : Belief) : Action → Nat
  | .six => B.sixWeight
  | .nine => B.nineWeight

def historyWeight (B : Belief) : HistoryTag → Nat
  | .wSix => B.sixWeight
  | .wNine => B.nineWeight

theorem belief_of_history_equals_belief_of_own_choice
    (B : Belief) (a : Action) :
    historyWeight B (historyOf a) = choiceWeight B a := by
  cases a <;> rfl

theorem actual_history_is_exactly_one_branch (B : Belief) :
    (actualHistory B = .wSix ∧ actualHistory B ≠ .wNine) ∨
      (actualHistory B = .wNine ∧ actualHistory B ≠ .wSix) := by
  cases B with
  | mk sixWeight nineWeight denominator normalized positive actualChoice =>
    cases actualChoice <;> simp [actualHistory, historyOf]

/-- Pushing a belief over one's eventual choice through the deterministic
choice-to-history map preserves the expectation of ANY fixed history quantity.
This is epistemic bookkeeping, not an action-selection rule. -/
def expectedByHistory (B : Belief) (M : HistoryTag → Nat) : Nat :=
  historyWeight B .wSix * M .wSix + historyWeight B .wNine * M .wNine

def expectedByOwnChoice (B : Belief) (M : HistoryTag → Nat) : Nat :=
  choiceWeight B .six * M (historyOf .six) +
    choiceWeight B .nine * M (historyOf .nine)

theorem expectation_semantics_invariant_under_history_pushforward
    (B : Belief) (M : HistoryTag → Nat) :
    expectedByHistory B M = expectedByOwnChoice B M := rfl

/-- The numerator of subjective expected actual M; the denominator is common.
The values 6 and 9 describe the one history that will actually occur. -/
def expectedActualAmountNumerator (B : Belief) : Nat :=
  expectedByHistory B (fun h => match h with | .wSix => 6 | .wNine => 9)

def equalPrior (actualChoice : Action) : Belief where
  sixWeight := 1
  nineWeight := 1
  denominator := 2
  normalized := rfl
  positive := by decide
  actualChoice := actualChoice

theorem equal_prior_leaves_actual_choice_open :
    (equalPrior .six).sixWeight = (equalPrior .nine).sixWeight ∧
    (equalPrior .six).nineWeight = (equalPrior .nine).nineWeight ∧
    actualHistory (equalPrior .six) ≠ actualHistory (equalPrior .nine) := by
  decide

theorem equal_prior_expected_amount_is_same_for_either_actual_choice :
    expectedActualAmountNumerator (equalPrior .six) = 15 ∧
    expectedActualAmountNumerator (equalPrior .nine) = 15 := by
  decide

/-- An equal prior does not reveal which terminal choice will be actual.
Additional decision structure is required to close the self-reference loop. -/
theorem equal_prior_cannot_predict_own_choice_from_weights_alone :
    ¬ ∃ selector : Nat → Nat → Action,
      ∀ actualChoice,
        selector (equalPrior actualChoice).sixWeight
          (equalPrior actualChoice).nineWeight = actualChoice := by
  rintro ⟨selector, correct⟩
  have six := correct ProspectiveChoice.Path.six
  have nine := correct ProspectiveChoice.Path.nine
  have impossible : (ProspectiveChoice.Path.six : Action) = .nine := by
    calc
      ProspectiveChoice.Path.six = selector 1 1 := by simpa [equalPrior] using six.symm
      _ = ProspectiveChoice.Path.nine := by simpa [equalPrior] using nine
  cases impossible

/-! If the system can revise its own choice distribution before the terminal
choice, expected S for the unique actual history is a linear objective. The
following facts are the concrete 6/9 consequence of expected-M optimality. -/

theorem expected_actual_amount_bounded_by_nine
    (B : Belief) (normalized : B.sixWeight + B.nineWeight = B.denominator) :
    expectedActualAmountNumerator B ≤ 9 * B.denominator := by
  simp [expectedActualAmountNumerator, expectedByHistory, historyWeight]
  omega

theorem all_nine_distribution_is_expected_optimal
    (B : Belief) (allNine : B.sixWeight = 0)
    (normalized : B.nineWeight = B.denominator) :
    expectedActualAmountNumerator B = 9 * B.denominator := by
  simp [expectedActualAmountNumerator, expectedByHistory, historyWeight,
    allNine, normalized, Nat.mul_comm]

theorem strict_expected_loss_from_positive_six_weight
    (B : Belief) (normalized : B.sixWeight + B.nineWeight = B.denominator)
    (sixPositive : 0 < B.sixWeight) :
    expectedActualAmountNumerator B < 9 * B.denominator := by
  simp [expectedActualAmountNumerator, expectedByHistory, historyWeight]
  omega

end ATI.Reconstruction.SelfChoiceBelief
