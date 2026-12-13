import ATI.Reconstruction.ProspectiveDominance
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A first-order, actualist prospective-policy layer.  All entries in an
`OutcomeModel` are present epistemic representations of the *one* eventual
factual Q.  None is an alternative actual history.  Policy weights are a
different type of probability: they describe the decision mechanism, not
belief about an unresolved proposition or a prediction of one's own choice.

`PolicyAdjustability` is a structural capability.  `PolicyDominance` below is
an explicit D7-to-policy-formation interface, not a theorem of the existing
necessary-condition-only `PurposeStructure.Governs` definition. -/
namespace ATI.Reconstruction.FirstOrderPolicy

variable {Means : Type*} [Fintype Means] [DecidableEq Means]

/-- An epistemic probability for a proposition, separately typed from policies. -/
structure PropositionProbability where
  value : ℚ
  nonnegative : 0 ≤ value
  atMostOne : value ≤ 1

/-- The conditional distribution of represented eventual factual Q, given a means. -/
structure OutcomeModel (Means : Type*) where
  branches : Means → List (ℚ × ℚ)
  nonnegative : ∀ m p q, (p, q) ∈ branches m → 0 ≤ p
  normalized : ∀ m, ((branches m).map Prod.fst).sum = 1

/-- Non-dogmatism is conditional on unresolved factual content.  It does not
constrain choice-policy weights. -/
structure OpenEpistemicSupport (Fact : Type*) where
  probability : Fact → PropositionProbability
  unresolved : Fact → Prop
  unresolved_complement : Fact → Prop
  positive_if_unresolved : ∀ φ, unresolved φ → 0 < (probability φ).value
  below_one_if_both_unresolved : ∀ φ,
    unresolved φ → unresolved_complement φ → (probability φ).value < 1

/-- Weak factual corrigibility: recognized, decision-relevant conflict blocks
unchanged authority of the old representation. No truth, learning cost, or
optimal revision is asserted. -/
structure FactualCorrigibility (Model : Type*) where
  recognizedRelevantConflict : Model → Prop
  authoritative : Model → Prop
  unchangedAfterRecognition : Model → Prop
  conflict_blocks_unchanged_authority : ∀ model,
    recognizedRelevantConflict model →
      ¬ (unchangedAfterRecognition model ∧ authoritative model)

/-- A pure-Q evaluator. `scale` and `append` are finite mixture consistency;
`certainty` is calibration on a point mass. `invariant` makes branch labels and
splittings immaterial when they induce the same finite Q distribution. -/
structure PureQEvaluator where
  value : List (ℚ × ℚ) → ℚ
  empty : value [] = 0
  certainty : ∀ q, value [(1, q)] = q
  scale : ∀ p q, value [(p, q)] = p * value [(1, q)]
  append : ∀ xs ys, value (xs ++ ys) = value xs + value ys
  invariant : ∀ xs ys,
    (∀ q, ((xs.filter (fun pair => pair.2 = q)).map Prod.fst).sum =
      ((ys.filter (fun pair => pair.2 = q)).map Prod.fst).sum) →
    value xs = value ys

/-- The expectation equation is derived from calibration and finite mixture
consistency; it is not a rational-choice or ArgMax definition. -/
theorem pureQEvaluator_eq_expectation (V : PureQEvaluator)
    (xs : List (ℚ × ℚ)) :
    V.value xs = (xs.map (fun pair => pair.1 * pair.2)).sum := by
  induction xs with
  | nil => simpa using V.empty
  | cons pair rest ih =>
      cases pair with
      | mk p q =>
          rw [show (p, q) :: rest = [(p, q)] ++ rest from rfl,
            V.append, V.scale, V.certainty, ih]
          simp

/-- F1: action-conditioned estimate of the same eventual factual Q. -/
def qhat (V : PureQEvaluator) (B : OutcomeModel Means) (m : Means) : ℚ :=
  V.value (B.branches m)

theorem qhat_eq_conditional_expectedQ (V : PureQEvaluator)
    (B : OutcomeModel Means) (m : Means) :
    qhat V B m = ((B.branches m).map (fun pair => pair.1 * pair.2)).sum :=
  pureQEvaluator_eq_expectation V (B.branches m)

/-- A coverage/fidelity interface about what the current model includes, not
a claim that its forecasts are factually correct. -/
structure PStarCompleteEstimate (Means : Type*) where
  representedFeasible : Means → Prop
  coversKnownRelevantConsequences : Means → Prop
  complete_if_feasible : ∀ m, representedFeasible m →
    coversKnownRelevantConsequences m

def StrictlyBetter (V : PureQEvaluator) (B : OutcomeModel Means)
    (higher lower : Means) : Prop := qhat V B lower < qhat V B higher

/-- A *choice-policy* distribution, distinct from epistemic probabilities. -/
structure ChoicePolicy (Means : Type*) [Fintype Means] where
  weight : Means → ℚ
  nonnegative : ∀ m, 0 ≤ weight m
  normalized : (∑ m, weight m) = 1

def Supported (π : ChoicePolicy Means) (feasible : Means → Prop) : Prop :=
  ∀ m, 0 < π.weight m → feasible m

/-- Local transfer changes only two policy weights. -/
def transferWeight (π : ChoicePolicy Means) (low high : Means) (ε : ℚ)
    (m : Means) : ℚ :=
  π.weight m + (if m = high then ε else 0) - (if m = low then ε else 0)

theorem transfer_weight_sum (π : ChoicePolicy Means) (low high : Means)
    (ε : ℚ) : (∑ m, transferWeight π low high ε m) = 1 := by
  simp only [transferWeight, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [π.normalized]

/-- A normalised, feasible local transfer is available; this is a structural
capability, not a consequence of T19 or of D7. -/
structure PolicyAdjustability (feasible : Means → Prop) where
  accessible : ChoicePolicy Means → ChoicePolicy Means → Prop
  local_transfer : ∀ π low high ε,
    low ≠ high → feasible low → feasible high → Supported π feasible →
    0 < ε → ε ≤ π.weight low →
    ∃ π' : ChoicePolicy Means,
      accessible π π' ∧ Supported π' feasible ∧
      (∀ m, π'.weight m = transferWeight π low high ε m)

def policyValue (q : Means → ℚ) (π : ChoicePolicy Means) : ℚ :=
  ∑ m, π.weight m * q m

/-- The policy mixture is still an evaluation of the same Q. -/
theorem policy_value_eq_pureQ_mixture (V : PureQEvaluator)
    (q : Means → ℚ) (π : ChoicePolicy Means) :
    V.value ((Finset.univ.toList).map (fun m => (π.weight m, q m))) =
      policyValue q π := by
  rw [pureQEvaluator_eq_expectation]
  simp [policyValue, Function.comp_def]

theorem transfer_policy_value (q : Means → ℚ) (π : ChoicePolicy Means)
    (low high : Means) (ε : ℚ)
    (π' : ChoicePolicy Means)
    (htransfer : ∀ m, π'.weight m = transferWeight π low high ε m) :
    policyValue q π' = policyValue q π + ε * (q high - q low) := by
  simp only [policyValue, htransfer, transferWeight]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp
  ring

theorem transfer_to_strictly_better_increases_policy_value
    (q : Means → ℚ) (π π' : ChoicePolicy Means) (low high : Means)
    (ε : ℚ) (positive : 0 < ε) (better : q low < q high)
    (htransfer : ∀ m, π'.weight m = transferWeight π low high ε m) :
    policyValue q π < policyValue q π' := by
  rw [transfer_policy_value q π low high ε π' htransfer]
  have gain : 0 < ε * (q high - q low) := mul_pos positive (sub_pos.mpr better)
  linarith


def MaximalMeans (feasible : Means → Prop) (q : Means → ℚ)
    (m : Means) : Prop := feasible m ∧ ∀ other, feasible other → q other ≤ q m


/-- The deterministic 6/9 conditional representations concern possible
values of the one eventual factual Q, not two actual histories. -/
def sixNineOutcomeModel : OutcomeModel Bool where
  branches := fun m => if m then [(1, 9)] else [(1, 6)]
  nonnegative := by
    intro m p q hp
    cases m <;> simp at hp <;> rcases hp with ⟨rfl, rfl⟩ <;> norm_num
  normalized := by
    intro m
    cases m <;> simp

theorem six_nine_conditional_values (V : PureQEvaluator) :
    qhat V sixNineOutcomeModel false = 6 ∧
    qhat V sixNineOutcomeModel true = 9 := by
  constructor <;> simp [qhat, sixNineOutcomeModel, V.certainty]


/-- Countermodel boundary: coherent conditional predictions alone do not
constrain an ungoverned policy. No adjustability or D7 conclusion is assumed. -/
theorem conditional_model_alone_allows_inferior_policy_mass
    (V : PureQEvaluator) :
    ∃ π : ChoicePolicy Bool,
      0 < π.weight false ∧
      qhat V sixNineOutcomeModel false < qhat V sixNineOutcomeModel true := by
  let π : ChoicePolicy Bool := {
    weight := fun _ => 1 / 2
    nonnegative := by intro _; norm_num
    normalized := by simp
  }
  refine ⟨π, by norm_num, ?_⟩
  have h := six_nine_conditional_values V
  rw [h.1, h.2]
  norm_num

/-- A represented Q prediction may differ from the single actual factual Q.
This alone carries no verdict about rationality at decision time. -/
theorem coherent_prediction_can_be_factually_wrong (V : PureQEvaluator) :
    ∃ actualFactualQ : ℚ,
      actualFactualQ ≠ qhat V sixNineOutcomeModel true := by
  refine ⟨0, ?_⟩
  rw [(six_nine_conditional_values V).2]
  norm_num

/-- A non-dogmatic epistemic state and a Dirac *final choice policy* coexist. -/
theorem epistemic_open_support_with_deterministic_policy :
    ∃ (E : OpenEpistemicSupport Bool) (π : ChoicePolicy Bool),
      (E.probability true).value = (1 / 2 : ℚ) ∧ π.weight true = 1 := by
  let E : OpenEpistemicSupport Bool := {
    probability := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
    unresolved := fun _ => True
    unresolved_complement := fun _ => True
    positive_if_unresolved := by intro _ _; norm_num
    below_one_if_both_unresolved := by intro _ _ _; norm_num
  }
  let π : ChoicePolicy Bool := {
    weight := fun m => if m then 1 else 0
    nonnegative := by intro m; cases m <;> simp
    normalized := by simp
  }
  exact ⟨E, π, rfl, rfl⟩


end ATI.Reconstruction.FirstOrderPolicy
