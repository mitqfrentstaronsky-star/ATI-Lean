import ATI.Reconstruction.FirstOrderPolicy
import ATI.Reconstruction.PurposeStructure

/-! The old `Governs` projection sees selected tokens but not policy formation.
This explicit representation interface connects the selected policy to one of
those tokens and represents the *constitutive* full-D7 strict-direction clause
at policy level. `d7_strict_direction` is not an extra expected-value norm, but
a concrete decision must still witness this full D7 role: thin `Governs` alone
does not supply it. No value maximization or ArgMax result is assumed here. -/
namespace ATI.Reconstruction.FirstOrderPolicyD7

open FirstOrderPolicy PurposeStructure

variable {State Token Outcome Means : Type*}
variable [Fintype Means] [DecidableEq Means]
variable {M : Model State Token Outcome}

structure PolicyDecisionRepresentation
    (P : Purpose M) (x : State)
    (feasible : Means → Prop) (adjust : PolicyAdjustability feasible)
    (π : ChoicePolicy Means) where
  goal : D7Action.Goal Outcome
  decision : D7Action.Decision (ChoicePolicy Means) Outcome
  same_target : ∀ outcome, goal.target outcome ↔ P.target outcome
  selected_eq : decision.selected = π
  selected_token : Token
  token_selected : M.selected x selected_token
  selected_condition_faithful :
    goal.condition (decision.predicted π) ↔
      P.condition x (M.predicts x selected_token)
  accessible_represented : ∀ π', adjust.accessible π π' →
    decision.represented π'
  advances : ChoicePolicy Means → ChoicePolicy Means → Prop
  d7_strict_direction : ∀ higher lower,
    decision.represented higher → decision.represented lower →
      advances higher lower → decision.selected ≠ lower

/-- The prerequisite component of full D7 is obtained from the very same
numeric purpose's `Governs`, not from a historical-root family. -/
def full_d7_of_governs
    {P : Purpose M} {x : State} {feasible : Means → Prop}
    {adjust : PolicyAdjustability feasible} {π : ChoicePolicy Means}
    (R : PolicyDecisionRepresentation P x feasible adjust π)
    (hGov : Governs P x) :
    D7Action.PurposeDominance R.goal R.decision where
  respects_condition := by
    change R.goal.condition (R.decision.predicted R.decision.selected)
    rw [R.selected_eq]
    exact R.selected_condition_faithful.mpr
      (selected_preserves_condition P x hGov R.selected_token R.token_selected)
  advances := R.advances
  strict_direction := R.d7_strict_direction

/-- A D7 policy-formation interpretation of an actual governing purpose.
`final` names the represented current policy; it does not assert maximality. -/
def policyDominanceOfGoverns
    {P : Purpose M} {x : State} {feasible : Means → Prop}
    {adjust : PolicyAdjustability feasible} {π : ChoicePolicy Means}
    (R : PolicyDecisionRepresentation P x feasible adjust π) :
    PolicyDominance feasible adjust where
  final := fun current => current = π ∧ Governs P x
  advances := R.advances
  strict_direction := by
    intro current revised hfinal access advance
    let d7 := full_d7_of_governs R hfinal.2
    have current_eq : current = π := hfinal.1
    subst current
    have represented_current : R.decision.represented π := by
      simpa only [R.selected_eq] using R.decision.selected_represented
    have horder : d7.advances revised π := by
      change R.advances revised π
      exact advance
    have excluded := d7.strict_direction revised π
      (R.accessible_represented revised access) represented_current horder
    exact excluded R.selected_eq

theorem governed_policy_support_subset_argmax
    {P : Purpose M} {x : State} {feasible : Means → Prop}
    {adjust : PolicyAdjustability feasible} {π : ChoicePolicy Means}
    (R : PolicyDecisionRepresentation P x feasible adjust π)
    (hGov : Governs P x) (q : Means → ℚ)
    (F : PolicyValueFidelity feasible adjust (policyDominanceOfGoverns R) q)
    (supported : Supported π feasible) (m : Means)
    (positive : 0 < π.weight m) : MaximalMeans feasible q m :=
  FirstOrderPolicy.governed_policy_support_subset_argmax
    feasible q adjust (policyDominanceOfGoverns R) F π
    ⟨rfl, hGov⟩ supported m positive

theorem governed_unique_max_probability_one
    {P : Purpose M} {x : State} {feasible : Means → Prop}
    {adjust : PolicyAdjustability feasible} {π : ChoicePolicy Means}
    (R : PolicyDecisionRepresentation P x feasible adjust π)
    (hGov : Governs P x) (q : Means → ℚ)
    (F : PolicyValueFidelity feasible adjust (policyDominanceOfGoverns R) q)
    (supported : Supported π feasible)
    (best : Means) (best_ok : feasible best)
    (unique : ∀ m, feasible m → m ≠ best → q m < q best) :
    π.weight best = 1 :=
  FirstOrderPolicy.governed_policy_unique_max_probability_one
    feasible q adjust (policyDominanceOfGoverns R) F π
    ⟨rfl, hGov⟩ supported best best_ok unique

namespace Countermodel

/-- The old necessary-condition projection can govern a token while a wholly
separate stochastic policy still gives an inferior means positive mass. This
is why `Governs` alone cannot supply `PolicyDecisionRepresentation`. -/
def bareModel : Model Unit Bool Unit where
  present := fun _ _ => True
  predicts := fun _ _ => ()
  selected := fun _ _ => True
  selected_present := by intro _ _ _; trivial

def barePurpose : Purpose bareModel where
  target := fun _ => True
  condition := fun _ _ => True
  necessary := by intro _ _ _; trivial
  directs := fun _ _ => True
  evaluation := by intro _ _ _; simp

theorem governs_but_inferior_policy_mass_is_possible
    (V : PureQEvaluator) :
    Governs barePurpose () ∧
      ∃ π : ChoicePolicy Bool,
        0 < π.weight false ∧
        qhat V sixNineOutcomeModel false < qhat V sixNineOutcomeModel true := by
  constructor
  · intro _ _; trivial
  · exact conditional_model_alone_allows_inferior_policy_mass V

end Countermodel

end ATI.Reconstruction.FirstOrderPolicyD7
