import ATI.Reconstruction.FirstOrderPolicyD7
import ATI.Reconstruction.PurposeT19

/-! T19's *actual* governance theorem is consumed here. The policy
representation and local adjustability remain explicit; T19 does not assert
either a probabilistic policy or an expected-Q ordering. -/
namespace ATI.Reconstruction.FirstOrderPolicyT19

open FirstOrderPolicy FirstOrderPolicyD7 PurposeStructure

variable {State Goal Index Point Event Value Token Means Reference : Type*}
variable [Fintype Means] [DecidableEq Means]
variable {A : Facts.Frame State Goal Index Point}
variable {stateAt : Index → State} {horizon : Index → Prop}

theorem t19_governed_policy_support_subset_argmax
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (M : Model State Token State) (meaning : PurposeT19.RootMeaning K M)
    (C : Magnitude.Carrier Value) (weight : Event → Value)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
        C.lt C.zero (weight event))
    (N : Normative.Layer State)
    (rules : T19.SourceRules A N (HistoricalClosure.achievementSpan K) stateAt horizon)
    (x y : State) (highest : D16.RootPossibilityNorm A N x)
    (roots : List (HistoricalClosure.Selected A stateAt horizon))
    (nonempty : roots ≠ []) (complete : ∀ root, root ∈ roots)
    (Rfl : ContentReflection.Reflection State Goal) (star : Goal)
    (content : Normative.Equivalent (Rfl.targetContent star)
      (FiniteClosureContent.FullAmountReached
        (HistoricalClosure.closureFrame K) C weight events))
    (recognized : Rfl.recognizes x star)
    (completed : T19.CompletedIndependentReflection A
      (HistoricalClosure.achievementSpan K) stateAt horizon Rfl x y)
    (Reg : PurposeSelfReference.Registry M Goal Reference)
    (D : PurposeSelfReference.RegisteredD7Purpose A Reg)
    (same_object : Reg.purpose star =
      PurposeT19.numericPurpose K M meaning C weight events positive)
    (feasible : Means → Prop) (adjust : PolicyAdjustability feasible)
    (π : ChoicePolicy Means)
    (representation : PolicyDecisionRepresentation
      (PurposeT19.numericPurpose K M meaning C weight events positive)
      y feasible adjust π)
    (q : Means → ℚ)
    (fidelity : PolicyValueFidelity feasible adjust
      (policyDominanceOfGoverns representation) q)
    (supported : Supported π feasible) (m : Means)
    (positiveMass : 0 < π.weight m) : MaximalMeans feasible q m := by
  obtain ⟨_, _, _, _, hGov, _⟩ :=
    PurposeT19.t19_numeric_governs_after_registered_reflection
      K M meaning C weight events positive N rules x y highest roots
      nonempty complete Rfl star content recognized completed Reg D same_object
  exact FirstOrderPolicyD7.governed_policy_support_subset_argmax
    representation hGov q fidelity supported m positiveMass

theorem t19_governed_unique_max_probability_one
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (M : Model State Token State) (meaning : PurposeT19.RootMeaning K M)
    (C : Magnitude.Carrier Value) (weight : Event → Value)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
        C.lt C.zero (weight event))
    (N : Normative.Layer State)
    (rules : T19.SourceRules A N (HistoricalClosure.achievementSpan K) stateAt horizon)
    (x y : State) (highest : D16.RootPossibilityNorm A N x)
    (roots : List (HistoricalClosure.Selected A stateAt horizon))
    (nonempty : roots ≠ []) (complete : ∀ root, root ∈ roots)
    (Rfl : ContentReflection.Reflection State Goal) (star : Goal)
    (content : Normative.Equivalent (Rfl.targetContent star)
      (FiniteClosureContent.FullAmountReached
        (HistoricalClosure.closureFrame K) C weight events))
    (recognized : Rfl.recognizes x star)
    (completed : T19.CompletedIndependentReflection A
      (HistoricalClosure.achievementSpan K) stateAt horizon Rfl x y)
    (Reg : PurposeSelfReference.Registry M Goal Reference)
    (D : PurposeSelfReference.RegisteredD7Purpose A Reg)
    (same_object : Reg.purpose star =
      PurposeT19.numericPurpose K M meaning C weight events positive)
    (feasible : Means → Prop) (adjust : PolicyAdjustability feasible)
    (π : ChoicePolicy Means)
    (representation : PolicyDecisionRepresentation
      (PurposeT19.numericPurpose K M meaning C weight events positive)
      y feasible adjust π)
    (q : Means → ℚ)
    (fidelity : PolicyValueFidelity feasible adjust
      (policyDominanceOfGoverns representation) q)
    (supported : Supported π feasible)
    (best : Means) (best_ok : feasible best)
    (unique : ∀ m, feasible m → m ≠ best → q m < q best) :
    π.weight best = 1 := by
  obtain ⟨_, _, _, _, hGov, _⟩ :=
    PurposeT19.t19_numeric_governs_after_registered_reflection
      K M meaning C weight events positive N rules x y highest roots
      nonempty complete Rfl star content recognized completed Reg D same_object
  exact FirstOrderPolicyD7.governed_unique_max_probability_one
    representation hGov q fidelity supported best best_ok unique

/-- The integrated 6/9 corollary consumes T19's actual governance result.
Local policy adjustability and faithful D7 policy representation remain named
premises; neither is silently derived from T19. -/
theorem t19_six_nine_selects_nine_with_probability_one
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (M : Model State Token State) (meaning : PurposeT19.RootMeaning K M)
    (C : Magnitude.Carrier Value) (weight : Event → Value)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
        C.lt C.zero (weight event))
    (N : Normative.Layer State)
    (rules : T19.SourceRules A N (HistoricalClosure.achievementSpan K) stateAt horizon)
    (x y : State) (highest : D16.RootPossibilityNorm A N x)
    (roots : List (HistoricalClosure.Selected A stateAt horizon))
    (nonempty : roots ≠ []) (complete : ∀ root, root ∈ roots)
    (Rfl : ContentReflection.Reflection State Goal) (star : Goal)
    (content : Normative.Equivalent (Rfl.targetContent star)
      (FiniteClosureContent.FullAmountReached
        (HistoricalClosure.closureFrame K) C weight events))
    (recognized : Rfl.recognizes x star)
    (completed : T19.CompletedIndependentReflection A
      (HistoricalClosure.achievementSpan K) stateAt horizon Rfl x y)
    (Reg : PurposeSelfReference.Registry M Goal Reference)
    (D : PurposeSelfReference.RegisteredD7Purpose A Reg)
    (same_object : Reg.purpose star =
      PurposeT19.numericPurpose K M meaning C weight events positive)
    (V : PureQEvaluator)
    (adjust : PolicyAdjustability (fun _ : Bool => True))
    (π : ChoicePolicy Bool)
    (representation : PolicyDecisionRepresentation
      (PurposeT19.numericPurpose K M meaning C weight events positive)
      y (fun _ : Bool => True) adjust π)
    (fidelity : PolicyValueFidelity (fun _ : Bool => True) adjust
      (policyDominanceOfGoverns representation)
      (qhat V sixNineOutcomeModel)) :
    π.weight true = 1 := by
  have values := six_nine_conditional_values V
  have unique : ∀ m : Bool, True → m ≠ true →
      qhat V sixNineOutcomeModel m < qhat V sixNineOutcomeModel true := by
    intro m _ different
    cases m with
    | false => rw [values.1, values.2]; norm_num
    | true => exact False.elim (different rfl)
  exact t19_governed_unique_max_probability_one
    K M meaning C weight events positive N rules x y highest roots
    nonempty complete Rfl star content recognized completed Reg D same_object
    (fun _ : Bool => True) adjust π representation
    (qhat V sixNineOutcomeModel) fidelity
    (by intro _ _; trivial) true (by trivial) unique

end ATI.Reconstruction.FirstOrderPolicyT19
