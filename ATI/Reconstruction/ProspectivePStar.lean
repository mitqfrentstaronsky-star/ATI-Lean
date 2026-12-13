import ATI.Reconstruction.FiniteProbabilityQ
import ATI.Reconstruction.PStarFactQuantity

/-! Conditional prospective evaluation of the fixed factual P* quantity. -/
namespace ATI.Reconstruction.ProspectivePStar

structure Branch (Action Outcome : Type) where
  action : Action
  outcome : Outcome
  weight : ℚ
  q : ℚ

def pointMass {Action Outcome : Type} (action : Action) (outcome : Outcome) (q : ℚ) :
    Branch Action Outcome :=
  { action := action, outcome := outcome, weight := 1, q := q }

def toMixture {Action Outcome : Type} (branches : List (Branch Action Outcome)) :
    FiniteProbabilityQ.Mixture :=
  ⟨branches.map (fun b => (b.weight, b.q))⟩

def value {Action Outcome : Type} (branches : List (Branch Action Outcome)) : ℚ :=
  FiniteProbabilityQ.expected (toMixture branches)

theorem value_empty {Action Outcome : Type} : value ([] : List (Branch Action Outcome)) = 0 :=
  rfl

theorem value_point_mass {Action Outcome : Type} (action : Action) (outcome : Outcome)
    (q : ℚ) : value [pointMass action outcome q] = q := by
  change FiniteProbabilityQ.expected ⟨[(1, q)]⟩ = q
  exact FiniteProbabilityQ.deterministic_expected q

theorem value_is_expected {Action Outcome : Type}
    (branches : List (Branch Action Outcome)) :
    value branches = FiniteProbabilityQ.expected (toMixture branches) := rfl

end ATI.Reconstruction.ProspectivePStar
