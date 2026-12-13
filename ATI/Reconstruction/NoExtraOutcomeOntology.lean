import ATI.Reconstruction.PurposeStructure

/-! No independent counterfactual ontology.

Counterfactual descriptions are required to range over the same outcome domain
as actual and represented predicted results.  This does not remove multiple
candidate actions; it prevents those candidates from being treated as objects
from additional worlds or an additional closure.
-/
namespace ATI.Reconstruction.NoExtraOutcomeOntology
open PurposeStructure

universe s t o
variable {State : Type s} {Token : Type t} {Outcome : Type o}
variable {M : Model State Token Outcome}

structure ClosedOutcomeDomain where
  domain : Outcome → Prop
  actual : State → Outcome
  actual_in_domain : ∀ state, domain (actual state)
  predicted_in_domain : ∀ state token, domain (M.predicts state token)
  exhaustive : ∀ outcome, domain outcome →
    (∃ state, outcome = actual state) ∨
    (∃ state token, outcome = M.predicts state token)

def SameDomainPredictions (D : ClosedOutcomeDomain (M := M)) : Prop :=
  ∀ state token, D.domain (M.predicts state token)

theorem predicted_results_have_no_extra_world
    (D : ClosedOutcomeDomain (M := M)) (state : State) (token : Token) :
    D.domain (M.predicts state token) :=
  D.predicted_in_domain state token

theorem domain_objects_are_actual_or_predicted
    (D : ClosedOutcomeDomain (M := M)) (outcome : Outcome) (inside : D.domain outcome) :
    (∃ state, outcome = D.actual state) ∨
    (∃ state token, outcome = M.predicts state token) :=
  D.exhaustive outcome inside

end ATI.Reconstruction.NoExtraOutcomeOntology
