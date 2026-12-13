import ATI.Reconstruction.PurposeStructure
import ATI.Reconstruction.DecisionTimePossibility

/-! Same-domain bridge for normative pre-choice evaluation.

Counterfactual means are represented by the same `Outcome` type as actual
states.  The bridge does not add alternate worlds: it requires one fixed target
predicate on that shared domain.  Normative priority is expressed by keeping
the target fixed while evaluating every represented result.
-/
namespace ATI.Reconstruction.SameDomainPurposeBridge

universe s t o
open PurposeStructure

variable {State : Type s} {Token : Type t} {Outcome : Type o}
variable {M : Model State Token Outcome}

structure FixedTargetBridge (P : Purpose M) where
  /-- The purpose is evaluated on the same outcome domain returned by predicts. -/
  target : Outcome → Prop
  fixed : ∀ outcome, P.target outcome ↔ target outcome

def NormativelyPrecedesChoice (P : Purpose M) (B : FixedTargetBridge P) : Prop :=
  ∀ x token, M.present x token → B.target (M.predicts x token)

theorem fixed_target_evaluates_same_domain
    (P : Purpose M) (B : FixedTargetBridge P) (x : State) (token : Token) :
    P.target (M.predicts x token) ↔ B.target (M.predicts x token) :=
  B.fixed _

structure TwoResultBridge (P : Purpose M) where
  target : Outcome → Prop
  fixed : ∀ outcome, P.target outcome ↔ target outcome
  first : Outcome
  second : Outcome
  first_satisfies : target first
  second_fails : ¬ target second

theorem first_result_satisfies_fixed_purpose
    (P : Purpose M) (B : TwoResultBridge P) : P.target B.first :=
  (B.fixed _).mpr B.first_satisfies

theorem second_result_fails_fixed_purpose
    (P : Purpose M) (B : TwoResultBridge P) : ¬ P.target B.second := by
  intro h
  exact B.second_fails ((B.fixed _).mp h)

/- The bridge is deliberately conditional: no field asserts that the second
result is physically impossible.  It only records its failure under the same
fixed target while both results inhabit one Outcome domain. -/
theorem normative_exclusion_from_same_domain_bridge
    (P : Purpose M) (B : TwoResultBridge P) (selected : Outcome)
    (compliant : P.target selected) :
    selected ≠ B.second := by
  intro same
  apply B.second_fails
  rw [← same]
  exact (B.fixed _).mp compliant

end ATI.Reconstruction.SameDomainPurposeBridge
