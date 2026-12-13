import ATI.Reconstruction.ProspectiveDominance
import ATI.Reconstruction.BeliefModel
import ATI.Reconstruction.EvidenceUpdate

/-! Fact-responsive first-order interface.

Bayesian conditionalization changes the finite epistemic weights while the root
purpose remains fixed.  This is the update layer required by the Word guide;
it does not claim automatic convergence or identify represented cases with
additional actual histories.
-/
namespace ATI.Reconstruction.FactResponsiveProspective

open BeliefModel

structure BinaryOpenSupport where
  positiveWeight : Nat
  complementWeight : Nat
  positive : 0 < positiveWeight
  complement_positive : 0 < complementWeight

def binaryProbability (B : BinaryOpenSupport) :
    WeightNormalization.Fraction :=
  WeightNormalization.normalize B.positiveWeight
    (B.positiveWeight + B.complementWeight)
    (Nat.add_pos_left B.positive B.complementWeight)

theorem binaryProbability_positive (B : BinaryOpenSupport) :
    0 < (binaryProbability B).numerator := by
  simpa [binaryProbability, WeightNormalization.normalize] using B.positive

theorem binaryProbability_below_one (B : BinaryOpenSupport) :
    (binaryProbability B).numerator < (binaryProbability B).denominator := by
  simpa [binaryProbability, WeightNormalization.normalize] using
    (Nat.lt_add_of_pos_right (n := B.positiveWeight)
      B.complement_positive)

structure BinaryLikelihood where
  positiveLikelihood : Nat
  complementLikelihood : Nat
  positive : 0 < positiveLikelihood
  complement_positive : 0 < complementLikelihood

def updateBinary (B : BinaryOpenSupport) (L : BinaryLikelihood) :
    BinaryOpenSupport where
  positiveWeight := B.positiveWeight * L.positiveLikelihood
  complementWeight := B.complementWeight * L.complementLikelihood
  positive := Nat.mul_pos B.positive L.positive
  complement_positive := Nat.mul_pos B.complement_positive L.complement_positive

theorem updateBinary_preserves_open_support
    (B : BinaryOpenSupport) (L : BinaryLikelihood) :
    0 < (updateBinary B L).positiveWeight ∧
    0 < (updateBinary B L).complementWeight :=
  ⟨(updateBinary B L).positive, (updateBinary B L).complement_positive⟩

structure UpdateState (Purpose Scenario : Type) where
  pStar : Purpose
  belief : State Scenario
  likelihood : Scenario → Nat
  positive : 0 < (belief.cases.map
    (fun s => belief.weight s * likelihood s)).sum

def posterior (U : UpdateState Purpose Scenario) : State Scenario :=
  BeliefModel.update U.belief U.likelihood U.positive

/-- Carry the fixed root purpose into the posterior state. -/
def advance (U : UpdateState Purpose Scenario) : Purpose × State Scenario :=
  (U.pStar, posterior U)

theorem posterior_preserves_case_domain
    (U : UpdateState Purpose Scenario) :
    (posterior U).cases = U.belief.cases := rfl

theorem posterior_preserves_root_purpose
    (U : UpdateState Purpose Scenario) : (advance U).1 = U.pStar := rfl

theorem positive_support_survives_update
    {Purpose Scenario : Type} (U : UpdateState Purpose Scenario)
    (s : Scenario) (prior_positive : 0 < U.belief.weight s)
    (likelihood_positive : 0 < U.likelihood s) :
    0 < (posterior U).weight s := by
  exact EvidenceUpdate.supported_evidence_survives
    U.belief.weight U.likelihood s prior_positive likelihood_positive

theorem sequential_updates_commute
    {Scenario : Type} (prior first second : Scenario → Nat) :
    EvidenceUpdate.posterior (EvidenceUpdate.posterior prior first) second =
      EvidenceUpdate.posterior (EvidenceUpdate.posterior prior second) first :=
  EvidenceUpdate.sequential_evidence_commutes prior first second

end ATI.Reconstruction.FactResponsiveProspective
