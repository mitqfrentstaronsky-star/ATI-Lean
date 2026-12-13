import ATI.Reconstruction.WeightNormalization

namespace ATI.Reconstruction.EvidenceUpdate

/-- Finite rational likelihoods can be represented by common-denominator integer weights. -/
def posterior {Scenario : Type} (prior likelihood : Scenario → Nat) : Scenario → Nat :=
  fun s => prior s * likelihood s

def mass {Scenario : Type} (cases : List Scenario) (weight : Scenario → Nat) : Nat :=
  (cases.map weight).sum

def probability {Scenario : Type} (cases : List Scenario) (weight : Scenario → Nat)
    (positive : 0 < mass cases weight) (s : Scenario) : WeightNormalization.Fraction :=
  WeightNormalization.normalize (weight s) (mass cases weight) positive

theorem zero_likelihood_excluded {Scenario : Type} (prior likelihood : Scenario → Nat)
    (s : Scenario) (h : likelihood s = 0) : posterior prior likelihood s = 0 := by
  simp [posterior, h]

theorem supported_evidence_survives {Scenario : Type} (prior likelihood : Scenario → Nat)
    (s : Scenario) (hp : 0 < prior s) (hl : 0 < likelihood s) :
    0 < posterior prior likelihood s := Nat.mul_pos hp hl

theorem sequential_evidence_commutes {Scenario : Type}
    (prior first second : Scenario → Nat) :
    posterior (posterior prior first) second = posterior (posterior prior second) first := by
  funext s
  simp [posterior, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem uninformative_evidence_preserves_weights {Scenario : Type} (prior : Scenario → Nat) :
    posterior prior (fun _ => 1) = prior := by
  funext s
  simp [posterior]

/-- The normalized equal-support model assigns one half, without asserting two actual choices. -/
theorem equal_support_is_one_half (s : Bool) :
    probability [false, true] (fun _ => 1) (by decide) s =
      (⟨1, 2, by decide⟩ : WeightNormalization.Fraction) := rfl

end ATI.Reconstruction.EvidenceUpdate
