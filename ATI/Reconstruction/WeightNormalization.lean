import ATI.Reconstruction.FullInformationAudit

namespace ATI.Reconstruction.WeightNormalization

/-- Exact nonnegative fraction representation, with no truncating Nat division. -/
structure Fraction where
  numerator : Nat
  denominator : Nat
  positive : 0 < denominator

def LE (a b : Fraction) : Prop :=
  a.numerator * b.denominator ≤ b.numerator * a.denominator

def normalize (value total : Nat) (positive : 0 < total) : Fraction :=
  ⟨value, total, positive⟩

theorem normalization_preserves_and_reflects_order (a b total : Nat)
    (positive : 0 < total) :
    LE (normalize a total positive) (normalize b total positive) ↔ a ≤ b := by
  change a * total ≤ b * total ↔ a ≤ b
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h positive,
    fun h => Nat.mul_le_mul_right total h⟩

def FractionArgmax {Action : Type} (value : Action → Fraction) (a : Action) : Prop :=
  ∀ b, LE (value b) (value a)

theorem normalization_preserves_argmax {Action : Type}
    (value : Action → Nat) (total : Nat) (positive : 0 < total) (a : Action) :
    FractionArgmax (fun b => normalize (value b) total positive) a ↔
      SubjectiveEvaluation.Argmax value a := by
  constructor
  · intro h b
    exact (normalization_preserves_and_reflects_order _ _ _ positive).mp (h b)
  · intro h b
    exact (normalization_preserves_and_reflects_order _ _ _ positive).mpr (h b)

/-- Proportions expressed by cross products also cover a zero individual
weight; literal division by that weight would not be defined. -/
theorem normalization_preserves_ratio (a b p q total : Nat)
    (positive : 0 < total) :
    (a * total) * q = (b * total) * p ↔ a * q = b * p := by
  have left : (a * total) * q = (a * q) * total := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have right : (b * total) * p = (b * p) * total := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [left, right]
  exact ⟨Nat.eq_of_mul_eq_mul_right positive, fun h => congrArg (fun n => n * total) h⟩

theorem zero_total_cannot_be_normalized : ¬ (0 < (0 : Nat)) := by decide

end ATI.Reconstruction.WeightNormalization
