import ATI.Reconstruction.MetaReflectionStopping

namespace ATI.Reconstruction.MetaReflectionBounds

open MetaReflectionStopping

/-- Compose bounds for a finite window decomposition. The supplied identity
expresses additivity of the window values, with no independence condition. -/
theorem bounds_of_blocks {Block : Type*} (blocks : Finset Block)
    (value : ℚ) (part lower upper : Block → ℚ)
    (additive : value = ∑ j ∈ blocks, part j)
    (valid : ∀ j ∈ blocks, lower j ≤ part j ∧ part j ≤ upper j) :
    (∑ j ∈ blocks, lower j) ≤ value ∧ value ≤ ∑ j ∈ blocks, upper j := by
  rw [additive]
  exact ⟨Finset.sum_le_sum (fun j hj => (valid j hj).1),
    Finset.sum_le_sum (fun j hj => (valid j hj).2)⟩

/-- One candidate is certified strictly better when its lower endpoint
exceeds the other candidate's upper endpoint. -/
theorem strict_order_of_bounds {Means : Type*} (value lower upper : Means → ℚ)
    (valid : ∀ m, lower m ≤ value m ∧ value m ≤ upper m)
    (a b : Means) (separated : upper b < lower a) :
    value b < value a :=
  ((valid b).2.trans_lt separated).trans_le (valid a).1

/-- If every genuine strict gap exceeds the two relevant approximation
errors, interval comparisons recover the complete strict order. -/
theorem strict_order_iff_separated {Means : Type*}
    (value lower upper : Means → ℚ)
    (valid : ∀ m, lower m ≤ value m ∧ value m ≤ upper m)
    (resolved : ∀ a b, value b < value a →
      (value a - lower a) + (upper b - value b) < value a - value b)
    (a b : Means) : upper b < lower a ↔ value b < value a := by
  refine ⟨strict_order_of_bounds value lower upper valid a b, ?_⟩
  intro h
  linarith [resolved a b h]

/-- Reuse a rule at any state that still satisfies its recorded applicability
condition. The proof of validity is established once for all such states. -/
theorem reuse_strict_certificate {State Strategy : Type*}
    (applicable : State → Prop) (value : State → Strategy → ℚ)
    (act : State → Strategy) (continues : State → Strategy → Prop)
    (lower upper : ℚ)
    (recorded : ∀ s, applicable s → lower ≤ value s (act s) ∧
      ∀ p, continues s p → value s p ≤ upper)
    (separated : upper < lower) {s : State} (current : applicable s) :
    ∀ p, continues s p → value s p - value s (act s) ≤ -(lower - upper) ∧
      value s p < value s (act s) := by
  obtain ⟨hLower, hUpper⟩ := recorded s current
  exact margin_of_separated_bounds (value s) (act s) (continues s)
    upper lower hUpper hLower (by simp [separatedBounds, separated])

/-- Current intervals certify the immediate action against all competing
actions in the family. A uniform net loss then rules out every learning plan,
including its downstream effects. -/
theorem sufficient_information {Action Plan : Type*}
    (value lower upper : Action → ℚ) (act : Action)
    (valid : ∀ a, lower a ≤ value a ∧ value a ≤ upper a)
    (resolved : ∀ a, a ≠ act → upper a < lower act)
    (downstream cost : Plan → ℚ) (gainUpper lossLower : ℚ)
    (gain_valid : ∀ p, downstream p - value act ≤ gainUpper)
    (loss_valid : ∀ p, lossLower ≤ cost p) (strict : gainUpper < lossLower) :
    (∀ a, a ≠ act → value a < value act) ∧
      (∀ p, downstream p - cost p < value act) := by
  refine ⟨fun a ha => strict_order_of_bounds value lower upper valid act a (resolved a ha), ?_⟩
  intro p
  exact acquisition_strictly_worse (value act) (downstream p) (cost p) gainUpper
    (gain_valid p) (strict.trans_le (loss_valid p))

end ATI.Reconstruction.MetaReflectionBounds
