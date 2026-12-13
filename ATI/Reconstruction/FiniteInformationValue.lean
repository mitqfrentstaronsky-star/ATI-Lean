import ATI.Reconstruction.MetaReflectionBounds
import Mathlib.Data.Fintype.BigOperators

/-! Binary downstream choice under a finite observation, in one common window. -/
namespace ATI.Reconstruction.FiniteInformationValue

variable {State Signal : Type*} [Fintype State] [Fintype Signal]

def joint (prior : State → ℚ) (likelihood : State → Signal → ℚ)
    (s : State) (y : Signal) : ℚ := prior s * likelihood s y

def signalMass (mass : State → Signal → ℚ) (y : Signal) : ℚ :=
  ∑ s, mass s y

theorem signal_distribution (prior : State → ℚ) (likelihood : State → Signal → ℚ)
    (prior_nonneg : ∀ s, 0 ≤ prior s) (likelihood_nonneg : ∀ s y, 0 ≤ likelihood s y)
    (prior_sum : ∑ s, prior s = 1) (likelihood_sum : ∀ s, ∑ y, likelihood s y = 1) :
    (∀ y, 0 ≤ signalMass (joint prior likelihood) y) ∧
      (∑ y, signalMass (joint prior likelihood) y) = 1 := by
  refine ⟨fun y => Finset.sum_nonneg (fun s _ =>
    mul_nonneg (prior_nonneg s) (likelihood_nonneg s y)), ?_⟩
  simp only [signalMass, joint]
  rw [Finset.sum_comm]
  simpa [← Finset.mul_sum, likelihood_sum] using prior_sum

/-- Use the posterior only for signals of positive mass. -/
def posterior (mass : State → Signal → ℚ) (y : Signal) (s : State) : ℚ :=
  mass s y / signalMass mass y

theorem posterior_distribution (mass : State → Signal → ℚ)
    (nonneg : ∀ s y, 0 ≤ mass s y) (y : Signal) (positive : 0 < signalMass mass y) :
    (∀ s, 0 ≤ posterior mass y s) ∧ (∑ s, posterior mass y s) = 1 := by
  refine ⟨fun s => div_nonneg (nonneg s y) positive.le, ?_⟩
  rw [show (∑ s, posterior mass y s) = signalMass mass y / signalMass mass y by
    simp only [posterior, ← Finset.sum_div, signalMass]]
  exact div_self (ne_of_gt positive)

def weightedGap (mass : State → Signal → ℚ) (a b : State → ℚ) (y : Signal) : ℚ :=
  ∑ s, mass s y * (b s - a s)

/-- The weighted gap can be computed directly from joint masses. -/
theorem weighted_gap_eq_posterior (mass : State → Signal → ℚ)
    (a b : State → ℚ) (y : Signal) (positive : 0 < signalMass mass y) :
    weightedGap mass a b y =
      signalMass mass y * ((∑ s, posterior mass y s * b s) -
        (∑ s, posterior mass y s * a s)) := by
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have h : signalMass mass y * posterior mass y s = mass s y := by
    unfold posterior
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt positive)]
  rw [← mul_assoc, ← mul_assoc, h]
  ring

def gross (gap : Signal → ℚ) : ℚ := ∑ y, max 0 (gap y)

private theorem max_sub_baseline (x z : ℚ) : max x z - x = max 0 (z - x) := by
  by_cases h : x ≤ z
  · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]
  · have h' := le_of_lt (lt_of_not_ge h)
    rw [max_eq_left h', max_eq_left (sub_nonpos.mpr h'), sub_self]

/-- Choosing the better downstream action gives the stated gross gain over
committing to the baseline action, in joint-mass units. Zero-mass signals
need no posterior calculation. -/
theorem gross_eq_adaptive_gain (mass : State → Signal → ℚ) (a b : State → ℚ) :
    gross (weightedGap mass a b) =
      ∑ y, (max (∑ s, mass s y * a s) (∑ s, mass s y * b s) -
        ∑ s, mass s y * a s) := by
  apply Finset.sum_congr rfl
  intro y _
  rw [max_sub_baseline, weightedGap, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

/-- Propagate separate bounds on a nonnegative signal probability and a
possibly signed posterior gap. -/
theorem weighted_gap_bounds (p pLower pUpper d dLower dUpper : ℚ)
    (nonneg : 0 ≤ p) (hp : pLower ≤ p ∧ p ≤ pUpper)
    (hd : dLower ≤ d ∧ d ≤ dUpper) :
    min (pLower * dLower) (pUpper * dLower) ≤ p * d ∧
      p * d ≤ max (pLower * dUpper) (pUpper * dUpper) := by
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hd.1 nonneg)
    by_cases sign : 0 ≤ dLower
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hp.1 sign)
    · exact (min_le_right _ _).trans
        (mul_le_mul_of_nonpos_right hp.2 (le_of_not_ge sign))
  · apply (mul_le_mul_of_nonneg_left hd.2 nonneg).trans
    by_cases sign : 0 ≤ dUpper
    · exact (mul_le_mul_of_nonneg_right hp.2 sign).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hp.1 (le_of_not_ge sign)).trans (le_max_left _ _)

theorem gross_bounds (gap lower upper : Signal → ℚ)
    (valid : ∀ y, lower y ≤ gap y ∧ gap y ≤ upper y) :
    gross lower ≤ gross gap ∧ gross gap ≤ gross upper := by
  exact ⟨Finset.sum_le_sum (fun y _ => max_le_max le_rfl (valid y).1),
    Finset.sum_le_sum (fun y _ => max_le_max le_rfl (valid y).2)⟩

theorem net_bounds (gap lower upper : Signal → ℚ) (cost costLower costUpper : ℚ)
    (valid : ∀ y, lower y ≤ gap y ∧ gap y ≤ upper y)
    (cost_valid : costLower ≤ cost ∧ cost ≤ costUpper) :
    gross lower - costUpper ≤ gross gap - cost ∧
      gross gap - cost ≤ gross upper - costLower := by
  obtain ⟨hL, hU⟩ := gross_bounds gap lower upper valid
  exact ⟨sub_le_sub hL cost_valid.2, sub_le_sub hU cost_valid.1⟩

theorem acquire_of_positive_lower_bound (gap lower : Signal → ℚ) (cost costUpper : ℚ)
    (valid : ∀ y, lower y ≤ gap y) (cost_valid : cost ≤ costUpper)
    (profitable : costUpper < gross lower) : 0 < gross gap - cost := by
  have h := (net_bounds gap lower gap cost cost costUpper
    (fun y => ⟨valid y, le_rfl⟩) ⟨le_rfl, cost_valid⟩).1
  linarith

/-- A fair binary state, symmetric accuracy, and window payoffs 10 vs 6/14. -/
def exampleGap (accuracy : ℚ) : Bool → ℚ :=
  weightedGap (joint (fun _ : Bool => 1 / 2)
    (fun s y => if s = y then accuracy else 1 - accuracy))
    (fun _ => 10) (fun s => if s then 14 else 6)

theorem example_gross (accuracy : ℚ) (h : 1 / 2 ≤ accuracy) :
    gross (exampleGap accuracy) = 4 * accuracy - 2 := by
  have hf : exampleGap accuracy false = 2 - 4 * accuracy := by
    norm_num [exampleGap, weightedGap, joint, Fintype.sum_bool]
    <;> ring
  have ht : exampleGap accuracy true = 4 * accuracy - 2 := by
    norm_num [exampleGap, weightedGap, joint, Fintype.sum_bool]
    <;> ring
  simp only [gross, Fintype.sum_bool, hf, ht]
  rw [max_eq_left (show 2 - 4 * accuracy ≤ 0 by linarith),
    max_eq_right (show 0 ≤ 4 * accuracy - 2 by linarith), add_zero]

theorem example_exact :
    gross (exampleGap (3 / 4)) = 1 ∧
      gross (exampleGap (3 / 4)) - 3 / 5 = 2 / 5 := by
  rw [example_gross _ (by norm_num)]
  norm_num

theorem example_robust (accuracy cost : ℚ)
    (accuracy_lower : 7 / 10 ≤ accuracy) (accuracy_upper : accuracy ≤ 4 / 5)
    (cost_lower : 3 / 5 ≤ cost) (cost_upper : cost ≤ 7 / 10) :
    (4 / 5 ≤ gross (exampleGap accuracy) ∧ gross (exampleGap accuracy) ≤ 6 / 5) ∧
      (1 / 10 ≤ gross (exampleGap accuracy) - cost ∧
        gross (exampleGap accuracy) - cost ≤ 3 / 5) := by
  rw [example_gross _ (by linarith)]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end ATI.Reconstruction.FiniteInformationValue
