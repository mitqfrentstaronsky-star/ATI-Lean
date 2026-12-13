import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.BigOperators.Field

/-! # L-MC from additivity (ATI, Paper II)

P*'s prospective evaluation is the expectation of its purpose quantity.

Two inputs, each named:

| Input | Content | Source |
|---|---|---|
| Additivity | the evaluation of a sum of purpose quantities is the sum of their evaluations | Q is additive along a realization (`Q_comp`: Q(γ₁∘γ₂) = Q(γ₁) + Q(γ₂)); the prospective evaluation follows the same rule as the fact (SameRule). P*'s content has no term besides Q: a risk weight would be a further normative proposition, not part of P* |
| Probability as estimate | A's evaluation of "1 in case ω, 0 otherwise" is its probability p ω | D24: A's probabilities are its estimates of the cases |

Result (`additive_eval_eq_expectation`): the evaluation of every purpose
quantity is its expectation, Σ p ω · X ω. Calibration on certain quantities
follows when the probabilities sum to 1 (`additive_eval_const`).

No representation-invariance argument and no mixture premise is used.
A risk-weighted evaluator such as X ↦ (Σ p ω · √(X ω))², calibrated and
representation-invariant, is excluded because it is not additive. -/

namespace ATI.Reconstruction.LMCAdditive

open Finset

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The indicator of case `ω`. -/
def ind (ω : Ω) : Ω → ℚ := fun j => if ω = j then 1 else 0

/-- An additive evaluation that assigns each case indicator its probability
is the expectation. Additivity on rational quantities already gives rational
homogeneity (every additive map between ℚ-vector spaces is ℚ-linear), so the
evaluation is taken as a ℚ-linear map; no further content is added. -/
theorem additive_eval_eq_expectation (V : (Ω → ℚ) →ₗ[ℚ] ℚ) (p : Ω → ℚ)
    (hind : ∀ ω, V (ind ω) = p ω) (X : Ω → ℚ) :
    V X = ∑ ω, p ω * X ω := by
  have h : V X = ∑ ω, X ω • V (ind ω) := LinearMap.pi_apply_eq_sum_univ V X
  rw [h]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [hind ω, smul_eq_mul, mul_comm]

/-- Calibration on certain quantities follows. -/
theorem additive_eval_const (V : (Ω → ℚ) →ₗ[ℚ] ℚ) (p : Ω → ℚ)
    (hind : ∀ ω, V (ind ω) = p ω) (hsum : ∑ ω, p ω = 1) (q : ℚ) :
    V (fun _ => q) = q := by
  rw [additive_eval_eq_expectation V p hind]
  simp only [← Finset.sum_mul, hsum, one_mul]

end ATI.Reconstruction.LMCAdditive
