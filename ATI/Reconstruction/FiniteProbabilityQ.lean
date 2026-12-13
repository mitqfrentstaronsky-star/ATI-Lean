import Mathlib.Tactic.Ring

/-! Finite rational probability layer for Paper II. A probability table is a
finite list of rational weights and rational factual Q-values. The evaluator is
constrained only by the empty-mixture value and finite-mixture additivity; the
expected-value form is then derived by induction. -/
namespace ATI.Reconstruction.FiniteProbabilityQ

structure Mixture where
  entries : List (ℚ × ℚ)

def expected (M : Mixture) : ℚ :=
  M.entries.foldl (fun total entry => total + entry.1 * entry.2) 0

theorem foldl_add_zero (init : ℚ) (entries : List (ℚ × ℚ)) :
    entries.foldl (fun total entry => total + entry.1 * entry.2) init =
      init + entries.foldl (fun total entry => total + entry.1 * entry.2) 0 := by
  induction entries generalizing init with
  | nil => simp
  | cons head tail ih =>
    cases head with
    | mk weight q =>
      calc
        List.foldl (fun total entry => total + entry.1 * entry.2)
            init ((weight, q) :: tail) =
            List.foldl (fun total entry => total + entry.1 * entry.2)
              (init + weight * q) tail := rfl
        _ = (init + weight * q) +
            List.foldl (fun total entry => total + entry.1 * entry.2) 0 tail := ih _
        _ = init + List.foldl (fun total entry => total + entry.1 * entry.2)
            0 ((weight, q) :: tail) := by
          simp only [List.foldl]
          simp only [zero_add]
          rw [ih (weight * q)]
          ring

structure PureEvaluator where
  value : List (ℚ × ℚ) → ℚ
  empty : value [] = 0
  step : ∀ weight q rest,
    value ((weight, q) :: rest) = weight * q + value rest

theorem evaluator_eq_expected_list
    (E : PureEvaluator) (entries : List (ℚ × ℚ)) :
    E.value entries = entries.foldl (fun total entry => total + entry.1 * entry.2) 0 := by
  induction entries with
  | nil => simpa using E.empty
  | cons head rest ih =>
    cases head with
    | mk weight q =>
      rw [E.step, ih]
      simp only [List.foldl]
      simpa using (foldl_add_zero (weight * q) rest).symm

theorem evaluator_eq_expected (E : PureEvaluator) (M : Mixture) :
    E.value M.entries = expected M := by
  exact evaluator_eq_expected_list E M.entries

theorem expected_empty :
    expected ⟨[]⟩ = 0 := by
  rfl

theorem expected_cons (weight q : ℚ) (rest : List (ℚ × ℚ)) :
    expected ⟨(weight, q) :: rest⟩ =
      weight * q + expected ⟨rest⟩ := by
  simp only [expected, List.foldl]
  rw [foldl_add_zero]
  ring

theorem expected_append (left right : List (ℚ × ℚ)) :
    expected ⟨left ++ right⟩ =
      expected ⟨left⟩ + expected ⟨right⟩ := by
  induction left with
  | nil => simp [expected]
  | cons head tail ih =>
    cases head with
    | mk weight q =>
      calc
        expected ⟨(weight, q) :: (tail ++ right)⟩ =
            weight * q + expected ⟨tail ++ right⟩ := by
              rw [expected_cons]
        _ = weight * q + (expected ⟨tail⟩ + expected ⟨right⟩) := by
              rw [ih]
        _ = expected ⟨(weight, q) :: tail⟩ + expected ⟨right⟩ := by
              rw [expected_cons]
              ring

theorem deterministic_expected (q : ℚ) :
    expected ⟨[(1, q)]⟩ = q := by
  simp [expected]

end ATI.Reconstruction.FiniteProbabilityQ
