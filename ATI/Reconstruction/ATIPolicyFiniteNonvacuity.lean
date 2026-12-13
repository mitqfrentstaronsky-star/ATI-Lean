import ATI.Reconstruction.ATIPolicyFinite

namespace ATI.Reconstruction.PolicyFinite

private def score (policy : Bool → Bool) : ℝ :=
  (if policy false then 1 else 0) + (if policy true then 1 else 0)

example : ∃ policy : Bool → Bool, score policy = 2 := by
  obtain ⟨p, hp⟩ := best_policy_exists (fun _ : Bool => Bool) score
  refine ⟨p, le_antisymm ?_ ?_⟩
  · unfold score
    split <;> split <;> norm_num
  · calc
      (2 : ℝ) = score (fun _ => true) := by norm_num [score]
      _ ≤ score p := hp (fun _ => true)

example : (Set.univ : Set (Fin 3)).Finite := by
  apply decisions_finite_of_bounded Set.univ (fun _ => 2) 6
  · intro e he
    decide
  · intro F hF
    have hc : F.card ≤ 3 := by simpa using F.card_le_univ
    have hcr : (F.card : ℝ) ≤ 3 := by exact_mod_cast hc
    have termBound : EbitForm.term 2 ≤ 2 := by
      have h : Real.logb 2 (3 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      rw [EbitForm.logb_two_pow] at h
      convert h using 1 <;> norm_num [EbitForm.term]
    unfold EbitForm.ebit
    calc
      _ ≤ ∑ _ ∈ F, (2 : ℝ) := Finset.sum_le_sum (fun _ _ => termBound)
      _ ≤ 6 := by simp [nsmul_eq_mul]; linarith


end ATI.Reconstruction.PolicyFinite
