import ATI.Reconstruction.ATIEbitForm
import ATI.Reconstruction.ATIEventPairing
import ATI.Reconstruction.ATISurfaceInvariance

namespace ATI.Reconstruction.EbitPairingNonvacuity

open EbitForm EventPairing

example : ebit ({0, 1, 2} : Finset ℕ) (fun _ => 2) = Real.logb 2 27 := by
  rw [ebit_eq_logb_prod]
  norm_num [Finset.prod_insert]

example : Real.logb 2 (6 : ℝ) = Real.logb 2 (6 : ℝ) ∧
    Real.logb 2 (6 : ℝ) ≠ Real.logb 2 (8 : ℝ) := by
  refine ⟨(ebitValue_eq_iff (K₁ := 6) (K₂ := 6) (by decide) (by decide)).2 rfl, ?_⟩
  intro h
  have bad := (ebitValue_eq_iff (K₁ := 6) (K₂ := 8) (by decide) (by decide)).1 (by simpa using h)
  norm_num at bad

example : (∑ e ∈ ({1} : Finset ℕ), (fun _ : ℕ => (1 : ℝ)) e) <
    ∑ e ∈ ({1, 2} : Finset ℕ), (fun _ : ℕ => (1 : ℝ)) e := by
  apply pairing_strict ({1} : Finset ℕ) {1, 2} (fun _ => 1) id
    (u := 2)
  · intro e he
    have eq : e = 1 := Finset.mem_singleton.mp he
    subst e
    decide
  · intro a ha b hb h
    exact h
  · intro e he
    rfl
  · intro e he
    exact le_rfl
  · decide
  · decide

example :
    let d : ℕ → ℝ := fun x => if x = 0 then 3 else 0
    (∑ e ∈ ({0, 1} : Finset ℕ), d e) = 3 ∧
      (∑ e ∈ ({0, 2} : Finset ℕ), d e) = 3 := by
  let d : ℕ → ℝ := fun x => if x = 0 then 3 else 0
  have support : ∀ e : ℕ, e ∉ ({0} : Finset ℕ) → d e = 0 := by
    intro e he
    simpa [d] using he
  have same := SurfaceInvariance.diff_eq_of_support_subset
    ({0} : Finset ℕ) {0, 1} {0, 2} d support (by simp) (by simp)
  change (∑ e ∈ ({0, 1} : Finset ℕ), d e) = 3 ∧
    (∑ e ∈ ({0, 2} : Finset ℕ), d e) = 3
  have second : (∑ e ∈ ({0, 2} : Finset ℕ), d e) = 3 := by norm_num [d]
  exact ⟨same.trans second, second⟩

end ATI.Reconstruction.EbitPairingNonvacuity
