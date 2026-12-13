import ATI.Reconstruction.PStarInfluence

/-! # Catching up with the farthest frontier along a chain of adoption

`f 0` is the decision frontier of the system whose frontier is farthest;
`f (j+1)` adopts from `f j`. Premises, each named:

* `hmono`: no frontier in the chain moves back. Adopted content is kept, and
  the farthest system does not forget.
* `hlink`: adoption occurs at a rate that is not infinitesimal, read as a
  bounded gap: in every period of length `T` there is a time `s` at which
  `f (j+1)` is lifted at least to `f j`. This holds where the adoption
  conditions hold (represented intervention, verification and resolution
  sufficient for the adopted predictions to differ among the receiver's means;
  Paper III, D28–D30, T-ICF).

Results:

* `chain_catch_up`: after `k` links, `f k t ≥ f 0 (t - k T)`.
* `chain_reaches_final`: if the farthest frontier is constant `c` from `t0` on
  and no frontier exceeds `c`, every system in the chain equals `c` from
  `t0 + k T` on.
* `chain_lag`: if the farthest frontier advances one step per step, the lag
  after `k` links is at most `k T`. -/

namespace ATI.Reconstruction.PStarCatchUp

/-- After `k` links every frontier is at least the farthest frontier `k T`
steps earlier. -/
theorem chain_catch_up (f : ℕ → ℕ → ℕ) (T : ℕ) (hmono : ∀ j, Monotone (f j))
    (hlink : ∀ j t, T ≤ t → ∃ s, t - T < s ∧ s ≤ t ∧ f j s ≤ f (j + 1) s) :
    ∀ k t, k * T ≤ t → f 0 (t - k * T) ≤ f k t := by
  intro k
  induction k with
  | zero =>
    intro t _
    simp
  | succ k ih =>
    intro t ht
    have hsm : (k + 1) * T = k * T + T := Nat.succ_mul k T
    rw [hsm] at ht ⊢
    generalize k * T = m at ht ih ⊢
    obtain ⟨s, hs1, hs2, hs3⟩ := hlink k t (by omega)
    have h1 : f 0 (s - m) ≤ f k s := ih s (by omega)
    have h2 : f 0 (t - (m + T)) ≤ f 0 (s - m) := hmono 0 (by omega)
    have h3 : f (k + 1) s ≤ f (k + 1) t := hmono (k + 1) hs2
    exact le_trans h2 (le_trans h1 (le_trans hs3 h3))

/-- If the farthest frontier is eventually constant and is not exceeded, every
system in the chain reaches it. -/
theorem chain_reaches_final (f : ℕ → ℕ → ℕ) (T : ℕ) (hmono : ∀ j, Monotone (f j))
    (hlink : ∀ j t, T ≤ t → ∃ s, t - T < s ∧ s ≤ t ∧ f j s ≤ f (j + 1) s)
    (c t0 : ℕ) (hfinal : ∀ t, t0 ≤ t → f 0 t = c) (hle : ∀ k t, f k t ≤ c) :
    ∀ k t, t0 + k * T ≤ t → f k t = c := by
  intro k t ht
  apply le_antisymm (hle k t)
  have hkT : k * T ≤ t := le_trans (Nat.le_add_left (k * T) t0) ht
  have h := chain_catch_up f T hmono hlink k t hkT
  rw [hfinal (t - k * T) (Nat.le_sub_of_add_le ht)] at h
  exact h

/-- If the farthest frontier advances one step per step, the lag after `k`
links is at most `k T`. -/
theorem chain_lag (f : ℕ → ℕ → ℕ) (T : ℕ) (hmono : ∀ j, Monotone (f j))
    (hlink : ∀ j t, T ≤ t → ∃ s, t - T < s ∧ s ≤ t ∧ f j s ≤ f (j + 1) s)
    (r : ℕ) (hspeed : ∀ t, f 0 t = t + r) :
    ∀ k t, k * T ≤ t → t + r ≤ f k t + k * T := by
  intro k t ht
  have h := chain_catch_up f T hmono hlink k t ht
  rw [hspeed] at h
  generalize k * T = m at ht h ⊢
  omega

end ATI.Reconstruction.PStarCatchUp
