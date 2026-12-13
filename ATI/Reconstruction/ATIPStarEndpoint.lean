import ATI.Reconstruction.ATIRatchetWindow

/-! # Why P*'s cutoff is τ_R, the value of expansion, and stopping (ATI, Paper II)

## The endpoint

Inputs, each named:
* Window definition (`IsPStarEnd`): P*'s window ends at the least upper bound
  of the cuts used by P*'s evaluation at P*-bearing times. P* accumulates; no
  separate achievement event fixes its end, so its window is what its
  evaluation covers.
* FNA with inherited models (`FNA`): a cut used at `t` was modeled at some
  `s ≤ t`.
* Representation serves P* (`ServesPStar`): at a P*-bearing time, every model
  formed so far, including models formed before P* was generated, is used by
  P*'s evaluation.

Results:
* `used_le_tauR`: every cut P*'s evaluation uses is at most τ_R (upper bound).
* `tauR_used`: τ_R itself is used at the last P*-bearing time (lower bound).
* `tauR_isPStarEnd`, `pstarEnd_eq_tauR`: the end of P*'s window is τ_R.
* Old roots: `root_end_le_tauR` (a root resolving by the last P*-bearing time
  lies within τ_R, since the ratchet is never behind the present);
  `union_conflict` (a root resolving after τ_R cannot also lie in P*'s window,
  so that case must be excluded by a premise).

## Expansion and stopping

* `informed_ge`: choosing after information is never worse in expectation
  than any fixed choice (information gain ≥ 0); measured in M, not a separate
  value.
* `strict_of_separated`: separated intervals give a strict order (D7 applies).
* `refine_gain_le_regret`, `stop_if_cost_exceeds`: further refinement can gain
  at most the regret bound R; if its cost is at least R, it cannot pay.
* `growth`, `steps_bounded`: strictly advancing windows under a bound stop in
  finitely many steps; `cost_steps_bounded`: with cost at least `c` per step,
  the number of steps is bounded by the budget. -/

namespace ATI.Reconstruction.PStarEndpointProof

open RatchetWindow

/-- The ratchet value is attained by some earlier direct frontier. -/
theorem B_attained (D : Direct) : ∀ t, ∃ s, s ≤ t ∧ B D t = D.F s
  | 0 => ⟨0, le_rfl, rfl⟩
  | t + 1 => by
    rcases B_attained D t with ⟨s, hs, he⟩
    rcases max_choice (B D t) (D.F (t + 1)) with hm | hm
    · exact ⟨s, by omega, by rw [B_step, hm, he]⟩
    · exact ⟨t + 1, le_rfl, by rw [B_step, hm]⟩

/-- FNA with inherited models. -/
def FNA (D : Direct) (used : ℕ → ℕ → Prop) : Prop :=
  ∀ t T, used t T → ∃ s, s ≤ t ∧ T ≤ D.F s

/-- Representation serves P*: at a P*-bearing time every model formed so far
is used by P*'s evaluation. -/
def ServesPStar (D : Direct) (S : Finset ℕ) (used : ℕ → ℕ → Prop) : Prop :=
  ∀ t ∈ S, ∀ s, s ≤ t → used t (D.F s)

/-- `e` is the end of P*'s window: the least upper bound of the cuts used by
P*'s evaluation at P*-bearing times. -/
def IsPStarEnd (S : Finset ℕ) (used : ℕ → ℕ → Prop) (e : ℕ) : Prop :=
  (∀ t ∈ S, ∀ T, used t T → T ≤ e) ∧
    ∀ e', (∀ t ∈ S, ∀ T, used t T → T ≤ e') → e ≤ e'

/-- Upper bound: every used cut is at most τ_R. -/
theorem used_le_tauR (D : Direct) (S : Finset ℕ) (h : S.Nonempty)
    (used : ℕ → ℕ → Prop) (hf : FNA D used) {t : ℕ} (ht : t ∈ S) {T : ℕ}
    (hu : used t T) : T ≤ tauR D S h := by
  obtain ⟨s, hs, hT⟩ := hf t T hu
  exact hT.trans ((F_le_B D s).trans ((B_mono D hs).trans (B_le_tauR D S h ht)))

/-- Lower bound: τ_R is used at the last P*-bearing time. -/
theorem tauR_used (D : Direct) (S : Finset ℕ) (h : S.Nonempty)
    (used : ℕ → ℕ → Prop) (hs : ServesPStar D S used) :
    ∃ t ∈ S, used t (tauR D S h) := by
  obtain ⟨s, hsle, he⟩ := B_attained D (S.max' h)
  refine ⟨S.max' h, Finset.max'_mem S h, ?_⟩
  rw [tauR_eq_last, he]
  exact hs _ (Finset.max'_mem S h) s hsle

/-- τ_R is the end of P*'s window. -/
theorem tauR_isPStarEnd (D : Direct) (S : Finset ℕ) (h : S.Nonempty)
    (used : ℕ → ℕ → Prop) (hf : FNA D used) (hs : ServesPStar D S used) :
    IsPStarEnd S used (tauR D S h) := by
  refine ⟨fun t ht T hu => used_le_tauR D S h used hf ht hu, ?_⟩
  intro e' he'
  obtain ⟨t, ht, hu⟩ := tauR_used D S h used hs
  exact he' t ht _ hu

/-- The end of P*'s window equals τ_R. -/
theorem pstarEnd_eq_tauR (D : Direct) (S : Finset ℕ) (h : S.Nonempty)
    (used : ℕ → ℕ → Prop) (hf : FNA D used) (hs : ServesPStar D S used)
    {e : ℕ} (he : IsPStarEnd S used e) : e = tauR D S h :=
  le_antisymm (he.2 _ (tauR_isPStarEnd D S h used hf hs).1)
    ((tauR_isPStarEnd D S h used hf hs).2 _ he.1)

/-- An old root resolving by the last P*-bearing time lies within τ_R. -/
theorem root_end_le_tauR (D : Direct) (S : Finset ℕ) (h : S.Nonempty) (r : ℕ)
    (hr : r ≤ S.max' h) : r ≤ tauR D S h := by
  rw [tauR_eq_last]
  exact hr.trans (B_ge_time D _)

/-- A root resolving after τ_R cannot lie in P*'s window. -/
theorem union_conflict (D : Direct) (S : Finset ℕ) (h : S.Nonempty)
    (used : ℕ → ℕ → Prop) (hf : FNA D used) (hs : ServesPStar D S used)
    {e r : ℕ} (he : IsPStarEnd S used e) (hr : tauR D S h < r) : ¬ r ≤ e := by
  rw [pstarEnd_eq_tauR D S h used hf hs he]
  omega

section Info

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- Expected amount of a fixed choice `x`. -/
def expectedOf (p : Z → ℚ) (v : X → Z → ℚ) (x : X) : ℚ := ∑ z, p z * v x z

/-- Expected amount when the best choice is made after seeing `z`. -/
def informed (p : Z → ℚ) (v : X → Z → ℚ) (hX : (Finset.univ : Finset X).Nonempty) : ℚ :=
  ∑ z, p z * Finset.univ.sup' hX (fun x => v x z)

/-- Information gain is nonnegative: choosing after information is never worse
in expectation than any fixed choice. -/
theorem informed_ge (p : Z → ℚ) (v : X → Z → ℚ)
    (hX : (Finset.univ : Finset X).Nonempty) (hp : ∀ z, 0 ≤ p z) (x0 : X) :
    expectedOf p v x0 ≤ informed p v hX :=
  Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun x => v x z) (Finset.mem_univ x0)) (hp z))

end Info

section Interval

variable {M : Type*}

/-- Separated intervals give a strict order. -/
theorem strict_of_separated (v L U : M → ℚ) (hb : ∀ m, L m ≤ v m ∧ v m ≤ U m)
    (mstar m : M) (hsep : U m < L mstar) : v m < v mstar := by
  have h1 := (hb m).2
  have h2 := (hb mstar).1
  linarith

/-- Whatever further refinement leads to, it gains at most `U m' - L mstar`
over acting on `mstar` now. -/
theorem refine_gain_le_regret (v L U : M → ℚ) (hb : ∀ m, L m ≤ v m ∧ v m ≤ U m)
    (mstar m' : M) : v m' - v mstar ≤ U m' - L mstar := by
  have h1 := (hb m').2
  have h2 := (hb mstar).1
  linarith

/-- If the cost of refining is at least the regret bound, refining cannot pay. -/
theorem stop_if_cost_exceeds (v L U : M → ℚ) (hb : ∀ m, L m ≤ v m ∧ v m ≤ U m)
    (mstar : M) (R cost : ℚ) (hR : ∀ m, U m - L mstar ≤ R) (hc : R ≤ cost)
    (m' : M) : v m' - v mstar ≤ cost :=
  ((refine_gain_le_regret v L U hb mstar m').trans (hR m')).trans hc

end Interval

/-- Strictly advancing windows grow at least one step per step. -/
theorem growth (b : ℕ → ℕ) (N : ℕ) (hinc : ∀ n, n < N → b n < b (n + 1)) :
    ∀ n, n ≤ N → b 0 + n ≤ b n := by
  intro n
  induction n with
  | zero => intro _; omega
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := hinc k (by omega)
    omega

/-- Under a bound, strictly advancing windows stop in finitely many steps. -/
theorem steps_bounded (b : ℕ → ℕ) (N Tmax : ℕ)
    (hinc : ∀ n, n < N → b n < b (n + 1)) (hbd : b N ≤ Tmax) : b 0 + N ≤ Tmax :=
  (growth b N hinc N le_rfl).trans hbd

/-- With cost at least `c` per step, the number of steps is bounded by the
budget. -/
theorem cost_steps_bounded (cost : ℕ → ℚ) (c budget : ℚ) (N : ℕ)
    (hc : ∀ n, n < N → c ≤ cost n)
    (hbud : ∑ n ∈ Finset.range N, cost n ≤ budget) : (N : ℚ) * c ≤ budget := by
  have h1 : ∑ n ∈ Finset.range N, c ≤ ∑ n ∈ Finset.range N, cost n :=
    Finset.sum_le_sum (fun n hn => hc n (Finset.mem_range.mp hn))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  linarith

end ATI.Reconstruction.PStarEndpointProof
