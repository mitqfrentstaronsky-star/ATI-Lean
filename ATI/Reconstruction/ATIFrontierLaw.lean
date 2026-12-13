import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! # Ranking stability under a universal law (H_rank, not H*)

`d k` is the formed expected difference between two means (m minus n) on
block `k`, which ends at `k + 1`. `S d T` is their difference on the first
`T` blocks.

This module is about ranking stability: the first cut from which no longer
finite window reverses the ranking. Call it H_rank. It is a different object
from H* (`FiniteFrontier.Hstar`). H* is the strict zero-mean frontier: beyond
it every invoked difference is exactly zero. Beyond H_rank the differences
can be nonzero; they only cannot change the sign. Knowing which means is
better does not complete the quantitative evaluation, so nothing here fixes
H*. A universal law does not move H* by itself; H* moves when blocks are
evaluated. The law's place is in T-OF: it informs whether evaluating further
blocks is worth its cost.

A universal law obtained by induction speaks of every finite block, never of
a point at infinity, which is not a block. Here it is used as a certificate
of ranking stability:

* `rank_fixed_sign`: a sign law (every later block favours the same means).
* `sign_fixed_of_tail`: a tail law (the later blocks together move the
  difference by at most ρ).
* `rankFrontier`, `rankFrontier_spec`, `rankFrontier_min`: with a tail law for
  every cut, the certificate frontier is the first cut at which the formed difference exceeds
  the bound.

Worked cases (numbers checked by `norm_num`):
* G, geometric: d k = (1/2)^(k+1). H_rank = 1.
* A, near loss and far gain: d 0 = -3/5, then (1/2)^(k+1). Partial
  differences -3/5, -1/10, 3/20; the ranking at 2 is reversed at 3; from 3
  on it is stable. Later blocks remain nonzero, so this is not H* = 3.
* B, alternating and decaying: d k = (-1/2)^(k+1), tail bound (1/2)^H.
  The certificate frontier is 3; the partial sums are already negative from cut 1.
* C, non-decaying oscillation: d k = (-1)^k. Partial differences 0, 1, 0, 1:
  the windows alternate between a tie and m ahead, never a strict reversal,
  and no H_rank exists (`dC_no_rankFrontier`). This does not bear on H*:
  H* is set by the blocks actually evaluated. -/

namespace ATI.Reconstruction.FrontierLaw

/-- Difference on the window ending at `T` (blocks `0, …, T-1`). -/
def S (d : ℕ → ℚ) (T : ℕ) : ℚ := ∑ k ∈ Finset.range T, d k

theorem S_succ (d : ℕ → ℚ) (T : ℕ) : S d (T + 1) = S d T + d T :=
  Finset.sum_range_succ _ _

/-- Sign law: from `H` on, every block favours m or ties. -/
theorem rank_fixed_sign (d : ℕ → ℚ) (H : ℕ) (hS : 0 < S d H)
    (hlaw : ∀ k, H ≤ k → 0 ≤ d k) : ∀ T, H ≤ T → 0 < S d T := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base => exact hS
  | succ T hHT ih =>
    rw [S_succ]
    linarith [hlaw T hHT]

/-- Tail law: from `H` on the difference moves by at most `ρ`. If the formed
difference at `H` exceeds `ρ` in size, every longer finite window has its
sign. -/
theorem sign_fixed_of_tail (d : ℕ → ℚ) (H : ℕ) (ρ : ℚ)
    (hlaw : ∀ T, H ≤ T → |S d T - S d H| ≤ ρ) (h : ρ < |S d H|) :
    ∀ T, H ≤ T → (0 < S d T ↔ 0 < S d H) := by
  intro T hT
  have hρ : 0 ≤ ρ := by simpa using hlaw H le_rfl
  have h1 := abs_le.1 (hlaw T hT)
  rcases lt_abs.1 h with h2 | h2
  · constructor <;> intro <;> linarith [h1.1, h1.2]
  · constructor <;> intro <;> linarith [h1.1, h1.2]

/-- Certificate frontier: an upper bound on H_rank under the tail law. It is the first cut at which the formed difference
exceeds the law's bound on what remains. -/
def rankFrontier (d : ℕ → ℚ) (ρ : ℕ → ℚ) (h : ∃ H, ρ H < |S d H|) : ℕ :=
  Nat.find h

theorem rankFrontier_spec (d : ℕ → ℚ) (ρ : ℕ → ℚ)
    (hlaw : ∀ H T, H ≤ T → |S d T - S d H| ≤ ρ H) (h : ∃ H, ρ H < |S d H|) :
    ∀ T, rankFrontier d ρ h ≤ T → (0 < S d T ↔ 0 < S d (rankFrontier d ρ h)) :=
  sign_fixed_of_tail d _ _ (hlaw _) (Nat.find_spec h)

/-- Before the certificate frontier the certificate fails. -/
theorem rankFrontier_min (d : ℕ → ℚ) (ρ : ℕ → ℚ) (h : ∃ H, ρ H < |S d H|)
    {H : ℕ} (hH : H < rankFrontier d ρ h) : ¬ ρ H < |S d H| :=
  Nat.find_min h hH

/-! ### G: the geometric case -/

def dG (k : ℕ) : ℚ := (1 / 2) ^ (k + 1)

theorem G_rankStable : ∀ T, 1 ≤ T → 0 < S dG T :=
  rank_fixed_sign dG 1 (by norm_num [S, dG]) (fun k _ => by unfold dG; positivity)

/-! ### A: near loss, far gain -/

def dA : ℕ → ℚ
  | 0 => -3 / 5
  | k + 1 => (1 / 2) ^ (k + 1)

theorem SA_2 : S dA 2 = -1 / 10 := by norm_num [S, dA, Finset.sum_range_succ]
theorem SA_3 : S dA 3 = 3 / 20 := by norm_num [S, dA, Finset.sum_range_succ]

theorem dA_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ dA k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [dA]
  positivity

/-- The ranking on the window ending at 2 is reversed on the window ending
at 3. -/
theorem A_two_reversed : S dA 2 < 0 ∧ 0 < S dA 3 := by
  rw [SA_2, SA_3]; norm_num

theorem A_rankStable : ∀ T, 3 ≤ T → 0 < S dA T :=
  rank_fixed_sign dA 3 (by rw [SA_3]; norm_num) (fun k hk => dA_nonneg k (by omega))

/-! ### B: alternating and decaying -/

def dB (k : ℕ) : ℚ := (-1 / 2) ^ (k + 1)

theorem dB_tail (H : ℕ) : ∀ T, H ≤ T → |S dB T - S dB H| ≤ (1 / 2 : ℚ) ^ H - (1 / 2) ^ T := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ T hHT ih =>
    have hd : |dB T| = (1 / 2 : ℚ) ^ (T + 1) := by
      rw [dB, abs_pow]; norm_num
    calc |S dB (T + 1) - S dB H| = |(S dB T - S dB H) + dB T| := by
          rw [S_succ]; congr 1; ring
      _ ≤ |S dB T - S dB H| + |dB T| := abs_add_le _ _
      _ ≤ ((1 / 2 : ℚ) ^ H - (1 / 2) ^ T) + (1 / 2) ^ (T + 1) := by rw [hd]; linarith
      _ = (1 / 2 : ℚ) ^ H - (1 / 2) ^ (T + 1) := by rw [pow_succ]; ring

/-- The law, as obtained by induction: from any cut `H` on, the difference
moves by at most `(1/2)^H`. -/
theorem dB_law (H T : ℕ) (hT : H ≤ T) : |S dB T - S dB H| ≤ (1 / 2 : ℚ) ^ H := by
  have h0 : (0 : ℚ) ≤ (1 / 2) ^ T := by positivity
  linarith [dB_tail H T hT]

theorem SB_3 : S dB 3 = -3 / 8 := by norm_num [S, dB, Finset.sum_range_succ]

theorem B_cert : ∃ H, (1 / 2 : ℚ) ^ H < |S dB H| :=
  ⟨3, by rw [SB_3]; norm_num [abs_of_neg]⟩

/-- In case B, the certificate frontier is 3. -/
theorem B_rankFrontier : rankFrontier dB (fun H => (1 / 2 : ℚ) ^ H) B_cert = 3 := by
  unfold rankFrontier
  rw [Nat.find_eq_iff]
  refine ⟨by rw [SB_3]; norm_num [abs_of_neg], ?_⟩
  intro m hm
  interval_cases m <;> norm_num [S, dB, Finset.sum_range_succ, abs_of_neg]

/-- From cut 3 on, every finite window ranks n above m (ranking stability;
the later block differences are still nonzero). -/
theorem B_rankStable : ∀ T, 3 ≤ T → S dB T < 0 := by
  intro T hT
  have h := rankFrontier_spec dB (fun H => (1 / 2 : ℚ) ^ H) dB_law B_cert T
    (by rw [B_rankFrontier]; exact hT)
  rw [B_rankFrontier, SB_3] at h
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with hlt | heq
  · have := h.1 hlt; norm_num at this
  · -- the law keeps the difference within 1/8 of -3/8, so it cannot be 0
    have hb := dB_law 3 T hT
    rw [SB_3, ← heq] at hb
    norm_num [abs_of_pos] at hb

/-! ### C: non-decaying oscillation -/

def dC (k : ℕ) : ℚ := (-1) ^ k

theorem SC_even (j : ℕ) : S dC (2 * j) = 0 := by
  induction j with
  | zero => simp [S]
  | succ j ih =>
    have h2 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    rw [h2, S_succ, S_succ, ih]
    simp only [dC, (even_two_mul j).neg_one_pow, (odd_two_mul_add_one j).neg_one_pow]
    norm_num

theorem SC_odd (j : ℕ) : S dC (2 * j + 1) = 1 := by
  rw [S_succ, SC_even]
  simp only [dC, (even_two_mul j).neg_one_pow]
  norm_num

/-- In case C no H_rank exists: past any cut there are windows on which the
means tie and windows on which m leads. -/
theorem dC_no_rankFrontier (H : ℕ) :
    ∃ T₁ T₂, H ≤ T₁ ∧ H ≤ T₂ ∧ S dC T₁ = 0 ∧ S dC T₂ = 1 :=
  ⟨2 * H, 2 * H + 1, by omega, by omega, SC_even H, SC_odd H⟩

end ATI.Reconstruction.FrontierLaw
