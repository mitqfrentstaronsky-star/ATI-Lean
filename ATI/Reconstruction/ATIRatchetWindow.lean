import ATI.Reconstruction.ATICommonFullAmount
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The modeling ratchet, its speed, and the common evaluation window (P*)

Time is discrete (ℕ). `Direct.F t` is the direct frontier: the farthest point
reached by the models actually formed at `t` (at least `t`). The historical
ratchet is `B t = max_{s ≤ t} F s`. τ_R is the largest ratchet value over the
times at which P* is held.

Ratchet theorems:
* `B_mono` (R1): the ratchet never moves back.
* `F_le_B` (R2): the ratchet is at least the direct frontier.
* `used_cut_le_ratchet` (R7, collapse): any cut an evaluation actually uses is
  modeled (FNA), so it lies within the current ratchet. The effective window of
  an evaluation at `t` is therefore `B t`, the farthest point it represents,
  not an expectation over cuts.
* `tauR_eq_last` (R5): τ_R is the ratchet value at the last P*-bearing time.
* `B_le_tauR` (R4/R6): at every P*-bearing time the ratchet is at most τ_R, so
  the actual τ_R is never below the current window.

Speed:
* `B_ge_time`: the ratchet is never behind the present.
* `advances_iff`: the ratchet moves at `t+1` exactly when the new direct
  frontier passes it.
* `B_const_radius`: with a constant modeling radius `r`, `B t = t + r`; the
  window advances at the speed of time.
* `B_stall`: with no model reaching past the current ratchet, it stays put, so
  its lead over the present shrinks by the elapsed time.

Evaluation on the common window `b` (all means, one window):
* `V_mono`: with nonnegative meaning increments, a later window never lowers
  the expected amount; the evaluation at `b` can only undercount the actual
  window [t_s, τ_R] (τ_R ≥ b).
* `rank_agrees_if_equal_tail`: the ranking at `b` is the ranking at τ_R unless
  the means differ in the part (b, τ_R] not yet represented. This is what
  expansion of the domain is good for: it brings that part into the window.
* `windowed_pick_max`: on the common window, the common-full-amount argument
  (`CommonFullAmount`) gives the maximal element. -/

namespace ATI.Reconstruction.RatchetWindow

/-- The direct frontier: at each time, the farthest modeled point, at least
the present. -/
structure Direct where
  F : ℕ → ℕ
  ge_time : ∀ t, t ≤ F t

/-- The historical ratchet. -/
def B (D : Direct) : ℕ → ℕ
  | 0 => D.F 0
  | t + 1 => max (B D t) (D.F (t + 1))

theorem B_step (D : Direct) (t : ℕ) : B D (t + 1) = max (B D t) (D.F (t + 1)) :=
  rfl

theorem B_le_succ (D : Direct) (t : ℕ) : B D t ≤ B D (t + 1) :=
  le_max_left _ _

/-- R1: the ratchet never moves back. -/
theorem B_mono (D : Direct) : Monotone (B D) :=
  monotone_nat_of_le_succ (B_le_succ D)

/-- R2: the ratchet is at least the direct frontier. -/
theorem F_le_B (D : Direct) (t : ℕ) : D.F t ≤ B D t := by
  cases t with
  | zero => exact le_rfl
  | succ t => exact le_max_right _ _

/-- The ratchet is never behind the present. -/
theorem B_ge_time (D : Direct) (t : ℕ) : t ≤ B D t :=
  (D.ge_time t).trans (F_le_B D t)

/-- R7 (collapse): a cut actually used by an evaluation at `t` is modeled at
`t` (FNA), hence lies within the ratchet. -/
theorem used_cut_le_ratchet (D : Direct) (t : ℕ) (used : ℕ → Prop)
    (fna : ∀ T, used T → T ≤ D.F t) : ∀ T, used T → T ≤ B D t :=
  fun T hT => (fna T hT).trans (F_le_B D t)

/-- τ_R over the (finite, nonempty) set of P*-bearing times. -/
def tauR (D : Direct) (S : Finset ℕ) (h : S.Nonempty) : ℕ :=
  S.sup' h (B D)

/-- R4/R6: at every P*-bearing time the ratchet is at most τ_R. -/
theorem B_le_tauR (D : Direct) (S : Finset ℕ) (h : S.Nonempty) {t : ℕ}
    (ht : t ∈ S) : B D t ≤ tauR D S h :=
  Finset.le_sup' (B D) ht

/-- R5: τ_R is the ratchet value at the last P*-bearing time. -/
theorem tauR_eq_last (D : Direct) (S : Finset ℕ) (h : S.Nonempty) :
    tauR D S h = B D (S.max' h) := by
  apply le_antisymm
  · exact Finset.sup'_le h (B D) (fun s hs => B_mono D (Finset.le_max' S s hs))
  · exact Finset.le_sup' (B D) (Finset.max'_mem S h)

/-- Speed: the ratchet moves exactly when the new direct frontier passes it. -/
theorem advances_iff (D : Direct) (t : ℕ) :
    B D t < B D (t + 1) ↔ B D t < D.F (t + 1) := by
  rw [B_step]
  simp [lt_max_iff]

/-- Speed: with a constant modeling radius the window advances with time. -/
theorem B_const_radius (D : Direct) (r : ℕ) (hF : ∀ t, D.F t = t + r) (t : ℕ) :
    B D t = t + r := by
  induction t with
  | zero => simp [B, hF]
  | succ n ih =>
    rw [B_step, ih, hF]
    exact max_eq_right (by omega)

/-- Speed: if no model reaches past the current ratchet, it stays put. -/
theorem B_stall (D : Direct) (t : ℕ) :
    ∀ d, (∀ s, t < s → s ≤ t + d → D.F s ≤ B D t) → B D (t + d) = B D t
  | 0, _ => rfl
  | d + 1, h => by
    have ih := B_stall D t d (fun s h1 h2 => h s h1 (by omega))
    rw [show t + (d + 1) = (t + d) + 1 by omega, B_step, ih]
    exact max_eq_left (h (t + d + 1) (by omega) (by omega))

section Window

variable {Means Ω : Type*} [Fintype Ω]

/-- Meaning accumulated in the window [0, b] under means `m` in case `ω`,
from the per-period increments `dM`. -/
def windowM (dM : Means → Ω → ℕ → ℚ) (b : ℕ) (m : Means) (ω : Ω) : ℚ :=
  ∑ k ∈ Finset.range (b + 1), dM m ω k

/-- The evaluation of `m` on the common window `b`. -/
def V (p : Ω → ℚ) (dM : Means → Ω → ℕ → ℚ) (b : ℕ) (m : Means) : ℚ :=
  ∑ ω, p ω * windowM dM b m ω

theorem windowM_mono {dM : Means → Ω → ℕ → ℚ} (hdM : ∀ m ω k, 0 ≤ dM m ω k)
    {b b' : ℕ} (h : b ≤ b') (m : Means) (ω : Ω) :
    windowM dM b m ω ≤ windowM dM b' m ω :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (by
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega)
    (fun k _ _ => hdM m ω k)

/-- A later window never lowers the expected amount: the evaluation on the
current window can only undercount the actual window. -/
theorem V_mono {p : Ω → ℚ} {dM : Means → Ω → ℕ → ℚ} (hp : ∀ ω, 0 ≤ p ω)
    (hdM : ∀ m ω k, 0 ≤ dM m ω k) {b b' : ℕ} (h : b ≤ b') (m : Means) :
    V p dM b m ≤ V p dM b' m :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (windowM_mono hdM h m ω) (hp ω))

/-- The ranking on the current window `b` is the ranking on the later window
`τ` unless the two means differ in the part not yet represented. -/
theorem rank_agrees_if_equal_tail (p : Ω → ℚ) (dM : Means → Ω → ℕ → ℚ)
    (b τ : ℕ) (a c : Means)
    (htail : V p dM τ a - V p dM b a = V p dM τ c - V p dM b c) :
    V p dM b a < V p dM b c ↔ V p dM τ a < V p dM τ c := by
  constructor
  · intro h; linarith
  · intro h; linarith

/-- On the common window, the common-full-amount argument gives the maximal
element: a nonnegative expected unrealized amount for every feasible means and
saturation of the choice. -/
theorem windowed_pick_max (p : Ω → ℚ) (dM : Means → Ω → ℕ → ℚ) (b : ℕ)
    (c : Means) (f : ℚ) (feas : Means → Prop) (hsat : V p dM b c = f)
    (hrem : ∀ m, feas m →
      0 ≤ CommonFullAmount.unrealized (V p dM b) (fun _ => f) m) :
    ∀ m, feas m → V p dM b m ≤ V p dM b c :=
  CommonFullAmount.max_of_bound_and_saturation
    (CommonFullAmount.bound_of_unrealized (fun _ => rfl) hrem) hsat

end Window

end ATI.Reconstruction.RatchetWindow
