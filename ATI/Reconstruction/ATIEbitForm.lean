import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Form of Ebit at finite resolution

Paper I, Lemma A.2a and Proposition A.5(ii).

The coupling realized in an effective event `e` has `Nₑ` state transitions
distinguishable at its resolution; together with leaving the state unchanged,
which is no event, it has `Nₑ + 1` distinguishable outcomes. The event
contributes `log₂ (Nₑ + 1)`, the binary width needed to single out the
outcome that occurred. Recording occurrence and transition as two separate
coordinates would leave combinations that cannot occur, which a minimal
expression removes. The Ebit of a finite history is the sum of these terms;
it is a nonnegative real and is not rounded.

* `term_ge_one`: every effective event (`N ≥ 1`) contributes at least one unit.
* `ebit_union`: the sum over disjoint parts is the sum of the parts
  (partition invariance, Paper I, Lemma 1.6).
* `ebit_ge_card`: a history carries at least as many units as it has events.
* `ebit_eq_logb_prod`: Ebit = log₂ ∏ (Nₑ + 1).
* `logb_27`, `ceil_logb_three`, `ceil_logb_27`, `rounding_not_additive`:
  three events with `N = 2` give `6` when each is rounded and `5` when they
  are rounded jointly; a rounded value would depend on how the history is
  divided, so the value is not rounded.
* `values_bounded_finite`: below any bound only finitely many values
  `log₂ K` occur, so Ebit is discrete without being an integer.
* `ebitValue_eq_iff`: `log₂ K₁ = log₂ K₂ ↔ K₁ = K₂`; equal values are an
  exact coincidence of two integers. The equation does not recover the
  events: one event with `N = 5` and two with `N = 1, 2` give `log₂ 6`.
* `finite_of_bounded_ebit`: a set of events whose finite parts have bounded
  Ebit is finite (local finiteness, Paper I, Lemma A.2b). -/

namespace ATI.Reconstruction.EbitForm

/-- Contribution of one effective event whose coupling has `N` distinguishable
transitions, hence `N + 1` distinguishable outcomes. -/
noncomputable def term (N : ℕ) : ℝ := Real.logb 2 ((N : ℝ) + 1)

/-- Ebit of a finite history: the events `E`, each with its `N`. -/
noncomputable def ebit {ι : Type*} (E : Finset ι) (N : ι → ℕ) : ℝ :=
  ∑ e ∈ E, term (N e)

theorem term_ge_one {N : ℕ} (hN : 1 ≤ N) : 1 ≤ term N := by
  unfold term
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

theorem ebit_union {ι : Type*} [DecidableEq ι] (E F : Finset ι) (N : ι → ℕ)
    (h : Disjoint E F) : ebit (E ∪ F) N = ebit E N + ebit F N := by
  unfold ebit
  exact Finset.sum_union h

theorem ebit_ge_card {ι : Type*} (E : Finset ι) (N : ι → ℕ)
    (h : ∀ e ∈ E, 1 ≤ N e) : (E.card : ℝ) ≤ ebit E N := by
  unfold ebit
  calc (E.card : ℝ) = ∑ e ∈ E, (1 : ℝ) := by simp
    _ ≤ ∑ e ∈ E, term (N e) :=
        Finset.sum_le_sum (fun e he => term_ge_one (h e he))

theorem ebit_eq_logb_prod {ι : Type*} (E : Finset ι) (N : ι → ℕ) :
    ebit E N = Real.logb 2 (∏ e ∈ E, ((N e : ℝ) + 1)) := by
  unfold ebit term
  simp only [Real.logb]
  rw [Real.log_prod (fun e _ => by positivity), Finset.sum_div]

/-- `log₂ (2^n) = n`. -/
lemma logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Three events with `N = 2` taken jointly: `log₂ 27 = 3 · log₂ 3`. -/
theorem logb_27 : Real.logb 2 27 = 3 * Real.logb 2 3 := by
  rw [show (27 : ℝ) = 3 ^ 3 by norm_num]
  simp only [Real.logb]
  rw [Real.log_pow]
  push_cast
  ring

theorem ceil_logb_three : ⌈Real.logb 2 3⌉ = 2 := by
  have h1 : Real.logb 2 ((2 : ℝ) ^ 1) < Real.logb 2 3 :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.logb 2 3 < Real.logb 2 ((2 : ℝ) ^ 2) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  rw [logb_two_pow] at h1 h2
  have h1' : (1 : ℝ) < Real.logb 2 3 := by simpa using h1
  have h2' : Real.logb 2 3 < 2 := by simpa using h2
  rw [Int.ceil_eq_iff]
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

theorem ceil_logb_27 : ⌈Real.logb 2 27⌉ = 5 := by
  have h1 : Real.logb 2 ((2 : ℝ) ^ 4) < Real.logb 2 27 :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.logb 2 27 < Real.logb 2 ((2 : ℝ) ^ 5) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  rw [logb_two_pow] at h1 h2
  have h1' : (4 : ℝ) < Real.logb 2 27 := by simpa using h1
  have h2' : Real.logb 2 27 < 5 := by simpa using h2
  rw [Int.ceil_eq_iff]
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- Rounding event by event (`3 · ⌈log₂ 3⌉ = 6`) and rounding jointly
(`⌈log₂ 27⌉ = 5`) disagree, although `log₂ 27 = 3 · log₂ 3`. -/
theorem rounding_not_additive : 3 * ⌈Real.logb 2 3⌉ ≠ ⌈Real.logb 2 27⌉ := by
  rw [ceil_logb_three, ceil_logb_27]
  norm_num

/-- Below any bound `B` the possible values `log₂ K` (`K ≥ 1`) are finitely
many. -/
theorem values_bounded_finite (B : ℕ) :
    {x : ℝ | ∃ K : ℕ, 1 ≤ K ∧ x = Real.logb 2 K ∧ x ≤ B}.Finite := by
  apply Set.Finite.subset
    ((Finset.range (2 ^ B + 1)).image (fun K : ℕ => Real.logb 2 K)).finite_toSet
  rintro x ⟨K, hK, rfl, hle⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hKB : K ≤ 2 ^ B := by
    have h := (Real.logb_le_iff_le_rpow (by norm_num) hKpos).mp hle
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨K, Finset.mem_range.mpr (by omega), rfl⟩

/-- Equality of two Ebit values `log₂ K` holds exactly when the integers
`K` (products of `N + 1`) are equal. -/
theorem ebitValue_eq_iff {K₁ K₂ : ℕ} (h₁ : 1 ≤ K₁) (h₂ : 1 ≤ K₂) :
    Real.logb 2 (K₁ : ℝ) = Real.logb 2 (K₂ : ℝ) ↔ K₁ = K₂ := by
  have hp₁ : (0 : ℝ) < K₁ := Nat.cast_pos.mpr (by omega)
  have hp₂ : (0 : ℝ) < K₂ := Nat.cast_pos.mpr (by omega)
  constructor
  · intro h
    have := Real.logb_injOn_pos (b := 2) (by norm_num)
      (Set.mem_Ioi.mpr hp₁) (Set.mem_Ioi.mpr hp₂) h
    exact_mod_cast this
  · rintro rfl
    rfl

/-- Local finiteness (Paper I, Lemma A.2b): if every event of a set `S`
carries at least one unit and every finite part of `S` has Ebit at most `B`,
then `S` is finite. A stretch of history over which M increases by a finite
amount therefore contains finitely many events. -/
theorem finite_of_bounded_ebit {ι : Type*} (S : Set ι) (N : ι → ℕ) (B : ℝ)
    (hN : ∀ e ∈ S, 1 ≤ N e)
    (hB : ∀ F : Finset ι, (↑F : Set ι) ⊆ S → ebit F N ≤ B) : S.Finite := by
  by_contra hinf
  obtain ⟨F, hFS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈B⌉₊ + 1)
  have h1 := ebit_ge_card F N (fun e he => hN e (hFS he))
  have h2 := hB F hFS
  have h3 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
  rw [hcard] at h1
  push_cast at h1
  linarith

end ATI.Reconstruction.EbitForm
