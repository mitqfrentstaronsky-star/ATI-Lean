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

/-! # Completion events: no completion event, unrealizable, self-negating

A purpose is realized by an event in the actual history: at some time label
the history-state enters the target (D7). The finite prefix is a condition on
the realization event, not on what a purpose may be about. Properties of a
whole infinite history, such as "X forever from some time on" or "X
infinitely often", have physical content and can bear on decisions; what
they lack is a time at which their holding is a realization event. Their
mathematical holding over an infinite history is not identified with a
purpose being realized.

Three properties are kept apart:
* no completion event (`AtInfinity`): realized at no time label;
* unrealizable (D8, Pimp): the means give the target different chances, so
  it can govern selection, but the actual history never reaches it; this is
  settled afterwards and is not formalized here;
* self-negating, R(P) ⟺ ¬R(P): no consistent truth assignment; not
  formalized here.

Results:
* `atInfinity_iff_never`: realized at infinity is realized at no time label.
  This has no formal contradiction in it.
* `atInfinity_not_realizationRelevant`: if in every represented branch the
  target is realized at no time label, every means gives realization
  probability 0, so no means advances its realization and it cannot govern
  selection as a realization target (D7 dominance).
* `always_not_realizationRelevant`: the same for a target realized whatever
  is done, such as "the time reaches t" regardless of the holder.

Not shown here: that a purpose demanding realization at infinity is the
self-negating purpose. That needs a separate argument from the realization
conditions of purposes. -/

namespace ATI.Reconstruction.CompletionContent

open Classical

/-- Reached at some time label. -/
def Reached (reach : ℕ → Prop) : Prop := ∃ t, reach t

/-- "Reached at infinity": reached at no time label. -/
def AtInfinity (reach : ℕ → Prop) : Prop := ∀ t, ¬ reach t

theorem atInfinity_iff_never (reach : ℕ → Prop) : AtInfinity reach ↔ ¬ Reached reach := by
  simp [AtInfinity, Reached]

variable {Means Ω : Type*} [Fintype Ω]

/-- The prospective probability that the target is reached, under means `m`,
over the represented branches with weights `p m` (D24). -/
noncomputable def prReach (p : Means → Ω → ℚ) (reach : Means → Ω → ℕ → Prop) (m : Means) : ℚ :=
  ∑ ω, p m ω * (if Reached (reach m ω) then 1 else 0)

/-- Realization-relevant: two represented means differ in the probability
that the target is realized. -/
def RealizationRelevant (pr : Means → ℚ) : Prop := ∃ m n, pr m ≠ pr n

/-- A target realized at no time label is not realization-relevant. -/
theorem atInfinity_not_realizationRelevant (p : Means → Ω → ℚ) (reach : Means → Ω → ℕ → Prop)
    (h : ∀ m ω, AtInfinity (reach m ω)) : ¬ RealizationRelevant (prReach p reach) := by
  rintro ⟨m, n, hmn⟩
  apply hmn
  have hz : ∀ m, prReach p reach m = 0 := by
    intro m
    unfold prReach
    apply Finset.sum_eq_zero
    intro ω _
    rw [if_neg ((atInfinity_iff_never _).1 (h m ω))]
    ring
  rw [hz m, hz n]

/-- A target realized whatever is done is not realization-relevant either
(the branch weights of each means sum to one). -/
theorem always_not_realizationRelevant (p : Means → Ω → ℚ) (reach : Means → Ω → ℕ → Prop)
    (hp : ∀ m, ∑ ω, p m ω = 1) (h : ∀ m ω, Reached (reach m ω)) :
    ¬ RealizationRelevant (prReach p reach) := by
  rintro ⟨m, n, hmn⟩
  apply hmn
  have hz : ∀ m, prReach p reach m = 1 := by
    intro m
    unfold prReach
    rw [Finset.sum_congr rfl (fun ω _ => by rw [if_pos (h m ω), mul_one])]
    exact hp m
  rw [hz m, hz n]

end ATI.Reconstruction.CompletionContent
