import ATI.Reconstruction.PurposeLifecycle

/-! 目的量：沿目的方向产生的意义量。
This finite event-indexed model uses the actual realization window, not
alternative histories. Indices count actual interactions, not empty clock ticks.
No GoalProgress.Representation or numerical target equivalence is an input.
-/
namespace ATI.Reconstruction.FactualPurposeQuantity
open PurposeStructure PurposeLifecycle

universe s t o v
variable {State : Type s} {Token : Type t} {Outcome : Type o} {Value : Type v}
variable {M : Model State Token Outcome} {P : Purpose M}

/-- A possible purpose's actual realization, including actual dominance.
`meaning k` counts the kth interaction after purpose generation, with no
direct/indirect-event exclusion. Positivity is Paper I's event-magnitude rule. -/
structure Realization (H : Episode P) (C : Magnitude.Carrier Value) where
  resolution : Resolution H
  state : Nat → State
  dominance : ∀ now, H.generated ≤ now → now < resolution.finish →
    Governs P (state now)
  meaning : Nat → Value
  positive : ∀ k, k < resolution.finish - H.generated → C.lt C.zero (meaning k)

/-- x is eventual factual achievement, not achievement by the present time. -/
noncomputable def x (H : Episode P) : Nat := by
  classical
  exact if Possible H then 1 else 0

/-- D10 at a prefix of the supplied realization window. No duration division. -/
noncomputable def Q (H : Episode P) (C : Magnitude.Carrier Value)
    (meaning : Nat → Value) (finish now : Nat) : Value := by
  classical
  exact if Possible H then
    Magnitude.cumulative C meaning (min (now - H.generated) (finish - H.generated))
  else C.zero

theorem impossible_has_zero_quantity (H : Episode P) (C : Magnitude.Carrier Value)
    (meaning : Nat → Value) (finish now : Nat) (impossible : Impossible H) :
    Q H C meaning finish now = C.zero := by
  change ¬ Possible H at impossible
  simp [Q, impossible]

variable (H : Episode P) (C : Magnitude.Carrier Value) (R : Realization H C)
include C R

theorem realization_is_possible : Possible H :=
  ⟨R.resolution.finish, R.resolution.after_generation, R.resolution.target_at_finish⟩

theorem possible_indicator_one : x H = 1 := by
  simp [x, realization_is_possible H C R]

def realizedMeaning : Value :=
  Magnitude.cumulative C R.meaning (R.resolution.finish - H.generated)

theorem quantity_formula (now : Nat) :
    Q H C R.meaning R.resolution.finish now =
      Magnitude.cumulative C R.meaning
        (min (now - H.generated) (R.resolution.finish - H.generated)) := by
  simp [Q, realization_is_possible H C R]

theorem achieved_quantity_fixed (now : Nat) (achieved : AchievedBy H now) :
    Q H C R.meaning R.resolution.finish now = realizedMeaning H C R := by
  rw [quantity_formula]
  have reached := (achieved_iff_endpoint_reached H R.resolution now).mp achieved
  have bound : R.resolution.finish - H.generated ≤ now - H.generated := by omega
  rw [Nat.min_eq_right bound]
  rfl

theorem unachieved_quantity_strictly_lower (now : Nat)
    (started : H.generated ≤ now) (unachieved : ¬ AchievedBy H now) :
    C.lt (Q H C R.meaning R.resolution.finish now) (realizedMeaning H C R) := by
  have notReached : ¬ R.resolution.finish ≤ now := by
    intro h
    exact unachieved ((achieved_iff_endpoint_reached H R.resolution now).mpr h)
  have early : now - H.generated < R.resolution.finish - H.generated := by omega
  rw [quantity_formula, Nat.min_eq_left (Nat.le_of_lt early)]
  exact Magnitude.cumulative_strict_until C R.meaning _ R.positive early (Nat.le_refl _)

/-- 峰值 means an attained upper bound of this purpose's factual Q values.
It is not defined by target achievement or by the endpoint value. -/
def Peak (value : Value) : Prop :=
  (∃ now, H.generated ≤ now ∧ Q H C R.meaning R.resolution.finish now = value) ∧
  ∀ now, H.generated ≤ now →
    Magnitude.LE C (Q H C R.meaning R.resolution.finish now) value

theorem realized_meaning_is_peak : Peak H C R (realizedMeaning H C R) := by
  constructor
  · refine ⟨R.resolution.finish, R.resolution.after_generation, ?_⟩
    exact achieved_quantity_fixed H C R _
      ((achieved_iff_endpoint_reached H R.resolution _).mpr (Nat.le_refl _))
  · intro now _
    rw [quantity_formula]
    exact Magnitude.finite_terminal_dominates C R.meaning _ R.positive _ (Nat.min_le_right _ _)

theorem peak_unique (value : Value) (peak : Peak H C R value) :
    value = realizedMeaning H C R := by
  obtain ⟨time, started, same⟩ := peak.1
  have upper := (realized_meaning_is_peak H C R).2 time started
  rw [same] at upper
  obtain ⟨atEnd, startEnd, sameEnd⟩ := (realized_meaning_is_peak H C R).1
  have lower := peak.2 atEnd startEnd
  rw [sameEnd] at lower
  exact Magnitude.le_antisymm C upper lower

/-- 可能目的中：目的量达到事实峰值，当且仅当已经达成。
The reverse implication is a contradiction with the missing positive history. -/
theorem quantity_at_peak_iff_achieved (now : Nat) (started : H.generated ≤ now)
    (value : Value) (peak : Peak H C R value) :
    Q H C R.meaning R.resolution.finish now = value ↔ AchievedBy H now := by
  rw [peak_unique H C R value peak]
  constructor
  · intro equality
    apply Classical.byContradiction
    intro unfinished
    have lower := unachieved_quantity_strictly_lower H C R now started unfinished
    rw [equality] at lower
    exact C.lt_irrefl _ lower
  · exact achieved_quantity_fixed H C R now

end ATI.Reconstruction.FactualPurposeQuantity
