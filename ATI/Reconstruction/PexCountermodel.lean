import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

/-! # A countermodel for T19's generation step: P_ex choosing 6

Purpose: to locate the logical nature of T19's gap (glossary §7), not to
repair it. All other results stay frozen.

Setting. One SE-open agent holds two purposes: an ordinary purpose (`station`) and
P_ex, "all held purposes are achieved". Two represented feasible means:
`false` (represented final M = 6) and `true` (represented final M = 9). Both
achieve every held purpose. The agent chooses `false`.

What is checked, in an abstract rendering of the relevant conditions:
* D16(i): some purpose is held;
* D16(iii) / O1: no two held purposes are in contradiction (no feasible means
  achieves both);
* D16(iv): every held purpose is achieved in the history of the choice, so
  every held purpose is possible;
* D16(ii) / O2: the held set is closed under the agent's derivation relation,
  for ANY derivation relation on these purposes. P* is not among them: the
  model's derivations never output "maximize M". This is exactly where T19's
  step 4 sits; the model does not decide whether that step is valid.
* D7, target-directed selection: a choice must not be strictly below another
  represented feasible means in advancement of the same target. Two readings
  of "advancement" are compared:
  - weak (each development's own full amount): degree = q / q;
  - common scale (one full amount F > 0 for all candidates): degree = q / F.

Result (`readings_decide`): under the weak reading, choosing 6 violates no
listed condition; under the common-scale reading, choosing 6 violates D7 for
every positive F. So, relative to this rendering, T19's generation step holds
exactly when D7's advancement compares represented paths on the common scale.

Resolved reading (author, glossary section 7): advancement is increase of the
progress coordinate R = M / F with one F fixed before the choice. So the
common-scale verdict is the one D7 gives; the weak reading is a legitimate
estimate of each candidate's own completion but not a comparison standard,
since it lets F vary with the candidate. The countermodel shows what the
weak reading would permit, not that it is a correct reading of D7.

Not shown: that the paper's full axiom set is satisfied (this is an abstract
rendering of D7 and D16, not the repository's `D16` module), or anything
about which reading of D7 is correct. No new axiom; no change to any frozen
result. -/

namespace ATI.Reconstruction.PexCountermodel

/-- The two held purposes. -/
inductive Goal
  | pex
  | station
  deriving DecidableEq

/-- Represented final M under each means: `false` gives 6, `true` gives 9. -/
def q (m : Bool) : ℚ := if m then 9 else 6

/-- Both means achieve the station purpose. -/
def stationAchieved (_ : Bool) : Prop := True

/-- Both purposes are held. -/
def held (_ : Goal) : Prop := True

/-- Achievement in the history of a means. P_ex is achieved when every other
held purpose is; the only other held purpose is `station`. -/
def achieved (m : Bool) : Goal → Prop
  | .station => stationAchieved m
  | .pex => stationAchieved m

/-- O1: two held purposes contradict when no means achieves both. -/
def Contradiction (g h : Goal) : Prop := ¬ ∃ m, achieved m g ∧ achieved m h

theorem achieved_all (m : Bool) (g : Goal) : achieved m g := by
  cases g <;> exact True.intro

theorem d16_i : ∃ g, held g := ⟨.station, True.intro⟩

theorem d16_iii (g h : Goal) : ¬ Contradiction g h :=
  fun hc => hc ⟨false, achieved_all false g, achieved_all false h⟩

/-- D16(iv) for the choice `false`: every held purpose is achieved in that
history, hence possible (D8). -/
theorem d16_iv : ∀ g, held g → achieved false g :=
  fun g _ => achieved_all false g

/-- D16(ii) / O2, relative to any derivation relation on these purposes. -/
theorem o2_closed (Derives : Goal → Prop) : ∀ g, Derives g → held g :=
  fun _ _ => True.intro

/-- D7, target-directed selection, for a given advancement degree. -/
def D7Admissible (deg : Bool → ℚ) (c : Bool) : Prop :=
  ∀ m, ¬ deg c < deg m

/-- Weak reading: each development's own full amount. -/
def weakDegree (m : Bool) : ℚ := q m / q m

/-- Common-scale reading: one full amount F for all candidates. -/
def commonDegree (F : ℚ) (m : Bool) : ℚ := q m / F

theorem weakDegree_eq_one (m : Bool) : weakDegree m = 1 := by
  cases m <;> norm_num [weakDegree, q]

theorem weak_admits_six : D7Admissible weakDegree false := by
  intro m h
  rw [weakDegree_eq_one, weakDegree_eq_one] at h
  exact lt_irrefl _ h

theorem common_excludes_six (F : ℚ) (hF : 0 < F) :
    ¬ D7Admissible (commonDegree F) false := by
  intro h
  apply h true
  show q false / F < q true / F
  rw [div_lt_div_iff_of_pos_right hF]
  norm_num [q]

/-- The countermodel: choosing 6 satisfies the listed D16 conditions and D7
under the weak reading, although more M was represented as available. -/
theorem pex_countermodel :
    (∃ g, held g) ∧ (∀ g h, ¬ Contradiction g h) ∧
      (∀ g, held g → achieved false g) ∧
      D7Admissible weakDegree false ∧ q false < q true :=
  ⟨d16_i, d16_iii, d16_iv, weak_admits_six, by norm_num [q]⟩

/-- The gap reduced to one named premise: the two readings of D7's
"advancement" give opposite verdicts on the same choice. -/
theorem readings_decide (F : ℚ) (hF : 0 < F) :
    D7Admissible weakDegree false ∧ ¬ D7Admissible (commonDegree F) false :=
  ⟨weak_admits_six, common_excludes_six F hF⟩

end ATI.Reconstruction.PexCountermodel
