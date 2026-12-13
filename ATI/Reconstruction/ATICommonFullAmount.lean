import ATI.Reconstruction.ATIRespectsReality

/-! # One full amount and P*'s maximal element (ATI, Paper II, L-FIX (iii))

The choice is shown maximal without any advancement relation and without any
order on scores: no `advances`, no `q lower < q higher`, no `ConeAdvance`, no
`Picks`/`PicksOn`, and the form of the evaluation `V` is never used.

Three ingredients, each named:

| Ingredient | Content | Source |
|---|---|---|
| Common full amount | while evaluating any means, the estimate of P*'s one full amount F is the same number | L-FIX: `Fq_indep`, `condEst_const_of_indep` (already proved) |
| Saturation of the choice | under the chosen means, P*'s purpose quantity and F are the same quantity | `Mq_eq_Fq_on_pick` (by construction) |
| Expected degree at most complete | the expected unrealized amount E_m(F) − E_m(Q) is not negative | P*'s evaluation of every means is its expected degree of realization of P* (L-FIX (iii), D10); a degree of realization does not exceed complete realization. |

Inputs and unknowns. The representation `W` (means, cases, weights,
dynamics, feasibility `W.D.feasible`) is fixed before choice. Feasibility and
P*'s purpose-quantity readout `expectedQ W` take neither the evaluation nor
the estimates as arguments: no trial value of the full amount can make a
feasible means infeasible or truncate its purpose quantity. The unknowns are
the estimates, the evaluation and the choice. A contradiction is resolved by
rejecting a trial value of the unknowns, never by revising an input.

Three notions are kept apart: feasible (`W.D.feasible`, an input), directed
(`expectedQ`, every M counts as P*'s purpose quantity, an input), faithful
(`Faithful`: the expected purpose quantity reaches the full-amount estimate,
a property of the solution). The chosen means is faithful (`pick_faithful`);
faithful means have equal expected M (`faithful_equal`); under the bound, a
feasible means is faithful iff it is maximal (`faithful_iff_max`).

Coverage (χ ≡ 1 for P*): every M in P*'s window counts as P*'s purpose
quantity, so P*'s purpose quantity read under `m` is the M along the course
of events of `m` (`expectedQ`).

Results:
* `bound_of_unrealized`: with a common full-amount estimate, a nonnegative
  unrealized amount in every evaluation bounds every purpose-quantity
  estimate by that one number.
* `max_of_bound_and_saturation`: the bound plus saturation gives the maximal
  element.
* `pick_max`: in the world model, the chosen means has the largest expected M.
* `estimate_ge_all`: A's estimate of F is at least every represented expected M.
* `unrealized_neg_of_exceeds`: the 6/9 assignment (common full amount 6, a
  represented purpose quantity 9) has a negative unrealized amount, so it is
  not a joint representation satisfying D10. What is excluded is the estimate
  6, not the means with 9.

Each branch is not given a full amount of its own: the full amount used in
every evaluation is the one estimate of F (L-FIX). Comparing a branch only
with prefixes of its own window (`SelfPeak`, `endpoint_peak`) would give each
branch its own full amount, i.e. F varying with the means.

Transparency (`unrealized_nonneg_iff_max`): given saturation, the D10
condition is equivalent to maximality. The D10 condition is stated about each
evaluation separately (E_m(F) and E_m(Q) under the same supposition); it
mentions no other means and no order. The bound is at the level of
expectations; a case-by-case bound would be reading 2. -/

namespace ATI.Reconstruction.CommonFullAmount

open EvalFixedPoint RespectsReality

section Abstract

variable {Means : Type*}

/-- Expected unrealized amount while evaluating `m`: the estimate of the full
amount minus the estimate of the purpose quantity, both under `m`. Both are
meaning quantities, so the difference is a meaning quantity. -/
def unrealized (EQ EF : Means → ℚ) (m : Means) : ℚ := EF m - EQ m

/-- With a common full-amount estimate, a nonnegative unrealized amount in
every evaluation bounds every purpose-quantity estimate by that one number. -/
theorem bound_of_unrealized {EQ EF : Means → ℚ} {f : ℚ} {feas : Means → Prop}
    (hfix : ∀ m, EF m = f) (hrem : ∀ m, feas m → 0 ≤ unrealized EQ EF m) :
    ∀ m, feas m → EQ m ≤ f := by
  intro m hm
  have h := hrem m hm
  unfold unrealized at h
  rw [hfix m] at h
  linarith

/-- The common bound plus saturation of the choice gives the maximal element. -/
theorem max_of_bound_and_saturation {EQ : Means → ℚ} {f : ℚ} {c : Means}
    {feas : Means → Prop} (hb : ∀ m, feas m → EQ m ≤ f) (hsat : EQ c = f) :
    ∀ m, feas m → EQ m ≤ EQ c := by
  intro m hm
  rw [hsat]
  exact hb m hm

/-- A represented purpose quantity above the common full amount makes the
unrealized amount negative. -/
theorem unrealized_neg_of_exceeds {EQ EF : Means → ℚ} {f : ℚ}
    (hfix : ∀ m, EF m = f) {b : Means} (hb : f < EQ b) :
    unrealized EQ EF b < 0 := by
  unfold unrealized
  rw [hfix b]
  linarith

/-- Transparency: given saturation, the D10 condition and maximality are
equivalent. -/
theorem unrealized_nonneg_iff_max {EQ EF : Means → ℚ} {f : ℚ} {c : Means}
    {feas : Means → Prop} (hfix : ∀ m, EF m = f) (hsat : EQ c = f) :
    (∀ m, feas m → 0 ≤ unrealized EQ EF m) ↔ ∀ m, feas m → EQ m ≤ EQ c := by
  constructor
  · intro h
    exact max_of_bound_and_saturation (bound_of_unrealized hfix h) hsat
  · intro h m hm
    unfold unrealized
    rw [hfix m, ← hsat]
    linarith [h m hm]

end Abstract

section World

variable {Means : Type*} [Fintype Means] {Ω Path : Type*} [Fintype Ω]
variable (W : WorldModel Means Ω Path)

/-- P*'s purpose quantity read while evaluating `m`. By coverage (χ ≡ 1)
every M in P*'s window counts, so it is the expected M along the course of
events of `m`. -/
def expectedQ : Means → ℚ := W.condEst W.Mq

/-- The estimate of P*'s one full amount F used while evaluating `m`. -/
def expectedF (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) : Means → ℚ :=
  W.condEst (W.Fq V Fm)

/-- Faithfulness, distinct from feasibility and directionality: a means is
faithful when its expected purpose quantity reaches the full-amount estimate. -/
def Faithful (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) (m : Means) : Prop :=
  expectedQ W m = expectedF W V Fm m

/-- The chosen means is faithful (saturation). -/
theorem pick_faithful (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) :
    Faithful W V Fm (W.G (V Fm)) :=
  rfl

/-- Two faithful means have the same expected purpose quantity: there is one
full amount. -/
theorem faithful_equal (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    {a b : Means} (ha : Faithful W V Fm a) (hb : Faithful W V Fm b) :
    expectedQ W a = expectedQ W b := by
  unfold Faithful at ha hb
  rw [ha, hb]
  exact W.condEst_const_of_indep (W.Fq V Fm) (W.Fq_indep V Fm) a b

/-- The expected degree of realization of P* under `m` does not exceed
complete realization: the expected unrealized amount is not negative. P*'s
evaluation of every means is such a degree, against P*'s one full amount, not
against a path. It compares the two estimates under the same supposition `m`
and mentions no other means. -/
def D10Remainder (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) : Prop :=
  ∀ m, W.D.feasible m → 0 ≤ unrealized (expectedQ W) (expectedF W V Fm) m

/-- L-FIX: the full-amount estimate is common to every evaluation. -/
theorem expectedF_common (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (m : Means) : expectedF W V Fm m = expectedF W V Fm (W.G (V Fm)) :=
  W.condEst_const_of_indep (W.Fq V Fm) (W.Fq_indep V Fm) m (W.G (V Fm))

/-- Saturation of the choice: under the chosen means, P*'s purpose quantity
and F are the same quantity. -/
theorem expectedQ_pick (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) :
    expectedQ W (W.G (V Fm)) = expectedF W V Fm (W.G (V Fm)) :=
  rfl

/-- The chosen means has the largest expected M. No order on scores and no
form of `V` is used. -/
theorem pick_max (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (h : D10Remainder W V Fm) :
    ∀ m, W.D.feasible m → expectedQ W m ≤ expectedQ W (W.G (V Fm)) :=
  max_of_bound_and_saturation
    (bound_of_unrealized (fun m => expectedF_common W V Fm m) h)
    (expectedQ_pick W V Fm)

/-- Under the bound, a feasible means is faithful if and only if it has the
largest expected M among the feasible means (the chosen means being feasible). -/
theorem faithful_iff_max (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (h : D10Remainder W V Fm) (hpick : W.D.feasible (W.G (V Fm)))
    {m : Means} (hm : W.D.feasible m) :
    Faithful W V Fm m ↔ ∀ m', W.D.feasible m' → expectedQ W m' ≤ expectedQ W m := by
  have hfix : ∀ k, expectedF W V Fm k = expectedF W V Fm (W.G (V Fm)) :=
    fun k => expectedF_common W V Fm k
  have hb := bound_of_unrealized hfix h
  constructor
  · intro hf m' hm'
    have e : expectedQ W m = expectedF W V Fm (W.G (V Fm)) :=
      (show expectedQ W m = expectedF W V Fm m from hf).trans (hfix m)
    rw [e]
    exact hb m' hm'
  · intro hmax
    unfold Faithful
    rw [hfix m]
    apply le_antisymm (hb m hm)
    rw [← expectedQ_pick W V Fm]
    exact hmax _ hpick

/-- A's estimate of F is at least every represented expected M. -/
theorem estimate_ge_all (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (hE : W.IsEstimateOfF V Fm) (hrem : D10Remainder W V Fm) (m m' : Means)
    (hm' : W.D.feasible m') : expectedQ W m' ≤ Fm m := by
  rw [hE m]
  change expectedQ W m' ≤ expectedF W V Fm m
  rw [expectedF_common W V Fm m, ← expectedQ_pick W V Fm]
  exact pick_max W V Fm hrem m' hm'

end World

end ATI.Reconstruction.CommonFullAmount
