import ATI.Reconstruction.FirstOrderPolicy
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max

/-! The full-amount dependency chain, layers 0–7.

| Layer | Proposition | Status in this file |
|---|---|---|
| 0 | One actual history; accumulation is monotone (T15) | `ActualHistory` |
| 1 | L-FFA: the factual full amount is unique | theorem |
| 2 | L-REF: under any supposed means, "the full amount" refers to that one factual amount (D21: supposed developments have no factual amount of their own) | `RefersToActual`, derived from one reality (`refersToActual_of_one_reality`): a full amount is taken from a history, and supposing a means yields no further history |
| 3 | D7: means are compared relative to one target | used in the contrapositive of layer 4 |
| 4 | L-FFD: means invariance, for EVERY purpose | theorem from layer 2 |
| 4' | Corollary: the estimate of a constant is the constant, E[F given m] = F | theorem from `PureQEvaluator` |
| 5a | A common positive F cancels: ranking by M / F is ranking by E[M] | theorem |
| 5b | Binary reading ("reaches F or not"): with F read off the means being evaluated, 6 and 9 are both self-consistent (evaluating 6, F = 6; evaluating 9, F = 9). Ratio reading with E(F) fixed by the joint system (L-FIX): the self-consistent F exists, is unique and is the largest represented value (`ratio_self_consistent_iff_max`, `_exists`, `_unique`) | theorems |
| 5c | Peak test: an evaluation passes iff its undominated means are not exceeded by any represented means. The positive direction passes for every model; the reverse direction fails on 6/9. The test is order-level: any strictly increasing transform of M / F passes identically | theorems |
| T19 → 5c | That T19's "peak" must be read through the 5c test at choice time | paper-level, see below |
| 6 | General progress coordinate R(t) = M up to t / F, for any possible purpose with positive finite full amount, on its actual window: R(start) = 0 (under the measurement convention M(start) = 0), 0 ≤ R ≤ 1, monotone (irreversible), strictly increasing across a positive interaction, R = 1 exactly when the full amount is reached | theorems, no new norm |
| 7 | F-invariance: for a common, fixed but unknown positive F, the exact-endpoint binary evaluation admits no F-independent ordering of represented amounts; the ratio evaluation does (not uniquely). Invariance does not fix direction: the reversed ratio is invariant too | theorems |
| 8 | Structure preservation: represented developments are valued by the same content and window rule as the actual history (`SameRule`, local). For P* (T19 content, 6.1.6, L-PCO window from generation to permanent M-freeze within T19's causal scope) the prospective quantity is expected represented window-M. Progress F3 and D24 F3 kept apart | theorems; `SameRule` is the one stated condition |

The final link, stated as a proof obligation rather than hidden in a
definition. In one actual history the peak of a monotone accumulation is its
final value (`actual_stages_below_final`), so "reach the actual peak" holds of
every history whatever is selected (`actual_peak_always_reached`). Read only as
a claim about the actual history, the target therefore excludes no means and
fails D7-NV (the weak reading, already excluded in `NonVacuity`). The only
non-vacuous content the target can have when the choice is made is the
comparison among represented means; by D21 this is a comparison of
representations, not of further actual histories. This file supplies the
formal pieces; the inference from them to T19's reading is the paper's
dilemma argument.

Purpose geometry. The point is the purpose's final state; the actual
history is the one path to it. Other connected paths are counterfactual
options: reality does not let them be chosen, so on the one reality χ = 1 on
exactly one path and 0 on the others (0 as not actual, not as failed; T14's 0
is a different case). A possible purpose has exactly one realizing path, and a
representation can acknowledge this, so among the represented feasible
options all but one are factually infeasible. We therefore do not compare
several realizations of one purpose across several realities; in one reality
we use several cognitive representations to find the one realizing path. The
branches of `OutcomeModel` are such representations, not further realities;
"feasible" in a choice means represented (deliberative) feasibility.

Objective standard and recognized indicator. Every purpose's progress is
objectively measured by M / F on its actual path (layer 6). Every purpose,
P* included, is evaluated by achievement; what differs is the indicator of
progress. M / F is a recognized indicator only once P* is held; before that an
agent uses proxy indicators carried by its purpose representations (time,
distance, effort), and ties between self-consistent options are broken by
factors such as neural noise. This is cognitive insufficiency, not a fault.

T19's step 4 (glossary §7). The target state is rewritten as the
progress coordinate R = M / F reaching 1, so advancement is increase of R. In the
comparison F is A's estimate E(F), not the factual full amount, which does not
exist yet when A compares. E(F) is fixed by the joint system of the evaluation,
the physical course of events and the choosing mechanism: every estimate used
while evaluating a means must be the expected M of the means the mechanism
picks, so E(F) is one positive number for every means compared, not set by
the means compared (L-FIX; module ATIEvalFixedPoint). Its value need not be known: 6 / E(F) <
9 / E(F) for every E(F) > 0 (`ratio_F_invariant`), so D7 excludes 6. The
comparison is E(M | m) / E(F), a ratio of estimates, so the ranking is by
E(M | m) (`ratio_ranking_eq_qhat_ranking`). The estimate enters as one number,
not case by case: dividing case by case by the M of an assumed choice makes
the ranking flip with that choice. A root written as "all my purposes
achieved" gives the same result: by L-QMI the quantity of failed purposes is
captured by the root, so the root's quantity is all of M. What the weak
reading and the binary fixed points have in common: both let the means being
evaluated set F. Remaining: coverage from M(A) to M(U) (L-IPT).

Tests retained: station purpose (achievement-only evaluation ties, ranking by
R does not), weak reading (means-indexed "full amount"), binary reading (two
fixed points when F is set by the choice), ratio reading (invariant under every
common positive F), reverse ratio (fails the peak test). No new axiom; no ArgMax
premise. -/
namespace ATI.Reconstruction.FullAmountChain
open FirstOrderPolicy

variable {Means : Type*} [Fintype Means] [DecidableEq Means]

/-! ## Layers 0–1 -/

/-- The one actual history, abstractly: accumulated M by stage, monotone (T15),
with the end of the window. -/
structure ActualHistory where
  accumulated : ℕ → ℚ
  freeze : ℕ
  monotone : Monotone accumulated

def factualFull (h : ActualHistory) : ℚ := h.accumulated h.freeze

/-- L-FFA: the factual full amount is a function of the one actual history. -/
theorem factual_full_unique (h : ActualHistory) (F F' : ℚ)
    (hF : F = factualFull h) (hF' : F' = factualFull h) : F = F' :=
  hF.trans hF'.symm

theorem actual_stages_below_final (h : ActualHistory) (t : ℕ)
    (ht : t ≤ h.freeze) : h.accumulated t ≤ factualFull h :=
  h.monotone ht

/-- In the actual history the peak is reached, whatever was selected. -/
theorem actual_peak_always_reached (h : ActualHistory) :
    h.accumulated h.freeze = factualFull h := rfl

/-! ## Layers 2–4 -/

/-- L-REF: a reading of "the full amount", possibly varying with the supposed
means, refers to the factual full amount of the one actual history. -/
def RefersToActual (h : ActualHistory) (R : Means → ℚ) : Prop :=
  ∀ m, R m = factualFull h

/-- One reality: supposing a means yields no further history. A represented
development is not a history (D21); the only history to take a full amount
from is the actual one. -/
def OneReality (h : ActualHistory) (world : Means → ActualHistory) : Prop :=
  ∀ m, world m = h

/-- L-REF derived. A reading of "the full amount under m" taken from a history
is the actual full amount. Denying L-REF needs a `world` that varies with the
means (several realities), or a full amount taken from a representation
rather than a history (the weak reading, `weak_reading_not_actual`). This
concerns factual reference, not estimation: F may be estimated, and its
estimate may change with information (D25). What is excluded is indexing the
estimate by the candidate means under comparison: E[F | m supposed chosen] =
E[M | m], which is the weak reading. The ranking needs no value of F
(`ratio_F_invariant`). -/
theorem refersToActual_of_one_reality {h : ActualHistory}
    {world : Means → ActualHistory} (one : OneReality h world) :
    RefersToActual h (fun m => factualFull (world m)) :=
  fun m => congrArg factualFull (one m)

/-- L-FFD: means invariance. Holds for every purpose. -/
theorem means_invariance {h : ActualHistory} {R : Means → ℚ}
    (hR : RefersToActual h R) (a b : Means) : R a = R b :=
  (hR a).trans (hR b).symm

/-- Contrapositive form of layer 4: a reading that varies with the means does
not refer to the one actual full amount, so the means are not being compared
against one target (D7). -/
theorem varying_reading_not_actual {h : ActualHistory} {R : Means → ℚ}
    {a b : Means} (hab : R a ≠ R b) : ¬ RefersToActual h R :=
  fun hR => hab (means_invariance hR a b)

/-- Weak reading: each means' own estimate as its "full amount". -/
theorem weak_reading_not_actual (V : PureQEvaluator) (h : ActualHistory) :
    ¬ RefersToActual h (qhat V sixNineOutcomeModel) := by
  intro hR
  have e := means_invariance hR false true
  obtain ⟨h6, h9⟩ := six_nine_conditional_values V
  rw [h6, h9] at e
  norm_num at e

/-- The weak reading coincides in value with the common-scale reading exactly
when every candidate's value already is F. Equal candidate values are not
enough: with all values 6 and F = 9 the weak reading gives 1, the common scale
2/3. The weak reading is a legitimate estimate of each candidate's own
completion; as a comparison standard it lets F vary with the candidate. -/
theorem weak_reading_faithful_iff {q : Means → ℚ} {F : ℚ} (hq : ∀ m, 0 < q m)
    (hF : 0 < F) : (∀ m, q m / q m = q m / F) ↔ ∀ m, q m = F := by
  constructor
  · intro h m
    have h1 := h m
    rw [div_self (ne_of_gt (hq m)), eq_div_iff (ne_of_gt hF), one_mul] at h1
    exact h1.symm
  · intro h m
    rw [h m]

/-- Station test: both routes arrive, so an achievement-only evaluation ties
them although their M differs. Ranking by progress R with one estimate E(F) for both
routes (L-FIX) does not tie them (`six_nine_ratio_ranks_nine`); an agent without M / F as a recognized
indicator still ties them, which is cognitive insufficiency, not a different
standard. -/
theorem station_ties_although_M_differs (V : PureQEvaluator) :
    ((fun _ : Bool => True) false ↔ (fun _ : Bool => True) true) ∧
      qhat V sixNineOutcomeModel false ≠ qhat V sixNineOutcomeModel true := by
  obtain ⟨h6, h9⟩ := six_nine_conditional_values V
  refine ⟨Iff.rfl, ?_⟩
  rw [h6, h9]
  norm_num

/-! ## Layer 4': the estimate of a constant -/

theorem sum_map_mul_const (F : ℚ) (ps : List ℚ) :
    (ps.map (fun p => p * F)).sum = ps.sum * F := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

theorem estimate_of_constant (V : PureQEvaluator) (F : ℚ) (ps : List ℚ)
    (hsum : ps.sum = 1) : V.value (ps.map (fun p => (p, F))) = F := by
  rw [pureQEvaluator_eq_expectation, List.map_map]
  have hcomp : ((fun pair : ℚ × ℚ => pair.1 * pair.2) ∘ (fun p => (p, F))) =
      (fun p => p * F) := by
    funext p
    rfl
  rw [hcomp, sum_map_mul_const, hsum, one_mul]

/-! ## Layer 5a: cancellation -/

theorem ratio_ranking_eq_qhat_ranking (V : PureQEvaluator)
    (B : OutcomeModel Means) {h : ActualHistory} {R : Means → ℚ}
    (hR : RefersToActual h R) (hpos : 0 < factualFull h) (a b : Means) :
    qhat V B a / R a < qhat V B b / R b ↔ qhat V B a < qhat V B b := by
  rw [hR a, hR b]
  exact div_lt_div_iff_of_pos_right hpos

theorem six_nine_ratio_ranks_nine (V : PureQEvaluator) {h : ActualHistory}
    {R : Bool → ℚ} (hR : RefersToActual h R) (hpos : 0 < factualFull h) :
    qhat V sixNineOutcomeModel false / R false <
      qhat V sixNineOutcomeModel true / R true := by
  rw [ratio_ranking_eq_qhat_ranking V sixNineOutcomeModel hR hpos]
  obtain ⟨h6, h9⟩ := six_nine_conditional_values V
  rw [h6, h9]
  norm_num

/-! ## Layer 5b: binary versus ratio fixed points -/

/-- Binary reading: a means advances the target iff it reaches F. -/
def Reaches (F x : ℚ) : Prop := F ≤ x

/-- F is self-consistent for the binary reading if some means with value F is
undominated when the target is "reach F". -/
def BinarySelfConsistent (q : Means → ℚ) (F : ℚ) : Prop :=
  ∃ m, q m = F ∧ ∀ m', Reaches F (q m') → Reaches F (q m)

/-- Both 6 and 9 are binary self-consistent. Here the full amount is read off
the means being evaluated: evaluating 6 takes 6 as the F, evaluating 9 takes 9.
The two fixed points arise because the input of the evaluation sets F. Once
E(F) is fixed by the joint system instead (L-FIX), ratio
self-consistency leaves one (`ratio_self_consistent_unique`). -/
theorem binary_two_fixed_points (V : PureQEvaluator) :
    BinarySelfConsistent (qhat V sixNineOutcomeModel) 6 ∧
      BinarySelfConsistent (qhat V sixNineOutcomeModel) 9 := by
  obtain ⟨h6, h9⟩ := six_nine_conditional_values V
  exact ⟨⟨false, h6, fun _ _ => le_of_eq h6.symm⟩,
    ⟨true, h9, fun _ _ => le_of_eq h9.symm⟩⟩


/-! ## Layer 5c: the peak test (order level) -/


/-! ## Layer 6: the general progress coordinate

For any possible purpose whose actual window has a positive finite full amount
F, the progress coordinate is the realized fraction of F. It records the
transition of the purpose from not yet achieved (R < 1) to achieved (R = 1).
Scope: possible purposes on their actual realization window only; an
impossible purpose has no realized full amount, so nothing here applies to it.
`h0` is the measurement convention that nothing is accumulated at the
window's start. -/

def progress (h : ActualHistory) (t : ℕ) : ℚ :=
  h.accumulated t / factualFull h

theorem progress_start (h : ActualHistory) (h0 : h.accumulated 0 = 0) :
    progress h 0 = 0 := by
  simp [progress, h0]

theorem progress_end (h : ActualHistory) (hF : 0 < factualFull h) :
    progress h h.freeze = 1 := by
  show factualFull h / factualFull h = 1
  exact div_self (ne_of_gt hF)

/-- Irreversibility: progress never goes back. -/
theorem progress_monotone (h : ActualHistory) (hF : 0 < factualFull h)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) : progress h t₁ ≤ progress h t₂ :=
  (div_le_div_iff_of_pos_right hF).mpr (h.monotone ht)

/-- A positive interaction between two stages strictly advances progress. -/
theorem progress_strict (h : ActualHistory) (hF : 0 < factualFull h)
    {t₁ t₂ : ℕ} (hpos : h.accumulated t₁ < h.accumulated t₂) :
    progress h t₁ < progress h t₂ :=
  (div_lt_div_iff_of_pos_right hF).mpr hpos

theorem progress_bounds (h : ActualHistory) (h0 : h.accumulated 0 = 0)
    (hF : 0 < factualFull h) {t : ℕ} (ht : t ≤ h.freeze) :
    0 ≤ progress h t ∧ progress h t ≤ 1 := by
  constructor
  · have hnn : h.accumulated 0 ≤ h.accumulated t := h.monotone (Nat.zero_le t)
    rw [h0] at hnn
    exact div_nonneg hnn hF.le
  · exact (div_le_one hF).mpr (actual_stages_below_final h t ht)

/-- The transition: progress is 1 exactly when the full amount is reached. -/
theorem progress_eq_one_iff (h : ActualHistory) (hF : 0 < factualFull h)
    (t : ℕ) : progress h t = 1 ↔ h.accumulated t = factualFull h :=
  div_eq_one_iff_eq (ne_of_gt hF)

/-! ## Layer 7: invariance under a fixed but unknown F

F is common and fixed (layer 4), and the agent does not know its value. The
question is which evaluation still orders represented amounts without that
value.

Condition of the binary theorem: "achieved" in a represented development is
read as the represented amount being exactly F. D9 does not define the
represented indicator this way; this is the exact-endpoint binary
interpretation, stated as a hypothesis-level definition, not a general claim
about D9 or D24. In particular an ordinary purpose may estimate its own
achievement without knowing F; nothing here concerns that.

Direction: invariance alone does not fix direction (`reversed_ratio_F_invariant`),
and invariance is not uniqueness: any strictly increasing transform of the
ratio is F-invariant as well. The direction comes from the progress coordinate
itself (`progress_strict`); the reversed ratio is simply not that coordinate. -/

/-- Exact-endpoint binary evaluation of a represented amount `x` given F. -/
def exactBinary (F x : ℚ) : ℚ := if x = F then x else 0

/-- No ordering of represented amounts that is independent of F agrees with
the exact-endpoint binary evaluation for every positive F. Witness: 9 versus 6
at F = 9 and at F = 6. -/
theorem exact_binary_not_F_invariant :
    ¬ ∃ better : ℚ → ℚ → Prop, ∀ F : ℚ, 0 < F → ∀ a b : ℚ,
      (better a b ↔ exactBinary F b < exactBinary F a) := by
  rintro ⟨better, hb⟩
  have h9 : better 9 6 :=
    (hb 9 (by norm_num) 9 6).mpr (by norm_num [exactBinary])
  have h6 := (hb 6 (by norm_num) 9 6).mp h9
  norm_num [exactBinary] at h6

/-- The ratio evaluation has one F-independent ordering: by the represented
amount itself. -/
theorem ratio_F_invariant :
    ∃ better : ℚ → ℚ → Prop, ∀ F : ℚ, 0 < F → ∀ a b : ℚ,
      (better a b ↔ b / F < a / F) :=
  ⟨fun a b => b < a, fun _ hF _ _ => (div_lt_div_iff_of_pos_right hF).symm⟩

/-- Invariance does not fix direction: the reversed ratio is invariant too. -/
theorem reversed_ratio_F_invariant :
    ∃ better : ℚ → ℚ → Prop, ∀ F : ℚ, 0 < F → ∀ a b : ℚ,
      (better a b ↔ a / F < b / F) :=
  ⟨fun a b => a < b, fun _ hF _ _ => (div_lt_div_iff_of_pos_right hF).symm⟩

/-! ## Layer 8: one measurement rule, applied to represented inputs

Structure preservation, not fact preservation. A represented development
under a means (D21) is not required to be actual or to have any property of
the actual history. What is required is only that the agent computes the
purpose's represented content with the SAME rule it uses for the actual
history: the same target content and the same window rule, applied to a
different input. `SameRule` states exactly this, locally, without changing
`OutcomeModel`.

For P*: T19 makes the target content M itself, and Corollary 6.1.6 makes the
realized content up to t the M accumulated on the window up to t. So P*'s rule
is `contentRule inWindow w`: the M of the events in the window. The window is
L-PCO's: from P*'s generation to the permanent M-freeze, restricted to the
causal scope T19 ranges over (its forward causal cone). `inWindow` is that
predicate; this file does not re-derive it.

Result (`pstar_qhat_eq_expected_window_M`): under `SameRule`, the prospective
quantity is the expected represented window-M. With the common F (layer 4) and
L-MC (`PureQEvaluator`), the expected represented progress is that divided by
F, so the ranking is by expected represented window-M
(`ratio_ranking_eq_qhat_ranking`). If the represented events lie in the window,
window-M is all represented M (`window_amount_eq_total`).

Two readings of F3, kept apart:
* progress F3: the rule carries no achievement indicator, as here;
* D24 F3: D24's prospective purpose quantity E[χ̂ M̂]; under the exact-endpoint
  interpretation its ordering depends on F (`exact_binary_not_F_invariant`).
They are not identified.

Branches are cognitive representations used to find the one realizing path,
not further realizations (purpose geometry, file header). So the represented
degree M̂ / F is an estimate made with the factual rule against the one F,
not a fact about another path. No ordinary purpose is an exception: the
station purpose is objectively measured by M / F like any other, and with F
fixed D7 ranks its means by R as well (file header, T19's step 4).

D7's "advancement" is increase of the degree of target realization; this is
analytic, and the degree is D10's Q / F. Instantiated
for P* it is `DegreeAdvancement` (T19Chain), which is formally equivalent to
the F3 bridge (`degree_advancement_iff_f3`). It is therefore not an
independent premise beside F3: it is the instance of the general clarification,
with the degree itself derived (layer 6 and this layer), not postulated. -/

theorem window_amount_eq_total {ι : Type*} (inWindow : ι → Prop)
    [DecidablePred inWindow] (w : ι → ℚ) (es : List ι)
    (cover : ∀ e ∈ es, inWindow e) :
    ((es.filter (fun e => decide (inWindow e))).map w).sum = (es.map w).sum := by
  rw [List.filter_eq_self.mpr (fun e he => by simpa using cover e he)]

/-- A purpose's content rule: the M of the events its window admits. -/
def contentRule {Ev : Type*} (inWindow : Ev → Prop) [DecidablePred inWindow]
    (w : Ev → ℚ) (d : List Ev) : ℚ :=
  ((d.filter (fun e => decide (inWindow e))).map w).sum

/-- Structure preservation: each branch of the outcome model is a represented
development, valued by the same rule as the actual history. -/
def SameRule {Ev : Type*} (B : OutcomeModel Means)
    (rep : Means → List (ℚ × List Ev)) (rule : List Ev → ℚ) : Prop :=
  ∀ m, B.branches m = (rep m).map (fun b => (b.1, rule b.2))

theorem pstar_qhat_eq_expected_window_M {Ev : Type*} (V : PureQEvaluator)
    (B : OutcomeModel Means) (rep : Means → List (ℚ × List Ev))
    (inWindow : Ev → Prop) [DecidablePred inWindow] (w : Ev → ℚ)
    (same : SameRule B rep (contentRule inWindow w)) (m : Means) :
    qhat V B m = ((rep m).map (fun b => b.1 * contentRule inWindow w b.2)).sum := by
  rw [qhat_eq_conditional_expectedQ, same m, List.map_map]
  all_goals rfl

theorem pstar_qhat_eq_expected_M {Ev : Type*} (V : PureQEvaluator)
    (B : OutcomeModel Means) (rep : Means → List (ℚ × List Ev))
    (inWindow : Ev → Prop) [DecidablePred inWindow] (w : Ev → ℚ)
    (same : SameRule B rep (contentRule inWindow w))
    (cover : ∀ m b, b ∈ rep m → ∀ e ∈ b.2, inWindow e) (m : Means) :
    qhat V B m = ((rep m).map (fun b => b.1 * (b.2.map w).sum)).sum := by
  rw [pstar_qhat_eq_expected_window_M V B rep inWindow w same m]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  show b.1 * contentRule inWindow w b.2 = b.1 * (b.2.map w).sum
  unfold contentRule
  rw [window_amount_eq_total inWindow w b.2 (cover m b hb)]

/-! ### When D24's quantity equals the progress quantity

D9's χ is posterior: it says whether the purpose is finally achieved, so on an
achieved history it is 1 at every stage, and χ·M_t = M_t agrees with 6.1.6.
6.1.6 therefore does not exclude D24's χ. The exact condition for
E[χM] = E[M] in a finite model, with nonnegative probabilities and M, is:
no branch of positive probability has χ = 0 and M > 0
(`expectedChiM_eq_expectedM_iff`). In general E[χM] ≤ E[M]
(`expectedChiM_le`).

Whether this condition holds for P*'s represented developments depends on
how χ̂ is evaluated there, which D9 (a factual definition) does not fix:
* D9's achievement rule applied to the represented development itself
  (target attained at the window's end): for P* every represented development
  reaches its permanent M-freeze, so χ̂ = 1 and the condition holds;
* achievement referred to the actual F (χ̂ = [M̂ = F], via L-REF): any branch
  with 0 < M̂ < F violates it, and D24's ordering then depends on F
  (`exact_binary_not_F_invariant`).
D24 is the joint expectation E^m[Q] = E^m[χM]; mixtures of means use the law
of total expectation (L-MC, `policyValue`). The Bool in a branch is the common
unknown fact S = "the actual P* is in Ppos", not a success/failure label of
the branch. For P*, Pr^m(S) = 1 gives E^m[χM] = E^m[M]
(`expectedChiM_eq_of_certain_success`). Its hypothesis `hall` is NOT a
cognitive condition: A need not recognize L-PCO, as it need not recognize D10.
Route: χ(P*) = 1 is a structural theorem (the common-endpoint argument)
(`GeneratedPStarClosure.finite_old_closure_implies_pstar_indicator_one`):
in any finite history whose possible old roots resolve, P*'s target is reached
at the latest of their endpoints, whichever history it is. Under `SameRule`
the D10 rule is applied to each represented development as input, so the same
theorem gives χ = 1 there, and Q(P*) = M|W on every branch. In Lean this
transport is NOT yet implemented: `OutcomeModel` branches carry no per-branch
closure context, so `hall` stays a stated premise until that interface exists.
The progress F3 does not depend on it. -/

/-- Branches as (probability, χ, M). -/
def expectedM (l : List (ℚ × Bool × ℚ)) : ℚ :=
  (l.map (fun b => b.1 * b.2.2)).sum

def expectedChiM (l : List (ℚ × Bool × ℚ)) : ℚ :=
  (l.map (fun b => b.1 * (if b.2.1 then b.2.2 else 0))).sum

theorem expectedChiM_le (l : List (ℚ × Bool × ℚ))
    (hp : ∀ b ∈ l, 0 ≤ b.1) (hM : ∀ b ∈ l, 0 ≤ b.2.2) :
    expectedChiM l ≤ expectedM l := by
  induction l with
  | nil => simp [expectedChiM, expectedM]
  | cons b bs ih =>
    obtain ⟨p, c, M⟩ := b
    have ih' := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun x hx => hM x (List.mem_cons_of_mem _ hx))
    have h1 : 0 ≤ p := hp _ List.mem_cons_self
    have h2 : 0 ≤ M := hM _ List.mem_cons_self
    simp only [expectedChiM, expectedM, List.map_cons, List.sum_cons] at ih' ⊢
    cases c
    · rw [if_neg (by decide)]
      nlinarith [mul_nonneg h1 h2]
    · rw [if_pos rfl]
      linarith

theorem expectedChiM_eq_expectedM_iff (l : List (ℚ × Bool × ℚ))
    (hp : ∀ b ∈ l, 0 ≤ b.1) (hM : ∀ b ∈ l, 0 ≤ b.2.2) :
    expectedChiM l = expectedM l ↔
      ∀ b ∈ l, 0 < b.1 → b.2.1 = false → b.2.2 = 0 := by
  induction l with
  | nil => simp [expectedChiM, expectedM]
  | cons b bs ih =>
    obtain ⟨p, c, M⟩ := b
    have hp' : ∀ x ∈ bs, 0 ≤ x.1 := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hM' : ∀ x ∈ bs, 0 ≤ x.2.2 := fun x hx => hM x (List.mem_cons_of_mem _ hx)
    have h1 : 0 ≤ p := hp _ List.mem_cons_self
    have h2 : 0 ≤ M := hM _ List.mem_cons_self
    have hle := expectedChiM_le bs hp' hM'
    have ih' := ih hp' hM'
    simp only [expectedChiM, expectedM, List.map_cons, List.sum_cons] at hle ih' ⊢
    rw [List.forall_mem_cons]
    have hpM := mul_nonneg h1 h2
    cases c
    · rw [if_neg (by decide)]
      constructor
      · intro heq
        have hpm : p * M = 0 := by linarith
        refine ⟨fun hp0 _ => ?_, ih'.mp (by linarith)⟩
        have hp0' : 0 < p := hp0
        show M = 0
        rcases mul_eq_zero.mp hpm with h | h
        · linarith
        · exact h
      · rintro ⟨hb, hrest⟩
        have hAB := ih'.mpr hrest
        by_cases hp0 : 0 < p
        · have hM0 : M = 0 := hb hp0 rfl
          rw [hM0]
          linarith
        · have hpz : p = 0 := le_antisymm (not_lt.mp hp0) h1
          rw [hpz]
          linarith
    · rw [if_pos rfl]
      constructor
      · intro heq
        exact ⟨fun _ h => absurd h (by simp), ih'.mp (by linarith)⟩
      · rintro ⟨_, hrest⟩
        have hAB := ih'.mpr hrest
        linarith

/-- Pr^m(S) = 1: D24's quantity is E[M]. -/
theorem expectedChiM_eq_of_certain_success (l : List (ℚ × Bool × ℚ))
    (hp : ∀ b ∈ l, 0 ≤ b.1) (hM : ∀ b ∈ l, 0 ≤ b.2.2)
    (hall : ∀ b ∈ l, b.2.1 = true) : expectedChiM l = expectedM l :=
  (expectedChiM_eq_expectedM_iff l hp hM).mpr (fun b hb _ hχ => by
    rw [hall b hb] at hχ
    exact absurd hχ (by decide))

end ATI.Reconstruction.FullAmountChain
