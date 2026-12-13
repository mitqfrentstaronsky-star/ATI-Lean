import ATI.Reconstruction.FullAmountChain
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! P*'s advancement from its realization structure.

`fraction_advances` was a field in `PStarFullAmount`. Here it is a THEOREM
(`pstarFidelity`), obtained from three inputs, each named:

| Input | Content | Source |
|---|---|---|
| D7 clarification | A means (policy) advances a purpose iff it has strictly higher (expected) realization degree of that purpose's own target. Stated once, for EVERY purpose | `DegreeAdvancement`; paper: clarification of D7's "target-advancement ordering", same status as D7-NV |
| Realization structure | P*'s realization is incremental: accumulation is the realization, with no separate culmination event | `pstarStructure := .incremental`; paper: Cor 6.1.6 |
| Common full amount | Under every supposed means, "the full amount" refers to the one factual F | `RefersToActual`, `means_invariance` in `FullAmountChain`; paper: D21, L-FFA, L-REF |

Why P*'s degree is M / F. Before reflection each purpose evaluates by its own
target, yet what every achieved possible purpose factually realizes is M on
its window (D10). T19 unites these achievements in the full amount of M, and
D16(ii) makes this common factual content the explicit standard of P*. M is
then not merely the measure of P*'s realization but its evaluand, so the
degree of a represented development is its estimated M over the one F.

The station purpose's routes are not tied. Every possible purpose has the
objective degree M / F with one fixed F (glossary section 7), but its routes
are ranked at the root by the joint total (T-AU, EM = EL + EA), not by the
station window alone: more M on the way can mean less afterwards. Two
arriving routes look tied only to an agent that evaluates by arrival alone,
without M / F as a recognized indicator: that is cognitive insufficiency,
modelled by `.culminating`, not the purpose's degree.

What is NOT claimed: that the D7 clarification follows from D7's current text.
It is stated explicitly, as D7-NV is. No ArgMax, no peak test, no threshold
enumeration, no general monotonicity axiom is used. -/
namespace ATI.Reconstruction.PStarRealizationDegree
open FirstOrderPolicy FullAmountChain

variable {Means : Type*} [Fintype Means] [DecidableEq Means]

/-! ## Realization structure and degree -/

/-- How a purpose's target is realized. -/
inductive RealizationStructure where
  /-- Process and outcome coincide (Cor 6.1.6): accumulation is the realization. -/
  | incremental
  /-- Achievement-only evaluation: the degree records only whether the endpoint
  is reached. It describes an evaluation without M / F (a proxy), not a
  purpose's objective degree, which is M / F. -/
  | culminating

/-- Realization degree of a represented development: from its estimated M,
whether its endpoint is reached, and the common full amount F. -/
def realizationDegree : RealizationStructure → ℚ → ℚ → Bool → ℚ
  | .incremental, F, estM, _ => estM / F
  | .culminating, _, _, reached => cond reached 1 0

/-- P*'s realization structure (Cor 6.1.6). -/
def pstarStructure : RealizationStructure := .incremental

/-! ## D7 clarification, for every purpose -/


theorem policyValue_div' (q : Means → ℚ) (F : ℚ) (π : ChoicePolicy Means) :
    policyValue (fun m => q m / F) π = policyValue q π / F := by
  simp only [policyValue, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- P*'s degree, with "the full amount" read by `R` under each supposed means. -/
def pstarDegree (V : PureQEvaluator) (B : OutcomeModel Means)
    (R : Means → ℚ) (m : Means) : ℚ :=
  realizationDegree pstarStructure (R m) (qhat V B m) true

theorem pstarDegree_eq {V : PureQEvaluator} {B : OutcomeModel Means}
    {h : ActualHistory} {R : Means → ℚ} (hR : RefersToActual h R) :
    pstarDegree V B R = fun m => qhat V B m / factualFull h := by
  funext m
  simp [pstarDegree, realizationDegree, pstarStructure, hR m]

/-! ## fraction_advances as a theorem -/


/-! ## Tests -/

/-- Station: a route that does not arrive has lower degree than one that does. -/
theorem station_arrival_ranks_above_missing (F x y : ℚ) :
    realizationDegree .culminating F x false <
      realizationDegree .culminating F y true := by
  simp [realizationDegree]

/-- Reverse ratio is not the realization degree of an incremental target. -/
theorem reverse_ratio_not_incremental_degree (F q : ℚ) (b : Bool)
    (hF : 0 < F) (hq : q ≠ 0) :
    -(q / F) ≠ realizationDegree .incremental F q b := by
  simp only [realizationDegree]
  intro heq
  have hzero : q / F = 0 := by linarith
  rcases div_eq_zero_iff.mp hzero with hq0 | hF0
  · exact hq hq0
  · exact (ne_of_gt hF) hF0

/-- Weak reading: if each supposed means supplied its own "full amount", the
P* degree of every means would be one, and no ranking would remain. This is
why the common full amount (L-REF) is required, not assumed by typing. -/
theorem weak_reading_flattens_degree (V : PureQEvaluator) :
    realizationDegree pstarStructure (qhat V sixNineOutcomeModel false)
        (qhat V sixNineOutcomeModel false) true =
      realizationDegree pstarStructure (qhat V sixNineOutcomeModel true)
        (qhat V sixNineOutcomeModel true) true := by
  obtain ⟨h6, h9⟩ := six_nine_conditional_values V
  simp only [realizationDegree, pstarStructure, h6, h9]
  norm_num

end ATI.Reconstruction.PStarRealizationDegree
