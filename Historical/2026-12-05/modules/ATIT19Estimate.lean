import ATI.Reconstruction.ATIEvalFixedPoint

/-! # T19 without `hdom` as an input (ATI, Paper II, T19 with L-FIX)

`T19Chain.PStarChoice` takes D7's dominance clause as an input, `hdom`,
stated with the realization degree E(M | m) / F, where F is `S.F`, the full
amount of the setup. This module removes that input.

1. D7 in the representation layer (`EstimateDominance`): the final policy is
   not beaten under E(M | m) / E(F), with E(F) the one positive estimate the
   joint system fixes (module ATIEvalFixedPoint: `EF_not_vary`,
   `origF_one_denominator`, `jointEqD_exists`). The factual F does not enter.
2. The clause does not depend on the value of the estimate
   (`estimateDominance_indep`), so whichever positive E(F) the joint system
   yields, it is the same clause.
3. It gives `hdom` for `S.F`, which is positive (`hdom_of_estimate`): the
   degree with `S.F` ranks policies as the degree with E(F) does.
4. With D7's choice defined as the policies not beaten under E(M | m) / E(F)
   (`d7Final`), the clause holds by definition (`d7Final_dominance`).
5. Hence the P* choice data are built without `hdom` as an input
   (`pstarChoiceOfEstimate`), and T19's main theorem follows for every
   D7-final policy (`main_of_estimate`).
6. The estimate is the solution of the joint system (module
   ATIEvalFixedPoint, `SysSol`): with E(M | m) = `qhat V B m` and a
   physically constrained choosing mechanism, a solution exists when some
   feasible means has positive expected M (`exists_jointSolution`), and
   T19's main theorem holds for every D7-final policy under the E(F) of that
   solution (`main_of_jointSolution`). -/

namespace ATI.Reconstruction.T19Estimate
open T19Chain FirstOrderPolicy PStarRealizationDegree

universe u v i j e

variable {State : Type u} {Goal : Type v} {Index : Type i}
variable {Point : Type j} {Event : Type e}
variable {Means : Type*} [Fintype Means] [DecidableEq Means]

/-- D7 in the representation layer: no accessible policy is better under
E(M | m) / E(F), the estimate `E` in place of the factual F. -/
def EstimateDominance {feasible : Means → Prop} (adjust : PolicyAdjustability feasible)
    (V : PureQEvaluator) (B : OutcomeModel Means) (E : ℚ)
    (final : ChoicePolicy Means → Prop) : Prop :=
  ∀ π π', final π → adjust.accessible π π' →
    ¬ policyValue (fun m => qhat V B m / E) π < policyValue (fun m => qhat V B m / E) π'

/-- Comparing policies under E(M | m) / E is comparing them under E(M | m). -/
theorem estimate_lt_iff (V : PureQEvaluator) (B : OutcomeModel Means) {E : ℚ}
    (hE : 0 < E) (π π' : ChoicePolicy Means) :
    policyValue (fun m => qhat V B m / E) π < policyValue (fun m => qhat V B m / E) π' ↔
      policyValue (qhat V B) π < policyValue (qhat V B) π' := by
  rw [policyValue_div', policyValue_div']
  exact div_lt_div_iff_of_pos_right hE

/-- The clause does not depend on the value of the positive estimate. -/
theorem estimateDominance_indep {feasible : Means → Prop}
    (adjust : PolicyAdjustability feasible) (V : PureQEvaluator) (B : OutcomeModel Means)
    {E E' : ℚ} (hE : 0 < E) (hE' : 0 < E') (final : ChoicePolicy Means → Prop) :
    EstimateDominance adjust V B E final ↔ EstimateDominance adjust V B E' final := by
  constructor
  · intro h π π' hf ha hlt
    exact h π π' hf ha ((estimate_lt_iff V B hE π π').mpr
      ((estimate_lt_iff V B hE' π π').mp hlt))
  · intro h π π' hf ha hlt
    exact h π π' hf ha ((estimate_lt_iff V B hE' π π').mpr
      ((estimate_lt_iff V B hE π π').mp hlt))

/-- The clause gives `hdom` for any positive full amount, in particular for
`S.F`. -/
theorem hdom_of_estimate {feasible : Means → Prop} {adjust : PolicyAdjustability feasible}
    {V : PureQEvaluator} {B : OutcomeModel Means} {E F : ℚ}
    {final : ChoicePolicy Means → Prop} (hE : 0 < E) (hF : 0 < F)
    (h : EstimateDominance adjust V B E final) :
    ∀ π π', final π → adjust.accessible π π' →
      ¬ policyValue (pstarDegreeOf V B F) π < policyValue (pstarDegreeOf V B F) π' := by
  intro π π' hf ha hlt
  rw [pstarDegreeOf_eq] at hlt
  exact h π π' hf ha ((estimate_lt_iff V B hE π π').mpr
    ((estimate_lt_iff V B hF π π').mp hlt))

/-- D7's choice: the policies not beaten under E(M | m) / E(F). -/
def d7Final {feasible : Means → Prop} (adjust : PolicyAdjustability feasible)
    (V : PureQEvaluator) (B : OutcomeModel Means) (E : ℚ) (π : ChoicePolicy Means) : Prop :=
  ∀ π', adjust.accessible π π' →
    ¬ policyValue (fun m => qhat V B m / E) π < policyValue (fun m => qhat V B m / E) π'

/-- For D7's choice the clause holds by definition. -/
theorem d7Final_dominance {feasible : Means → Prop} (adjust : PolicyAdjustability feasible)
    (V : PureQEvaluator) (B : OutcomeModel Means) (E : ℚ) :
    EstimateDominance adjust V B E (d7Final adjust V B E) := by
  intro π π' hf ha
  exact hf π' ha

/-- P*'s choice data built from the representation layer: `hdom` is derived,
not an input. -/
def pstarChoiceOfEstimate (S : T19Setup State Goal Index Point Event)
    {feasible : Means → Prop} (adjust : PolicyAdjustability feasible)
    (V : PureQEvaluator) (B : OutcomeModel Means) (C : PStarCompleteEstimate Means)
    (hsame : ∀ m, feasible m ↔ C.representedFeasible m) {E : ℚ} (hE : 0 < E) :
    PStarChoice S Means where
  feasible := feasible
  adjust := adjust
  V := V
  B := B
  C := C
  hsame := hsame
  final := d7Final adjust V B E
  hdom := hdom_of_estimate hE
    (t19_amount_positive S.K S.weight S.events S.positive S.roots S.nonempty)
    (d7Final_dominance adjust V B E)

/-- T19's main theorem for every D7-final policy, with D7 stated by the
estimate E(F) and no `hdom` input. -/
theorem main_of_estimate (S : T19Setup State Goal Index Point Event)
    {feasible : Means → Prop} (adjust : PolicyAdjustability feasible)
    (V : PureQEvaluator) (B : OutcomeModel Means) (C : PStarCompleteEstimate Means)
    (hsame : ∀ m, feasible m ↔ C.representedFeasible m) {E : ℚ} (hE : 0 < E)
    (π : ChoicePolicy Means) (hfinal : d7Final adjust V B E π)
    (hsupport : Supported π feasible) :
    S.N.ought S.x (FiniteClosureContent.FullAmountReached
        (HistoricalClosure.closureFrame S.K) ratCarrier S.weight S.events) ∧
      (∀ m, 0 < π.weight m → MaximalMeans feasible (qhat V B) m) :=
  S.main (pstarChoiceOfEstimate S adjust V B C hsame hE) π hfinal hsupport

/-- The joint system with E(M | m) = `qhat V B m` has a solution when some
feasible means has positive expected M. -/
theorem exists_jointSolution {feasible : Means → Prop} {g : (Means → ℚ) → Means}
    (hg : EvalFixedPoint.PicksOn feasible g) (V : PureQEvaluator) (B : OutcomeModel Means)
    (h0 : ∃ m, feasible m ∧ 0 < qhat V B m) :
    ∃ c F, EvalFixedPoint.SysSol g (qhat V B) c F :=
  EvalFixedPoint.sysSol_exists hg h0

/-- T19's main theorem with E(F) the solution of the joint system. -/
theorem main_of_jointSolution (S : T19Setup State Goal Index Point Event)
    {feasible : Means → Prop} (adjust : PolicyAdjustability feasible)
    (V : PureQEvaluator) (B : OutcomeModel Means) (C : PStarCompleteEstimate Means)
    (hsame : ∀ m, feasible m ↔ C.representedFeasible m)
    {g : (Means → ℚ) → Means} {c : Means} {F : ℚ}
    (hsol : EvalFixedPoint.SysSol g (qhat V B) c F)
    (π : ChoicePolicy Means) (hfinal : d7Final adjust V B F π)
    (hsupport : Supported π feasible) :
    S.N.ought S.x (FiniteClosureContent.FullAmountReached
        (HistoricalClosure.closureFrame S.K) ratCarrier S.weight S.events) ∧
      (∀ m, 0 < π.weight m → MaximalMeans feasible (qhat V B) m) := by
  obtain ⟨hF, -, -⟩ := hsol
  exact main_of_estimate S adjust V B C hsame hF π hfinal hsupport

end ATI.Reconstruction.T19Estimate
