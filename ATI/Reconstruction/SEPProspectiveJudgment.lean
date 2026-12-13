import ATI.Reconstruction.GoalProgress
import ATI.Reconstruction.Models
import ATI.Reconstruction.ContentReflection

/-! Author-approved SE-p extension: the purpose-specific prospective evaluator
supplies the comparison used by generic D7. This is not derived from the older
necessary-condition-only D7. The quantitative instance uses finite weights;
normalised expectation comparisons require a common positive denominator.
Forecasts are descriptions and are not asserted to occur or to be accurate. -/
namespace ATI.Reconstruction.SEPProspectiveJudgment

structure Evaluator (Purpose Description Assessment : Type) where
  assess : Purpose → Description → Assessment
  further : Purpose → Assessment → Assessment → Prop

def Advances {Purpose Description Assessment Action : Type}
    (E : Evaluator Purpose Description Assessment) (p : Purpose)
    (forecast : Action → Description) (higher lower : Action) : Prop :=
  E.further p (E.assess p (forecast higher)) (E.assess p (forecast lower))

/-- General D7 functional constraint using the evaluator's own output. -/
def D7Uses {Purpose Description Assessment Action : Type}
    (E : Evaluator Purpose Description Assessment) (p : Purpose)
    (forecast : Action → Description) (represented : Action → Prop)
    (selected : Action) : Prop :=
  represented selected ∧ ∀ higher, represented higher →
    ¬ Advances E p forecast higher selected

variable {Purpose Outcome Event : Type} {target : Purpose → Outcome → Prop}
variable (R : ∀ p, GoalProgress.Representation (Event := Event)
  (target p) Models.natCarrier)

def read (p : Purpose) (o : Outcome) : Nat :=
  Magnitude.total Models.natCarrier (R p).weight
    ((R p).events.events.filter ((R p).done o))

def expected (p : Purpose) (forecast : List (Nat × Outcome)) : Nat :=
  (forecast.map (fun pair => pair.1 * read R p pair.2)).sum

/-- The quantitative realization-scale instance of the approved SE-p rule.
Generic D7 itself specifies neither a numerical score nor an expectation. -/
def purposeEvaluator : Evaluator Purpose (List (Nat × Outcome)) Nat where
  assess := expected R
  further := fun _ higher lower => lower < higher

theorem expected_preserves_read_quantity (p : Purpose)
    (forecast : List (Nat × Outcome)) :
    expected R p forecast =
      (forecast.map (fun pair => pair.1 * (R p).magnitude pair.2)).sum := by
  unfold expected
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  have eq : read R p pair.2 = (R p).magnitude pair.2 :=
    ((R p).counts_progress pair.2).symm
  rw [eq]

variable {Config Action : Type}

/-- Explicit new constitutive obligation, not a proof of actual compliance. -/
structure SEPClause (N : Normative.Layer Config)
    (held : Config → Purpose → Prop)
    (forecast : Config → Purpose → Action → List (Nat × Outcome))
    (represented : Config → Action → Prop) (selected : Config → Action) : Prop where
  ought_use_judgment : ∀ x p, held x p → N.ought x (fun y =>
    D7Uses (purposeEvaluator R) p (forecast y p) (represented y) (selected y))

theorem compliant_d7_excludes_lower (p : Purpose)
    (forecast : Action → List (Nat × Outcome)) (represented : Action → Prop)
    (selected higher lower : Action)
    (uses : D7Uses (purposeEvaluator R) p forecast represented selected)
    (present : represented higher)
    (better : expected R p (forecast lower) < expected R p (forecast higher)) :
    selected ≠ lower := by
  intro eq
  subst selected
  exact uses.2 higher present better

theorem compliant_d7_is_maximal (p : Purpose)
    (forecast : Action → List (Nat × Outcome)) (represented : Action → Prop)
    (selected : Action)
    (uses : D7Uses (purposeEvaluator R) p forecast represented selected) :
    represented selected ∧ ∀ other, represented other →
      expected R p (forecast other) ≤ expected R p (forecast selected) := by
  refine ⟨uses.1, ?_⟩
  intro other hp
  exact Nat.le_of_not_gt (uses.2 other hp)

theorem obligation_preserves_maximal_content
    (N : Normative.Layer Config) (held : Config → Purpose → Prop)
    (forecast : Config → Purpose → Action → List (Nat × Outcome))
    (represented : Config → Action → Prop) (selected : Config → Action)
    (clause : SEPClause R N held forecast represented selected)
    (x : Config) (p : Purpose) (holds : held x p) :
    N.ought x (fun y => represented y (selected y) ∧
      ∀ other, represented y other →
        expected R p (forecast y p other) ≤ expected R p (forecast y p (selected y))) := by
  apply (Normative.ought_equivalent N x _ _ ?_).mp
    (clause.ought_use_judgment x p holds)
  intro y
  constructor
  · exact compliant_d7_is_maximal R p (forecast y p) (represented y) (selected y)
  · intro h
    refine ⟨h.1, ?_⟩
    intro other hp
    change ¬ expected R p (forecast y p (selected y)) < expected R p (forecast y p other)
    exact Nat.not_lt_of_ge (h.2 other hp)

/-- A T19-derived norm can be supplied here through existing reflection.
The theorem does not assert that reflection has already occurred. -/
theorem adopted_purpose_requires_prospective_judgment
    {Index Point : Type}
    (A : Facts.Frame Config Purpose Index Point)
    (N : Normative.Layer Config)
    (reflection : ContentReflection.Reflection Config Purpose)
    (forecast : Config → Purpose → Action → List (Nat × Outcome))
    (represented : Config → Action → Prop) (selected : Config → Action)
    (clause : SEPClause R N A.operative forecast represented selected)
    (before after : Config) (p : Purpose)
    (derivedNorm : N.ought before (reflection.targetContent p))
    (recognized : reflection.recognizes before p)
    (completed : ContentReflection.Completed A N reflection before after) :
    N.ought after (fun y => represented y (selected y) ∧
      ∀ other, represented y other →
        expected R p (forecast y p other) ≤ expected R p (forecast y p (selected y))) := by
  have adopted := ContentReflection.completed_adoption_activates_target_purpose
    A N reflection before after p completed ⟨derivedNorm, recognized⟩
  exact obligation_preserves_maximal_content R N A.operative forecast represented
    selected clause after p adopted

end ATI.Reconstruction.SEPProspectiveJudgment
