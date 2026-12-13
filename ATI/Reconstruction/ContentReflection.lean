import ATI.Reconstruction.HistoricalClosure

/-!
Content-sensitive form of D16(ii)/L-SIP after the author's clarification that
the normative object is target achievement. O(target-content) is distinct from
O(already holding a purpose). Completed adoption connects the former to a later
operative purpose. Correct physical/cognitive representation is still an explicit
interface; no inference from mere capacity or mere representation is introduced.
-/
namespace ATI.Reconstruction.ContentReflection
universe u v i j e m

variable {State : Type u} {Goal : Type v} {Index : Type i}
variable {Point : Type j} {Event : Type e} {V : Type m}

structure Reflection (State : Type u) (Goal : Type v) where
  targetContent : Goal → Normative.Claim State
  recognizes : State → Goal → Prop
  step : State → State → Prop

def Ready (N : Normative.Layer State) (R : Reflection State Goal)
    (x : State) (p : Goal) : Prop :=
  N.ought x (R.targetContent p) ∧ R.recognizes x p

/-- Completed uptake of recognized normative target contents; this is an
explicit operational condition, not an already-proved complete SE-open dynamics. -/
def Completed (A : Facts.Frame State Goal Index Point) (N : Normative.Layer State)
    (R : Reflection State Goal) (x y : State) : Prop :=
  R.step x y ∧ ∀ p, Ready N R x p → A.operative y p

theorem completed_adoption_activates_target_purpose
    (A : Facts.Frame State Goal Index Point) (N : Normative.Layer State)
    (R : Reflection State Goal) (x y : State) (p : Goal)
    (completed : Completed A N R x y) (ready : Ready N R x p) : A.operative y p :=
  completed.2 p ready

/-- Conditional operational consequence of the derived finite historical M norm.
`content` assigns the concrete P* target representation; it does NOT assume the
equivalence of root achievement and M, which HistoricalClosure already proves.
No independent-root status is inferred just from purpose generation. -/
theorem historical_closure_adopted_as_purpose
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event) (N : Normative.Layer State)
    (closed : Normative.ConjunctionClosed N) (x y : State)
    (norm : HistoricalRoots.EachRequired A N (HistoricalClosure.achievementSpan K) stateAt horizon x)
    (roots : List (HistoricalClosure.Selected A stateAt horizon)) (nonempty : roots ≠ [])
    (complete : ∀ r, r ∈ roots) (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event))
    (R : Reflection State Goal) (star : Goal)
    (content : Normative.Equivalent (R.targetContent star)
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events))
    (recognized : R.recognizes x star) (completed : Completed A N R x y) :
    N.ought x (R.targetContent star) ∧ A.operative y star := by
  have amountNorm := HistoricalClosure.finite_historical_norm_requires_universe_closure
    K N closed x norm roots nonempty complete C weight events positive
  have targetNorm := (Normative.ought_equivalent N x _ _ content).mpr amountNorm
  exact ⟨targetNorm, completed_adoption_activates_target_purpose A N R x y star
    completed ⟨targetNorm, recognized⟩⟩

end ATI.Reconstruction.ContentReflection
