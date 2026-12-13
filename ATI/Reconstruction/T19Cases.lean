import ATI.Reconstruction.T19

/-! Classification of historical self-membership and absorption of an equivalent
aggregate requirement. No equality of totals for different event windows is claimed.
The included branch uses an existing historical root witness; it does not construct
that history independently of P*. The excluded branch has no P* root seed. -/
namespace ATI.Reconstruction.T19Cases
universe u v i j e m
variable {State : Type u} {Goal : Type v} {Index : Type i}
variable {Point : Type j} {Event : Type e} {V : Type m}

inductive DerivesWithout (A : Facts.Frame State Goal Index Point)
    (W : Achievement.Span State Goal Index) (stateAt : Index → State)
    (horizon : Index → Prop) (star : Goal) : Normative.Claim State → Prop where
  | highest : DerivesWithout A W stateAt horizon star (D16.RootConformance A)
  | possibleRoot {p} : DerivesWithout A W stateAt horizon star (D16.RootConformance A) →
      HistoricalRoots.Eligible A stateAt horizon p → p ≠ star →
      DerivesWithout A W stateAt horizon star (Achievement.Realized A.history W p)
  | conjunction {p q} : DerivesWithout A W stateAt horizon star p →
      DerivesWithout A W stateAt horizon star q →
      DerivesWithout A W stateAt horizon star (fun y => p y ∧ q y)
  | equivalent {p q} : DerivesWithout A W stateAt horizon star p →
      Normative.Equivalent p q → DerivesWithout A W stateAt horizon star q

theorem forget (A : Facts.Frame State Goal Index Point)
    (W : Achievement.Span State Goal Index) (stateAt : Index → State)
    (horizon : Index → Prop) (star : Goal) (p : Normative.Claim State)
    (proof : DerivesWithout A W stateAt horizon star p) :
    T19.Derives A W stateAt horizon p := by
  induction proof with
  | highest => exact .highest
  | possibleRoot _ eligible _ ih => exact .possibleRoot ih eligible
  | conjunction _ _ ihp ihq => exact .conjunction ihp ihq
  | equivalent _ same ih => exact .equivalent ih same

def withoutLayer (A : Facts.Frame State Goal Index Point)
    (W : Achievement.Span State Goal Index) (stateAt : Index → State)
    (horizon : Index → Prop) (star : Goal) : Normative.Layer State where
  ought := fun _ p => DerivesWithout A W stateAt horizon star p

theorem derive_without_self_seed
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event) (x : State) (star : Goal)
    (excluded : ¬ HistoricalRoots.Eligible A stateAt horizon star)
    (roots : List (HistoricalClosure.Selected A stateAt horizon)) (nonempty : roots ≠ [])
    (complete : ∀ r, r ∈ roots) (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) :
    DerivesWithout A (HistoricalClosure.achievementSpan K) stateAt horizon star
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) := by
  apply HistoricalClosure.finite_historical_norm_requires_universe_closure K
    (withoutLayer A (HistoricalClosure.achievementSpan K) stateAt horizon star)
    (fun _ _ _ hp hq => DerivesWithout.conjunction hp hq) x ?_
    roots nonempty complete C weight events positive
  intro p eligible
  apply DerivesWithout.possibleRoot DerivesWithout.highest eligible
  intro same
  subst p
  exact excluded eligible

/-- Historical root existence is not current root existence. In the other branch
all root achievement seeds belong to goals distinct from the proposed P*. -/
theorem historical_cases
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event) (x : State) (star : Goal)
    (roots : List (HistoricalClosure.Selected A stateAt horizon)) (nonempty : roots ≠ [])
    (complete : ∀ r, r ∈ roots) (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) :
    (∃ t, horizon t ∧ A.root (stateAt t) star) ∨
    DerivesWithout A (HistoricalClosure.achievementSpan K) stateAt horizon star
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) := by
  classical
  by_cases member : HistoricalRoots.Eligible A stateAt horizon star
  · exact Or.inl member.1
  · exact Or.inr (derive_without_self_seed A stateAt horizon K x star member
      roots nonempty complete C weight events positive)

/-- Adding the already derived aggregate content to the same joint requirement
is idempotent. A new physical window family is not silently identified with this one. -/
theorem closure_absorbs_equivalent_purpose
    {Root : Type v} (F : FiniteClosureContent.Frame State Root Index Point Event)
    (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration (FiniteClosureContent.UniverseWindow F))
    (positive : ∀ event, FiniteClosureContent.UniverseWindow F event → C.lt C.zero (weight event))
    (p : Normative.Claim State)
    (content : Normative.Equivalent p (FiniteClosureContent.FullAmountReached F C weight events)) :
    Normative.Equivalent (fun x => FiniteClosureContent.AllAchieved F x ∧ p x)
      (FiniteClosureContent.AllAchieved F) := by
  intro x
  constructor
  · exact And.left
  · intro achieved
    exact ⟨achieved, (content x).mpr
      ((FiniteClosureContent.all_achieved_iff_full_amount F C weight events positive x).mp achieved)⟩

end ATI.Reconstruction.T19Cases
