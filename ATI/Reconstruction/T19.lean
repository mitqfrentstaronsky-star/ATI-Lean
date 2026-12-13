import ATI.Reconstruction.ContentReflection

/-!
Finite T19 under the author's clarified independent normative source:
the highest root-possibility norm, the D7/D16 rule requiring achievement of all
factually possible historical roots (including future-held roots), conjunction,
and equivalent substitution. No M-content is a premise of this derivation system.

Finiteness of the root family and universe window is author-confirmed. Physical
history, first-achievement, endpoint manifestation, target representation, and
completed reflective uptake remain explicit interfaces. This file does not prove
that every real agent instantiates those interfaces or that capacity entails uptake.
-/
namespace ATI.Reconstruction.T19
universe u v i j e m

variable {State : Type u} {Goal : Type v} {Index : Type i}
variable {Point : Type j} {Event : Type e} {V : Type m}

/-- Author-backed independent normative derivation, not the legacy root-only
calculus. Seeds come from the highest norm and the possible historical roots,
not just currently held requirements. -/
inductive Derives (A : Facts.Frame State Goal Index Point)
    (W : Achievement.Span State Goal Index) (stateAt : Index → State)
    (horizon : Index → Prop) : Normative.Claim State → Prop where
  | highest : Derives A W stateAt horizon (D16.RootConformance A)
  | possibleRoot {p} : Derives A W stateAt horizon (D16.RootConformance A) →
      HistoricalRoots.Eligible A stateAt horizon p →
      Derives A W stateAt horizon (Achievement.Realized A.history W p)
  | conjunction {p q} : Derives A W stateAt horizon p → Derives A W stateAt horizon q →
      Derives A W stateAt horizon (fun y => p y ∧ q y)
  | equivalent {p q} : Derives A W stateAt horizon p → Normative.Equivalent p q →
      Derives A W stateAt horizon q

/-- Semantic interpretation of the author-confirmed D7/D16 inference rule.
Exclusion-only ought, without this rule, is not falsely advertised as sufficient. -/
structure SourceRules (A : Facts.Frame State Goal Index Point) (N : Normative.Layer State)
    (W : Achievement.Span State Goal Index) (stateAt : Index → State)
    (horizon : Index → Prop) : Prop where
  possible_root_achievement : ∀ x, D16.RootPossibilityNorm A N x →
    HistoricalRoots.EachRequired A N W stateAt horizon x
  conjunction : Normative.ConjunctionClosed N

theorem derivation_sound (A : Facts.Frame State Goal Index Point) (N : Normative.Layer State)
    (W : Achievement.Span State Goal Index) (stateAt : Index → State)
    (horizon : Index → Prop) (rules : SourceRules A N W stateAt horizon)
    (x : State) (highest : D16.RootPossibilityNorm A N x)
    (p : Normative.Claim State) (proof : Derives A W stateAt horizon p) : N.ought x p := by
  induction proof with
  | highest => exact highest
  | possibleRoot _ eligible ih => exact rules.possible_root_achievement x ih _ eligible
  | conjunction _ _ ihp ihq => exact rules.conjunction x _ _ ihp ihq
  | equivalent _ same ih => exact (Normative.ought_equivalent N x _ _ same).mp ih

def derivationLayer (A : Facts.Frame State Goal Index Point)
    (W : Achievement.Span State Goal Index) (stateAt : Index → State)
    (horizon : Index → Prop) : Normative.Layer State where
  ought := fun _ p => Derives A W stateAt horizon p

/-- The M-content is derived, not a constructor, field or bridge premise. -/
theorem derive_universe_closure
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event) (x : State)
    (roots : List (HistoricalClosure.Selected A stateAt horizon)) (nonempty : roots ≠ [])
    (complete : ∀ r, r ∈ roots) (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) :
    Derives A (HistoricalClosure.achievementSpan K) stateAt horizon
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) := by
  exact HistoricalClosure.finite_historical_norm_requires_universe_closure K
    (derivationLayer A (HistoricalClosure.achievementSpan K) stateAt horizon)
    (fun _ _ _ hp hq => Derives.conjunction hp hq) x
    (fun _ eligible => Derives.possibleRoot Derives.highest eligible)
    roots nonempty complete C weight events positive

/-- Author-confirmed independent uptake: authority from this highest-norm
derivation becomes autonomous dominance, not delegated caller authority.
The rule applies generally to recognized conclusions of this source, not just P*.
Completion/recognition are explicit and are NOT inferred from mere capacity. -/
def CompletedIndependentReflection (A : Facts.Frame State Goal Index Point)
    (W : Achievement.Span State Goal Index) (stateAt : Index → State) (horizon : Index → Prop)
    (R : ContentReflection.Reflection State Goal) (x y : State) : Prop :=
  R.step x y ∧ ∀ p, Derives A W stateAt horizon (R.targetContent p) →
    R.recognizes x p → A.operative y p ∧ A.independent y p

/-- Finite T19: derived numeric root norm, operative post-reflection root,
and exclusion of genuinely incompatible roots. No actual conflict is required.
`content` represents the derived target as a purpose; it is not the unproved
equivalence between old root content and M used by the historical experiments. -/
theorem t19_after_completed_independent_reflection
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event) (N : Normative.Layer State)
    (rules : SourceRules A N (HistoricalClosure.achievementSpan K) stateAt horizon)
    (x y : State) (highest : D16.RootPossibilityNorm A N x)
    (roots : List (HistoricalClosure.Selected A stateAt horizon)) (nonempty : roots ≠ [])
    (complete : ∀ r, r ∈ roots) (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event))
    (R : ContentReflection.Reflection State Goal) (star : Goal)
    (content : Normative.Equivalent (R.targetContent star)
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events))
    (recognized : R.recognizes x star)
    (completed : CompletedIndependentReflection A (HistoricalClosure.achievementSpan K)
      stateAt horizon R x y) :
    N.ought x (R.targetContent star) ∧ A.root y star ∧
      ∀ rival, A.incompatible y star rival → ¬ A.root y rival := by
  have amountProof := derive_universe_closure A stateAt horizon K x roots nonempty complete
    C weight events positive
  have purposeProof : Derives A (HistoricalClosure.achievementSpan K) stateAt horizon
      (R.targetContent star) :=
    Derives.equivalent amountProof (fun z => (content z).symm)
  have obligation := derivation_sound A N _ stateAt horizon rules x highest _ purposeProof
  have uptake := completed.2 star purposeProof recognized
  have root : A.root y star := (A.root_iff y star).mpr uptake
  refine ⟨obligation, root, ?_⟩
  intro rival conflict held
  exact Facts.incompatible_roots_excluded A y star rival conflict ⟨root, held⟩

end ATI.Reconstruction.T19
