import ATI.Reconstruction.DirectGeneration

/-! Two distinct dichotomies. Incompleteness of the selected possible-root M
window at a current position yields a possible but unfinished root. Failure of
joint achievement over ALL original roots, at a position where every possible
root has completed, yields an impossible root outside the selected family.
The latter requires the completed-history condition explicitly; it is not a
consequence of a current shortfall, nor an identification of Q with physical M. -/
namespace ATI.Reconstruction.ClosureDichotomy
universe u v i j e m
variable {State : Type u} {Goal : Type v} {Index : Type i}
variable {Point : Type j} {Event : Type e} {V : Type m}

theorem not_all_iff_missing (P Q : Goal → Prop) :
    (¬ ∀ p, P p → Q p) ↔ ∃ p, P p ∧ ¬ Q p := by
  constructor
  · intro missing
    apply Classical.byContradiction
    intro none
    apply missing
    intro p hp
    apply Classical.byContradiction
    intro hq
    exact none ⟨p, hp, hq⟩
  · rintro ⟨p, hp, hq⟩ all
    exact hq (all p hp)

theorem selected_amount_incomplete_iff
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) (x : State) :
    (¬ FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events x) ↔
    ∃ p, HistoricalRoots.Eligible A stateAt horizon p ∧
      ¬ Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p x := by
  classical
  rw [← DirectGeneration.joint_iff_amount A stateAt horizon K C weight events positive x]
  change (¬ ∀ p, HistoricalRoots.Eligible A stateAt horizon p →
    Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p x) ↔ _
  exact not_all_iff_missing _ _

/-- A terminal position is after every selected root's actual endpoint. -/
theorem selected_roots_complete_at_terminal
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event) (x : State)
    (terminal : ∀ r : HistoricalClosure.Selected A stateAt horizon,
      K.timeline.le (K.resolved r).endpoint (K.position x)) :
    HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K) stateAt horizon x := by
  intro p eligible
  let r : HistoricalClosure.Selected A stateAt horizon := ⟨p, eligible⟩
  apply (HistoricalClosure.selected_achievement_equivalent K r x).mpr
  exact (FiniteClosureContent.achieved_iff_endpoint_reached
    (HistoricalClosure.closureFrame K) x r).mpr (terminal r)

/-- The domain is all historical roots, including the impossible ones.
`completePossible` says this is a completed-history position, not merely now. -/
theorem terminal_failure_has_impossible_root
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event) (x : State)
    (completePossible : ∀ p, HistoricalRoots.Eligible A stateAt horizon p →
      Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p x)
    (failure : ¬ ∀ p, Lifecycle.RootsOn A stateAt horizon p →
      Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p x) :
    ∃ p, Lifecycle.RootsOn A stateAt horizon p ∧ Facts.Impossible A p ∧
      ¬ HistoricalRoots.Eligible A stateAt horizon p := by
  classical
  have missing : ∃ p, Lifecycle.RootsOn A stateAt horizon p ∧
      ¬ Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p x := by
    exact (not_all_iff_missing _ _).mp failure
  obtain ⟨p, root, unfinished⟩ := missing
  have impossible : Facts.Impossible A p := fun possible =>
    unfinished (completePossible p ⟨root, possible⟩)
  exact ⟨p, root, impossible,
    HistoricalRoots.token_impossible_root_excluded A stateAt horizon p impossible⟩

/-- Unfiltered original root requirements, before excluding impossible roots. -/
def OriginalJoint (A : Facts.Frame State Goal Index Point) (stateAt : Index → State)
    (horizon : Index → Prop) (K : HistoricalClosure.Context A stateAt horizon Event) :
    Normative.Claim State := fun x => ∀ p, Lifecycle.RootsOn A stateAt horizon p →
      Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p x

/-- With no impossible root, filtering changes no requirement. -/
theorem possible_original_closure_is_amount
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (possible : ∀ p, Lifecycle.RootsOn A stateAt horizon p → Facts.Possible A p)
    (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) :
    Normative.Equivalent (OriginalJoint A stateAt horizon K)
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) := by
  intro x
  apply Iff.trans ?_ (DirectGeneration.joint_iff_amount A stateAt horizon K C weight events positive x)
  constructor
  · intro all p eligible
    exact all p eligible.1
  · intro all p root
    exact all p ⟨root, possible p root⟩

/-- On the same complete historical domain: either an impossible root lies
outside the possible-root family, or the original closure has exactly P* content.
This classifies closure contents, not every individual local target token. -/
theorem original_closure_dichotomy
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) :
    (∃ p, Lifecycle.RootsOn A stateAt horizon p ∧ Facts.Impossible A p ∧
      ¬ HistoricalRoots.Eligible A stateAt horizon p) ∨
    Normative.Equivalent (OriginalJoint A stateAt horizon K)
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) := by
  classical
  by_cases all : ∀ p, Lifecycle.RootsOn A stateAt horizon p → Facts.Possible A p
  · exact Or.inr (possible_original_closure_is_amount A stateAt horizon K all C weight events positive)
  · obtain ⟨p, root, impossible⟩ := (not_all_iff_missing _ _).mp all
    exact Or.inl ⟨p, root, impossible,
      HistoricalRoots.token_impossible_root_excluded A stateAt horizon p impossible⟩

/-- Operational O0 throughout the considered fixed regime removes the first
branch. This is factual no-retention, not an inference from a bare ought. -/
theorem o0_regime_has_unique_closure_content
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (o0 : ∀ t, horizon t → D16.RootConformance A (stateAt t))
    (candidate : Normative.Claim State)
    (isClosure : Normative.Equivalent candidate (OriginalJoint A stateAt horizon K))
    (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) :
    Normative.Equivalent candidate
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) := by
  have possible : ∀ p, Lifecycle.RootsOn A stateAt horizon p → Facts.Possible A p := by
    rintro p ⟨t, inside, held⟩
    exact o0 t inside p held
  intro x
  exact (isClosure x).trans
    (possible_original_closure_is_amount A stateAt horizon K possible C weight events positive x)

end ATI.Reconstruction.ClosureDichotomy
