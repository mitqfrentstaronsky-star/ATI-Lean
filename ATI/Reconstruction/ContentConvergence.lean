import ATI.Reconstruction.FixedPoint

/-! Normative-content convergence, not stabilization of tokens or physical M.
All stages use one supplied actual history/window family (including future-held
roots). The run is indexed by COMPLETED reflective revisions. Operational O0 and
D16(ii) apply at every completed stage while the system remains in the class.
We do not infer that physical reflection happens or terminates from bare capacity.
-/
namespace ATI.Reconstruction.ContentConvergence
universe u v i j e m
variable {State : Type u} {Goal : Type v} {Index : Type i}
variable {Point : Type j} {Event : Type e} {V : Type m}

def CurrentJoint (A : Facts.Frame State Goal Index Point)
    (W : Achievement.Span State Goal Index) (x : State) : Normative.Claim State :=
  fun z => ∀ p, A.root x p → Achievement.Realized A.history W p z

/-- At any completed stage, a generated representative of the full closure and
all remaining possible roots mutually entail the SAME global closure content.
No root-set stability hypothesis is used. -/
theorem completed_stage_content
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event) (x : State)
    (o0 : D16.RootConformance A x)
    (scope : ∀ p, A.root x p → Lifecycle.RootsOn A stateAt horizon p)
    (generation : DirectGeneration.Rule A
      (fun p => Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p)
      (T19.Derives A (HistoricalClosure.achievementSpan K) stateAt horizon) x)
    (roots : List (HistoricalClosure.Selected A stateAt horizon)) (nonempty : roots ≠ [])
    (complete : ∀ r, r ∈ roots) (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) :
    Normative.Equivalent (CurrentJoint A (HistoricalClosure.achievementSpan K) x)
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) := by
  obtain ⟨star, held, content⟩ := DirectGeneration.t19_enters_directly A stateAt horizon K x
    (fun p => Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p)
    generation roots nonempty complete C weight events positive
  intro z
  constructor
  · intro joint
    exact (content z).mp (joint star held)
  · intro amount p root
    have joint := (DirectGeneration.joint_iff_amount A stateAt horizon K C weight events positive z).mpr amount
    exact joint p ⟨scope p root, o0 p root⟩

/-- Abstract convergence of normative CONTENT after the first completed revision.
The initial configuration is unconstrained. This is conditional on continued
operational openness; it is not infinite physical root retention after achievement. -/
theorem content_stable_after_first_revision
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event) (run : Nat → State)
    (o0 : ∀ n, D16.RootConformance A (run (n + 1)))
    (scope : ∀ n p, A.root (run (n + 1)) p → Lifecycle.RootsOn A stateAt horizon p)
    (generation : ∀ n, DirectGeneration.Rule A
      (fun p => Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p)
      (T19.Derives A (HistoricalClosure.achievementSpan K) stateAt horizon) (run (n + 1)))
    (roots : List (HistoricalClosure.Selected A stateAt horizon)) (nonempty : roots ≠ [])
    (complete : ∀ r, r ∈ roots) (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) :
    ∃ bound : Nat, bound = 1 ∧ ∀ n, bound ≤ n →
      Normative.Equivalent (CurrentJoint A (HistoricalClosure.achievementSpan K) (run n))
        (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) := by
  refine ⟨1, rfl, ?_⟩
  intro n afterFirst
  cases n with
  | zero => omega
  | succ k =>
    exact completed_stage_content A stateAt horizon K (run (k + 1))
      (o0 k) (scope k) (generation k) roots nonempty complete C weight events positive

/-- Finite runs need no infinite sequence of SE-open configurations. For every
completed revision in the supplied run the same normative content is retained. -/
theorem finite_run_content_stable
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event) (run : Nat → State) (steps : Nat)
    (o0 : ∀ n, n < steps → D16.RootConformance A (run (n + 1)))
    (scope : ∀ n, n < steps → ∀ p, A.root (run (n + 1)) p → Lifecycle.RootsOn A stateAt horizon p)
    (generation : ∀ n, n < steps → DirectGeneration.Rule A
      (fun p => Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p)
      (T19.Derives A (HistoricalClosure.achievementSpan K) stateAt horizon) (run (n + 1)))
    (roots : List (HistoricalClosure.Selected A stateAt horizon)) (nonempty : roots ≠ [])
    (complete : ∀ r, r ∈ roots) (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) :
    ∀ n, 1 ≤ n → n ≤ steps →
      Normative.Equivalent (CurrentJoint A (HistoricalClosure.achievementSpan K) (run n))
        (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) := by
  intro n afterFirst withinRun
  cases n with
  | zero => omega
  | succ k =>
    have before : k < steps := by omega
    exact completed_stage_content A stateAt horizon K (run (k + 1))
      (o0 k before) (scope k before) (generation k before)
      roots nonempty complete C weight events positive

end ATI.Reconstruction.ContentConvergence
