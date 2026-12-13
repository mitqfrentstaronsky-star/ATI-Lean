import ATI.Reconstruction.ClosureDichotomy

/-! Author clarification: a fixed configuration is tested on the independent
roots it RETAINS, not every root token ever present in its historical record.
A singleton observation scope selects those roots while preserving the actual
target history and birth predicates. It does not freeze physical time or erase
abandoned tokens. Stability below is stability of the root set, not the universe.

O0 and D16(ii) are operational contracts of the supplied reflective transition.
We prove necessary content and exclusion properties of fixed configurations and
instability of forbidden configurations. No convergence or existence of a physical
fixed configuration is inferred merely from these contracts. -/
namespace ATI.Reconstruction.FixedPoint
universe u v i j e m
variable {State : Type u} {Goal : Type v} {Index : Type i}
variable {Point : Type j} {Event : Type e} {V : Type m}

abbrev RetainedContext (A : Facts.Frame State Goal Index Point) (x : State)
    (anchor : Index) (Event : Type e) :=
  HistoricalClosure.Context A (fun _ => x) (fun t => t = anchor) Event

theorem snapshot_roots_iff (A : Facts.Frame State Goal Index Point) (x : State)
    (anchor : Index) (p : Goal) :
    Lifecycle.RootsOn A (fun _ => x) (fun t => t = anchor) p ↔ A.root x p :=
  ⟨fun h => h.choose_spec.2, fun held => ⟨anchor, rfl, held⟩⟩

def RootStable (A : Facts.Frame State Goal Index Point) (x y : State) : Prop :=
  ∀ p, A.root y p ↔ A.root x p

def RetainedJoint (A : Facts.Frame State Goal Index Point) (x : State) (anchor : Index)
    (K : RetainedContext A x anchor Event) : Normative.Claim State :=
  fun z => ∀ p, A.root x p → Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p z

theorem stable_inherits_o0 (A : Facts.Frame State Goal Index Point) (x y : State)
    (stable : RootStable A x y) (o0 : D16.RootConformance A y) : D16.RootConformance A x :=
  fun p held => o0 p ((stable p).mpr held)

/-- Revision may preserve history while removing an operative root. -/
theorem impossible_root_forces_change (A : Facts.Frame State Goal Index Point) (x y : State)
    (o0 : D16.RootConformance A y) (p : Goal) (held : A.root x p)
    (impossible : Facts.Impossible A p) : ¬ RootStable A x y := by
  intro stable
  exact impossible (stable_inherits_o0 A x y stable o0 p held)

/-- Only O0 at the retained configuration is needed. No condition is placed on
abandoned historical roots or on earlier configurations. -/
theorem retained_closure_is_amount
    (A : Facts.Frame State Goal Index Point) (x : State) (anchor : Index)
    (K : RetainedContext A x anchor Event) (o0 : D16.RootConformance A x)
    (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) :
    Normative.Equivalent (RetainedJoint A x anchor K)
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) := by
  have historyClosure := ClosureDichotomy.possible_original_closure_is_amount A
    (fun _ => x) (fun t => t = anchor) K
    (fun p hp => o0 p ((snapshot_roots_iff A x anchor p).mp hp)) C weight events positive
  intro z
  apply Iff.trans ?_ (historyClosure z)
  constructor
  · intro h p hp
    exact h p ((snapshot_roots_iff A x anchor p).mp hp)
  · intro h p hp
    exact h p ((snapshot_roots_iff A x anchor p).mpr hp)

/-- D16(i)/D17 root support and fixed-state O0 supply nonemptiness of a complete
finite selected-root list; no historical impossible root is counted. -/
theorem retained_list_nonempty
    (A : Facts.Frame State Goal Index Point) (x : State) (anchor : Index)
    (o0 : D16.RootConformance A x) (hasRoot : ∃ p, A.root x p)
    (roots : List (HistoricalClosure.Selected A (fun _ => x) (fun t => t = anchor)))
    (complete : ∀ r, r ∈ roots) : roots ≠ [] := by
  obtain ⟨p, held⟩ := hasRoot
  let r : HistoricalClosure.Selected A (fun _ => x) (fun t => t = anchor) :=
    ⟨p, (snapshot_roots_iff A x anchor p).mpr held, o0 p held⟩
  intro empty
  have member := complete r
  rw [empty] at member
  cases member

/-- Conditional finite T19-FP core. Reflection generates the derived M root;
root stability transports it back to the candidate configuration. O0 rules out
the impossible-root branch; the retained JOINT closure has exactly M content.
Individual compatible local targets are not silently equated with the meta-goal. -/
theorem fixed_configuration_contains_unique_closure
    (A : Facts.Frame State Goal Index Point) (x y : State) (anchor : Index)
    (K : RetainedContext A x anchor Event)
    (stable : RootStable A x y) (o0Output : D16.RootConformance A y)
    (hasRoot : ∃ p, A.root x p)
    (content : Goal → Normative.Claim State)
    (generationOutput : DirectGeneration.Rule A content
      (T19.Derives A (HistoricalClosure.achievementSpan K) (fun _ => x) (fun t => t = anchor)) y)
    (roots : List (HistoricalClosure.Selected A (fun _ => x) (fun t => t = anchor)))
    (complete : ∀ r, r ∈ roots) (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) :
    (∃ star, A.root x star ∧ Normative.Equivalent (content star)
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) ∧
      ∀ rival, A.incompatible x star rival → ¬ A.root x rival) ∧
    (∀ candidate : Normative.Claim State,
      Normative.Equivalent candidate (RetainedJoint A x anchor K) →
      Normative.Equivalent candidate
        (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events)) := by
  have o0 := stable_inherits_o0 A x y stable o0Output
  have nonempty := retained_list_nonempty A x anchor o0 hasRoot roots complete
  obtain ⟨star, outputRoot, same⟩ := DirectGeneration.t19_enters_directly A
    (fun _ => x) (fun t => t = anchor) K y content generationOutput
    roots nonempty complete C weight events positive
  have root := (stable star).mp outputRoot
  constructor
  · refine ⟨star, root, same, ?_⟩
    intro rival conflict held
    exact Facts.incompatible_roots_excluded A x star rival conflict ⟨root, held⟩
  · intro candidate isClosure z
    exact (isClosure z).trans (retained_closure_is_amount A x anchor K o0 C weight events positive z)

/-- A configuration without any representative of a re-generated content cannot
be root-stable after that generation. This is instability, not a rate of convergence. -/
theorem regeneration_forces_change
    (A : Facts.Frame State Goal Index Point) (x y : State)
    (content : Goal → Normative.Claim State) (claim : Normative.Claim State)
    (missing : ¬ ∃ p, A.root x p ∧ Normative.Equivalent (content p) claim)
    (generated : ∃ p, A.root y p ∧ Normative.Equivalent (content p) claim) :
    ¬ RootStable A x y := by
  intro stable
  obtain ⟨p, held, same⟩ := generated
  exact missing ⟨p, (stable p).mp held, same⟩

end ATI.Reconstruction.FixedPoint
