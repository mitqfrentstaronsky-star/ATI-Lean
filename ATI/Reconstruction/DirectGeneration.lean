import ATI.Reconstruction.T19

/-! D16(ii), as explicitly clarified by the author: a valid independent normative
conclusion enters the purpose structure directly. This is a source rule, not a
consequence of a mere capacity predicate. Generation includes faithful content
representation; the independent authority is inherited from the highest source.
-/
namespace ATI.Reconstruction.DirectGeneration
universe u v i j e m
variable {State : Type u} {Goal : Type v} {Index : Type i}
variable {Point : Type j} {Event : Type e} {V : Type m}

/-- `valid` ranges over independent normative conclusions about this agent.
No separate recognition or completed-transition premise is required. -/
def Rule (A : Facts.Frame State Goal Index Point) (content : Goal → Normative.Claim State)
    (valid : Normative.Claim State → Prop) (x : State) : Prop :=
  ∀ claim, valid claim → ∃ p, A.root x p ∧ Normative.Equivalent (content p) claim

theorem t19_enters_directly
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event) (x : State)
    (content : Goal → Normative.Claim State)
    (generate : Rule A content (T19.Derives A (HistoricalClosure.achievementSpan K) stateAt horizon) x)
    (roots : List (HistoricalClosure.Selected A stateAt horizon)) (nonempty : roots ≠ [])
    (complete : ∀ r, r ∈ roots) (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) :
    ∃ p, A.root x p ∧ Normative.Equivalent (content p)
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) :=
  generate _ (T19.derive_universe_closure A stateAt horizon K x roots nonempty complete
    C weight events positive)

/-- The historical joint content equals the already-proved numeric closure,
including the empty-family case at the level of propositions. -/
theorem joint_iff_amount
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) :
    Normative.Equivalent
      (HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K) stateAt horizon)
      (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) := by
  intro x
  apply Iff.trans ?_
    (FiniteClosureContent.all_achieved_iff_full_amount _ C weight events positive x)
  constructor
  · intro h r
    exact (HistoricalClosure.selected_achievement_equivalent K r x).mp (h r.val r.property)
  · intro h p hp
    exact (HistoricalClosure.selected_achievement_equivalent K ⟨p, hp⟩ x).mpr (h ⟨p, hp⟩)

/-- No factual possibility premise for G: if it were impossible, the only-root
family would be empty, making its faithfully represented joint target true. -/
theorem singleton_self_root_possible
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event) (x : State) (g : Goal)
    (only : ∀ p, Lifecycle.RootsOn A stateAt horizon p → p = g)
    (selfContent : Normative.Equivalent
      (Achievement.Realized A.history (HistoricalClosure.achievementSpan K) g)
      (HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K) stateAt horizon)) :
    Facts.Possible A g := by
  apply Classical.byContradiction
  intro impossible
  have joint : HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K)
      stateAt horizon x := by
    intro p eligible
    have same := only p eligible.1
    subst p
    exact False.elim (impossible eligible.2)
  obtain ⟨t, ⟨eligible, _⟩, _, _⟩ := (selfContent x).mpr joint
  exact impossible eligible.2

/-- D16(ii) generates G from the universal possible-root norm. If no other
historical roots exist, G itself supplies the nonempty family for finite T19.
The universal norm is the author's source commitment, not O(True) inferred from
an empty list. Existing physical history/window interfaces remain explicit. -/
theorem singleton_bootstrap
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event) (N : Normative.Layer State)
    (t : Index) (inside : horizon t)
    (norm : N.ought (stateAt t)
      (HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K) stateAt horizon))
    (generate : Rule A (fun p => Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p)
      (N.ought (stateAt t)) (stateAt t))
    (atMostOne : ∀ p q, Lifecycle.RootsOn A stateAt horizon p →
      Lifecycle.RootsOn A stateAt horizon q → p = q)
    (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)) :
    ∃ g, A.root (stateAt t) g ∧ HistoricalRoots.Eligible A stateAt horizon g ∧
      Normative.Equivalent
        (Achievement.Realized A.history (HistoricalClosure.achievementSpan K) g)
        (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) ∧
      T19.Derives A (HistoricalClosure.achievementSpan K) stateAt horizon
        (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events) := by
  obtain ⟨g, root, selfContent⟩ := generate _ norm
  have held : Lifecycle.RootsOn A stateAt horizon g := ⟨t, inside, root⟩
  have only : ∀ p, Lifecycle.RootsOn A stateAt horizon p → p = g :=
    fun p hp => atMostOne p g hp held
  have possible := singleton_self_root_possible A stateAt horizon K (stateAt t) g only selfContent
  have eligible : HistoricalRoots.Eligible A stateAt horizon g := ⟨held, possible⟩
  let selected : HistoricalClosure.Selected A stateAt horizon := ⟨g, eligible⟩
  have complete : ∀ r : HistoricalClosure.Selected A stateAt horizon, r ∈ [selected] := by
    intro r
    have eq : r = selected := Subtype.ext (only r.val r.property.1)
    simp [eq]
  refine ⟨g, root, eligible, ?_, ?_⟩
  · intro x
    exact (selfContent x).trans (joint_iff_amount A stateAt horizon K C weight events positive x)
  · exact T19.derive_universe_closure A stateAt horizon K (stateAt t) [selected]
      (by intro h; cases h) complete C weight events positive

/-- Uniqueness of the closure content on the SAME history and selected family.
This is not yet the full SE-open dynamical fixed-point theorem T19-FP. -/
theorem same_closure_unique_content
    (joint p q : Normative.Claim State)
    (hp : Normative.Equivalent p joint) (hq : Normative.Equivalent q joint) :
    Normative.Equivalent p q := fun x => (hp x).trans (hq x).symm

end ATI.Reconstruction.DirectGeneration
