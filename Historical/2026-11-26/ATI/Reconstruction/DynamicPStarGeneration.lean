import ATI.Reconstruction.DirectGeneration
import ATI.Reconstruction.GeneratedPStarClosure

/-!
Paper II T19 and Corollary 19.4 treat a valid conclusion about the agent's own
purpose structure as entering its purpose structure through D16(ii), without
an additional discretionary adoption step. The existing `DirectGeneration.Rule`
expresses that conversion for its explicitly supplied class of valid claims.

That rule produces a purpose identifier existentially. Identifying the
identifier with a particular constructor, interpreting it as the *full* D7
purpose object, and coupling its choices to one actual history are separate
representation/realization tasks. No factual success is presumed here.
-/
namespace ATI.Reconstruction.DynamicPStarGeneration
open GeneratedPStarClosure
open PurposeStructure
universe s p i j e v w

variable {State : Type s} {Root : Type p} {Index : Type i}
variable {Point : Type j} {Event : Type e} {Value : Type v}

/-- D16(ii) applies to the T19 conclusion without a further adoption choice:
its generated root is operative and has the content of the already constructed
full numeric purpose. The existential rule does not, by itself, identify that
root with the fresh `.pStar` constructor or supply a physical history. -/
theorem t19_generates_root_with_numeric_purpose_content
    {Token : Type w}
    (A₀ : Facts.Frame State Root Index Point)
    (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A₀ stateAt horizon Event)
    (A₁ : Facts.Frame State (GeneratedGoal Root) Index Point)
    (content : GeneratedGoal Root → Normative.Claim State)
    (atGeneration : State)
    (generate : DirectGeneration.Rule A₁ content
      (T19.Derives A₀ (HistoricalClosure.achievementSpan K) stateAt horizon)
      atGeneration)
    (roots : List (HistoricalClosure.Selected A₀ stateAt horizon))
    (nonempty : roots ≠ [])
    (complete : ∀ r : HistoricalClosure.Selected A₀ stateAt horizon, r ∈ roots)
    (M : Model State Token State) (R : PurposeT19.RootMeaning K M)
    (C : Magnitude.Carrier Value) (weight : Event → Value)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
        C.lt C.zero (weight event)) :
    ∃ g : GeneratedGoal Root,
      A₁.root atGeneration g ∧ A₁.operative atGeneration g ∧
      Normative.Equivalent (content g)
        (PurposeT19.numericPurpose K M R C weight events positive).target := by
  obtain ⟨g, root, same⟩ := generate _
    (T19.derive_universe_closure A₀ stateAt horizon K atGeneration
      roots nonempty complete C weight events positive)
  refine ⟨g, root, Facts.root_is_operative A₁ atGeneration g root, ?_⟩
  intro x
  exact (same x).trans
    (PurposeT19.numeric_target_iff_full_amount
      K M R C weight events positive x).symm

/-- The existential D16(ii) output has two representational cases: an
inherited identifier may carry the T19 content, or the fresh identifier may
carry it. Paper II's T19-FP likewise distinguishes reaffirmation from new
admission. Content equivalence alone does not identify an inherited full
purpose object with P*. -/
theorem generated_numeric_content_old_or_new
    {Token : Type w}
    (A₁ : Facts.Frame State (GeneratedGoal Root) Index Point)
    (content : GeneratedGoal Root → Normative.Claim State)
    (atGeneration : State) (M : Model State Token State) (P : Purpose M)
    (h : ∃ g : GeneratedGoal Root,
      A₁.root atGeneration g ∧ A₁.operative atGeneration g ∧
        Normative.Equivalent (content g) P.target) :
    (∃ p : Root, A₁.root atGeneration (.old p) ∧
      Normative.Equivalent (content (.old p)) P.target) ∨
      (A₁.root atGeneration .pStar ∧
        Normative.Equivalent (content .pStar) P.target) := by
  obtain ⟨g, root, _, same⟩ := h
  cases g with
  | old p => exact Or.inl ⟨p, root, same⟩
  | pStar => exact Or.inr ⟨root, same⟩

/-- Exact identities required to transport old-root facts into an updated
frame. No root's success is asserted by these equalities. -/
structure OldRootHistoryAlignment
    (A₀ : Facts.Frame State Root Index Point)
    (A₁ : Facts.Frame State (GeneratedGoal Root) Index Point)
    (stateAt : Index → State) where
  actual_same : ∀ t, A₁.history.actual t = A₀.history.actual t
  target_old_same : ∀ p, A₁.history.target (.old p) = A₀.history.target p
  birth_old_same : ∀ p t,
    A₁.afterGeneration (.old p) t ↔ A₀.afterGeneration p t
  root_old_same : ∀ p t,
    A₁.root (stateAt t) (.old p) ↔ A₀.root (stateAt t) p

theorem old_possible_iff_updated_possible
    (A₀ : Facts.Frame State Root Index Point)
    (A₁ : Facts.Frame State (GeneratedGoal Root) Index Point)
    (stateAt : Index → State)
    (align : OldRootHistoryAlignment A₀ A₁ stateAt) (p : Root) :
    Facts.Possible A₁ (.old p) ↔ Facts.Possible A₀ p := by
  constructor
  · rintro ⟨t, birth, hit⟩
    exact ⟨t, (align.birth_old_same p t).mp birth,
      by simpa only [align.actual_same t, align.target_old_same p] using hit⟩
  · rintro ⟨t, birth, hit⟩
    exact ⟨t, (align.birth_old_same p t).mpr birth,
      by simpa only [align.actual_same t, align.target_old_same p] using hit⟩

theorem old_eligible_iff_updated_eligible
    (A₀ : Facts.Frame State Root Index Point)
    (A₁ : Facts.Frame State (GeneratedGoal Root) Index Point)
    (stateAt : Index → State) (horizon : Index → Prop)
    (align : OldRootHistoryAlignment A₀ A₁ stateAt) (p : Root) :
    HistoricalRoots.Eligible A₁ stateAt horizon (.old p) ↔
      HistoricalRoots.Eligible A₀ stateAt horizon p := by
  constructor
  · rintro ⟨⟨t, inside, held⟩, possible⟩
    exact ⟨⟨t, inside, (align.root_old_same p t).mp held⟩,
      (old_possible_iff_updated_possible A₀ A₁ stateAt align p).mp possible⟩
  · rintro ⟨⟨t, inside, held⟩, possible⟩
    exact ⟨⟨t, inside, (align.root_old_same p t).mpr held⟩,
      (old_possible_iff_updated_possible A₀ A₁ stateAt align p).mpr possible⟩

/-- A point-target `Facts.Frame` and a predicate-target P* episode classify
the very same actual occurrence only with an explicit factual projection,
target interpretation, and common birth scope. This interface does not
assert that either target ever occurs. -/
theorem generated_star_facts_possible_iff_episode_possible
    {Token : Type w} {M : Model State Token State} (P : Purpose M)
    (A₁ : Facts.Frame State (GeneratedGoal Root) Nat Point)
    (H : PurposeLifecycle.Episode P) (observe : State → Point)
    (same_actual : ∀ t, A₁.history.actual t = observe (H.actual t))
    (point_represents_target : ∀ t,
      observe (H.actual t) = A₁.history.target .pStar ↔ P.target (H.actual t))
    (same_birth : ∀ t, A₁.afterGeneration .pStar t ↔ H.generated ≤ t) :
    Facts.Possible A₁ (.pStar : GeneratedGoal Root) ↔
      PurposeLifecycle.Possible H := by
  constructor
  · rintro ⟨t, birth, hit⟩
    exact ⟨t, (same_birth t).mp birth,
      (point_represents_target t).mp
        (by simpa only [same_actual t] using hit)⟩
  · rintro ⟨t, birth, hit⟩
    exact ⟨t, (same_birth t).mpr birth,
      by simpa only [same_actual t] using (point_represents_target t).mpr hit⟩

end ATI.Reconstruction.DynamicPStarGeneration
