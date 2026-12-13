import ATI.Reconstruction.FixedPoint
import ATI.Reconstruction.ProspectiveDominance
import ATI.Reconstruction.Models

/-! Conditional first-order links between T19-FP root revision and the
prospective evaluator. The actual root transition, normative equivalence, and
action-indexed cognitive comparisons are kept distinct. In particular,
non-equivalence alone does not imply incompatibility; the Paper II T19-FP
classification of a genuinely rival meta-purpose is an explicit premise. -/
namespace ATI.Reconstruction.RootUpdateProspective

open ProspectiveDominance

universe u v i j

/-- A completed reflective update at which the T19 root is retained. Its
exclusion field is the consequence already proved by T19/Facts from O1. -/
structure RootUpdate
    {State : Type u} {Goal : Type v} {Index : Type i} {Point : Type j}
    (A : Facts.Frame State Goal Index Point)
    (step : State → State → Prop) (before after : State) (star : Goal) where
  moved : step before after
  star_after : A.root after star
  incompatible_excluded :
    ∀ rival, A.incompatible after star rival → ¬ A.root after rival

def RootUpdate.ofT19Result
    {State : Type u} {Goal : Type v} {Index : Type i} {Point : Type j}
    (A : Facts.Frame State Goal Index Point)
    (step : State → State → Prop) (before after : State) (star : Goal)
    (moved : step before after)
    (result : A.root after star ∧
      ∀ rival, A.incompatible after star rival → ¬ A.root after rival) :
    RootUpdate A step before after star where
  moved := moved
  star_after := result.1
  incompatible_excluded := result.2

/-- If a conflicting root was held before the completed update, the root set
really changes. This is not a claim that every reflective step must change it. -/
theorem incompatible_old_root_is_removed
    {State : Type u} {Goal : Type v} {Index : Type i} {Point : Type j}
    {A : Facts.Frame State Goal Index Point}
    {step : State → State → Prop} {before after : State} {star rival : Goal}
    (U : RootUpdate A step before after star)
    (old : A.root before rival) (conflict : A.incompatible after star rival) :
    step before after ∧ ¬ A.root after rival ∧
      ¬ FixedPoint.RootStable A before after := by
  have removed := U.incompatible_excluded rival conflict
  refine ⟨U.moved, removed, ?_⟩
  intro stable
  exact removed ((stable rival).mpr old)

theorem held_pstar_updates_root_set
    {State : Type u} {Goal : Type v} {Index : Type i} {Point : Type j}
    {A : Facts.Frame State Goal Index Point}
    {step : State → State → Prop} {before after : State} {star rival : Goal}
    (U : RootUpdate A step before after star)
    (heldStar : A.root before star) (heldRival : A.root before rival)
    (conflict : A.incompatible after star rival) :
    A.root before star ∧ step before after ∧ A.root after star ∧
      ¬ A.root after rival ∧ ¬ FixedPoint.RootStable A before after := by
  have changed := incompatible_old_root_is_removed U heldRival conflict
  exact ⟨heldStar, changed.1, U.star_after, changed.2.1, changed.2.2⟩

/-- End-to-end finite T19 instance: a completed independent reflection derives
and retains P*, then O1 removes a formerly held incompatible root. The change
in root set follows only when such an old rival exists. -/
theorem t19_reflection_updates_conflicting_root
    {State : Type u} {Goal : Type v} {Index : Type i} {Point : Type j}
    {Event : Type} {V : Type}
    (A : Facts.Frame State Goal Index Point)
    (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (N : Normative.Layer State)
    (rules : T19.SourceRules A N (HistoricalClosure.achievementSpan K) stateAt horizon)
    (before after : State) (highest : D16.RootPossibilityNorm A N before)
    (roots : List (HistoricalClosure.Selected A stateAt horizon))
    (nonempty : roots ≠ []) (complete : ∀ r, r ∈ roots)
    (C : Magnitude.Carrier V) (weight : Event → V)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event))
    (R : ContentReflection.Reflection State Goal) (star rival : Goal)
    (content : Normative.Equivalent (R.targetContent star)
      (FiniteClosureContent.FullAmountReached
        (HistoricalClosure.closureFrame K) C weight events))
    (recognized : R.recognizes before star)
    (completed : T19.CompletedIndependentReflection A
      (HistoricalClosure.achievementSpan K) stateAt horizon R before after)
    (old : A.root before rival)
    (conflict : A.incompatible after star rival) :
    R.step before after ∧ A.root after star ∧ ¬ A.root after rival ∧
      ¬ FixedPoint.RootStable A before after := by
  have result := T19.t19_after_completed_independent_reflection
    A stateAt horizon K N rules before after highest roots nonempty complete
    C weight events positive R star content recognized completed
  let update : RootUpdate A R.step before after star :=
    RootUpdate.ofT19Result A R.step before after star completed.1
      ⟨result.2.1, result.2.2⟩
  have changed := incompatible_old_root_is_removed update old conflict
  exact ⟨changed.1, update.star_after, changed.2.1, changed.2.2⟩

/-- T19-FP's non-P* class excludes globally different meta-purposes only when
they are also not locally equivalent on every relevant sub-window. The last
field is the substantive T19-FP conflict bridge, not a theorem of inequality. -/
structure MetaRivalClassification
    {State : Type u} {Goal : Type v} {Index : Type i} {Point : Type j}
    (A : Facts.Frame State Goal Index Point) (atState : State) (star : Goal) where
  globallyEquivalent : Goal → Prop
  locallyEquivalentEveryWindow : Goal → Prop
  nonEquivalentConflicts : ∀ rival,
    ¬ globallyEquivalent rival → ¬ locallyEquivalentEveryWindow rival →
      A.incompatible atState star rival

theorem genuine_meta_rival_removed
    {State : Type u} {Goal : Type v} {Index : Type i} {Point : Type j}
    {A : Facts.Frame State Goal Index Point}
    {step : State → State → Prop} {before after : State} {star rival : Goal}
    (U : RootUpdate A step before after star)
    (C : MetaRivalClassification A after star)
    (old : A.root before rival)
    (notGlobal : ¬ C.globallyEquivalent rival)
    (notLocal : ¬ C.locallyEquivalentEveryWindow rival) :
    step before after ∧ ¬ A.root after rival ∧
      ¬ FixedPoint.RootStable A before after :=
  incompatible_old_root_is_removed U old
    (C.nonEquivalentConflicts rival notGlobal notLocal)


/-- A concrete boundary witness at the abstract D16 interface. Reflection is
completed and stable, two distinct possible targets remain roots, and there is
no identified conflict. The distinguished `.good` is only a test goal here;
this fixture does not derive it as T19's P*. -/
def compatibleStableUpdate :
    RootUpdate Models.agent Models.reflection.step
      .enriched .enriched .good where
  moved := rfl
  star_after := (Models.root_iff_held _ _).2 (Or.inl rfl)
  incompatible_excluded := by
    intro rival conflict
    exact False.elim conflict

theorem compatible_distinct_root_survives_completed_review :
    D16.CompletedReflection Models.agent Models.norms Models.reflection
      .enriched .enriched ∧
    RootUpdate Models.agent Models.reflection.step
      .enriched .enriched .good ∧
    D16.RootConformance Models.agent .enriched ∧
    Models.agent.root .enriched .good ∧
    Models.agent.root .enriched .otherPossible ∧
    Models.agent.history.target .good ≠
      Models.agent.history.target .otherPossible ∧
    ¬ Models.agent.incompatible .enriched .good .otherPossible ∧
    FixedPoint.RootStable Models.agent .enriched .enriched := by
  refine ⟨?_, compatibleStableUpdate, Models.enriched_conforms, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Models.review] using Models.review_completes .enriched
  · exact (Models.root_iff_held _ _).2 (Or.inl rfl)
  · exact (Models.root_iff_held _ _).2 (Or.inr rfl)
  · decide
  · intro conflict
    exact conflict
  · intro goal
    rfl

/- The prospective bridge concerns two descriptions of the SAME posterior
factual target on a common outcome domain and a common magnitude window. The
action-indexed predictions are cognitive data, not alternative actual worlds.
The target equivalence must be established for represented outcomes; a theorem
about the single actual history alone cannot supply it automatically. -/
structure SameProspectiveTarget (Action Outcome : Type) where
  candidates : List Action
  predicted : Action → List (Nat × Outcome)
  totalWeight : Nat
  totalWeight_positive : 0 < totalWeight
  common_probability_scale : ∀ action, action ∈ candidates →
    ((predicted action).map Prod.fst).sum = totalWeight
  allRootsTarget : Outcome → Prop
  pStarTarget : Outcome → Prop
  equivalent : Normative.Equivalent allRootsTarget pStarTarget
  magnitude : Outcome → Nat

/-- The finite historical closure theorem supplies the target equivalence.
All represented outcomes are evaluated with the SAME already specified factual
event window. `predicted` remains cognitive data; this constructor does not
create several actual histories or certify its forecasts as factually correct. -/
noncomputable def finiteClosureBridge
    {State Root Index Point Event Action : Type}
    (F : FiniteClosureContent.Frame State Root Index Point Event)
    (C : Magnitude.Carrier Nat) (weight : Event → Nat)
    (events : PaperI.FiniteMeasure.Enumeration (FiniteClosureContent.UniverseWindow F))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow F event → C.lt C.zero (weight event))
    (candidates : List Action) (predicted : Action → List (Nat × State))
    (totalWeight : Nat) (totalWeight_positive : 0 < totalWeight)
    (common_probability_scale : ∀ action, action ∈ candidates →
      ((predicted action).map Prod.fst).sum = totalWeight) :
    SameProspectiveTarget Action State where
  candidates := candidates
  predicted := predicted
  totalWeight := totalWeight
  totalWeight_positive := totalWeight_positive
  common_probability_scale := common_probability_scale
  allRootsTarget := FiniteClosureContent.AllAchieved F
  pStarTarget := FiniteClosureContent.FullAmountReached F C weight events
  equivalent := fun outcome =>
    FiniteClosureContent.all_achieved_iff_full_amount F C weight events positive outcome
  magnitude := fun outcome =>
    Magnitude.total C weight
      (events.events.filter (FiniteClosureContent.present F outcome))

/-- The historical frame restricts the root domain to eligible, factually
possible roots held at some point in the supplied horizon, including roots
held later than the current decision. -/
noncomputable def historicalPossibleRootsBridge
    {State Goal Index Point Event Action : Type}
    (A : Facts.Frame State Goal Index Point)
    (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (C : Magnitude.Carrier Nat) (weight : Event → Nat)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event))
    (candidates : List Action) (predicted : Action → List (Nat × State))
    (totalWeight : Nat) (totalWeight_positive : 0 < totalWeight)
    (common_probability_scale : ∀ action, action ∈ candidates →
      ((predicted action).map Prod.fst).sum = totalWeight) :
    SameProspectiveTarget Action State :=
  finiteClosureBridge (HistoricalClosure.closureFrame K)
    C weight events positive candidates predicted
    totalWeight totalWeight_positive common_probability_scale

/-- On the finite selected family of all factually possible historical roots,
the all-achieved claim and the factual P* closure claim have the same content.
This transports an obligation; it does not assert either claim actually holds. -/
theorem all_possible_historical_roots_ought_iff_pstar
    {State Goal Index Point Event : Type}
    (A : Facts.Frame State Goal Index Point)
    (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (C : Magnitude.Carrier Nat) (weight : Event → Nat)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event))
    (N : Normative.Layer State) (current : State) :
    N.ought current (FiniteClosureContent.AllAchieved
      (HistoricalClosure.closureFrame K)) ↔
    N.ought current (FiniteClosureContent.FullAmountReached
      (HistoricalClosure.closureFrame K) C weight events) :=
  Normative.ought_equivalent N current _ _
    (fun outcome => FiniteClosureContent.all_achieved_iff_full_amount
      (HistoricalClosure.closureFrame K) C weight events positive outcome)

noncomputable def SameProspectiveTarget.model
    {Action Outcome : Type}
    (B : SameProspectiveTarget Action Outcome) (target : Outcome → Prop) :
    ConditionalModel Action Outcome where
  candidates := B.candidates
  predicted := B.predicted
  q := fun _ outcome => by
    classical
    exact if target outcome then B.magnitude outcome else 0

theorem posterior_Q_agrees
    {Action Outcome : Type}
    (B : SameProspectiveTarget Action Outcome) (action : Action) (outcome : Outcome) :
    (B.model B.allRootsTarget).q action outcome =
      (B.model B.pStarTarget).q action outcome := by
  classical
  by_cases h : B.allRootsTarget outcome
  · have hs := (B.equivalent outcome).mp h
    simp [SameProspectiveTarget.model, h, hs]
  · have hs : ¬ B.pStarTarget outcome := fun star => h ((B.equivalent outcome).mpr star)
    simp [SameProspectiveTarget.model, h, hs]

/-- The retrospective target equivalence, once represented over the same
outcome domain and window, transports the obligation without factivity. -/
theorem all_roots_ought_iff_pstar_ought
    {Action Outcome : Type}
    (B : SameProspectiveTarget Action Outcome)
    (N : Normative.Layer Outcome) (current : Outcome) :
    N.ought current B.allRootsTarget ↔ N.ought current B.pStarTarget :=
  Normative.ought_equivalent N current _ _ B.equivalent

/-- The two cognitive descriptions assign the same conditional expected
posterior Q to every currently represented means. -/
theorem conditional_evaluators_agree
    {Action Outcome : Type}
    (B : SameProspectiveTarget Action Outcome) (action : Action) :
    prospectiveValue (B.model B.allRootsTarget) action =
      prospectiveValue (B.model B.pStarTarget) action := by
  change ((B.predicted action).map (fun pq =>
      pq.1 * (B.model B.allRootsTarget).q action pq.2)).sum =
    ((B.predicted action).map (fun pq =>
      pq.1 * (B.model B.pStarTarget).q action pq.2)).sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  cases pair with
  | mk weight outcome =>
    exact congrArg (fun value => weight * value) (posterior_Q_agrees B action outcome)

/-- Because each candidate's weights have the same positive total, this exact
fraction is the conditional expected posterior Q, with no truncating division. -/
noncomputable def normalizedConditionalQ
    {Action Outcome : Type} (B : SameProspectiveTarget Action Outcome)
    (target : Outcome → Prop) (action : Action) : WeightNormalization.Fraction :=
  WeightNormalization.normalize (prospectiveValue (B.model target) action)
    B.totalWeight B.totalWeight_positive

theorem normalized_conditional_Q_agrees
    {Action Outcome : Type}
    (B : SameProspectiveTarget Action Outcome) (action : Action) :
    normalizedConditionalQ B B.allRootsTarget action =
      normalizedConditionalQ B B.pStarTarget action := by
  unfold normalizedConditionalQ
  rw [conditional_evaluators_agree B action]

theorem strict_order_agrees
    {Action Outcome : Type}
    (B : SameProspectiveTarget Action Outcome) (higher lower : Action) :
    StrictlyHigher (B.model B.allRootsTarget) higher lower ↔
      StrictlyHigher (B.model B.pStarTarget) higher lower := by
  unfold StrictlyHigher
  rw [conditional_evaluators_agree B higher,
    conditional_evaluators_agree B lower]


end ATI.Reconstruction.RootUpdateProspective
