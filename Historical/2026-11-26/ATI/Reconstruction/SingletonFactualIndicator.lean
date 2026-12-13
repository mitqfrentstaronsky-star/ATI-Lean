import ATI.Reconstruction.DirectGeneration
import ATI.Reconstruction.FactualPurposeQuantity

/-!
The singleton self-root argument is about `Facts.Possible` on an actual
point-valued history. D10's indicator belongs to an `Episode` of a full
`Purpose`, whose actual history can have a different outcome type. This module
keeps the identification of those two actual histories explicit.
-/
namespace ATI.Reconstruction.SingletonFactualIndicator

open PurposeStructure PurposeLifecycle

universe s t o p

variable {State : Type s} {Token : Type t} {Outcome : Type o} {Point : Type p}
variable {M : Model State Token Outcome}

/-- Alignment of the actual history, target, and birth-time scope used by a
factual goal with the full purpose `P` indexing the D10 episode. It does not
identify the `Goal` and `Purpose` types or assert achievement. -/
structure FactualEpisodeAlignment
    (A : Facts.Frame State Goal Nat Point) (g : Goal)
    (P : Purpose M) (H : Episode P) (actualPoint : Outcome → Point) : Prop where
  actual_same : ∀ time, actualPoint (H.actual time) = A.history.actual time
  target_same : ∀ time,
    P.target (H.actual time) ↔ actualPoint (H.actual time) = A.history.target g
  generation_same : ∀ time, A.afterGeneration g time ↔ H.generated ≤ time

theorem possible_iff_episode_possible
    (A : Facts.Frame State Goal Nat Point) (g : Goal)
    (P : Purpose M) (H : Episode P) (actualPoint : Outcome → Point)
    (h : FactualEpisodeAlignment A g P H actualPoint) :
    Facts.Possible A g ↔ PurposeLifecycle.Possible H := by
  constructor
  · rintro ⟨time, generated, target⟩
    refine ⟨time, (h.generation_same time).mp generated, ?_⟩
    apply (h.target_same time).mpr
    rw [h.actual_same time]
    exact target
  · rintro ⟨time, generated, target⟩
    refine ⟨time, (h.generation_same time).mpr generated, ?_⟩
    rw [← h.actual_same time]
    exact (h.target_same time).mp target

theorem indicator_one_of_facts_possible
    (A : Facts.Frame State Goal Nat Point) (g : Goal)
    (P : Purpose M) (H : Episode P) (actualPoint : Outcome → Point)
    (h : FactualEpisodeAlignment A g P H actualPoint)
    (possible : Facts.Possible A g) :
    FactualPurposeQuantity.x H = 1 := by
  have episodePossible := (possible_iff_episode_possible A g P H actualPoint h).mp possible
  simp [FactualPurposeQuantity.x, episodePossible]

/-- Predicate-target self-reference. Unlike `singleton_self_root_possible`,
this does not identify the purpose target with the point-target `Realized`
claim at every state. It uses the same-history alignment only along the
episode's actual trajectory. That alignment is a substantive representation
premise, not a factual-success premise. -/
theorem singleton_predicate_target_possible
    (A : Facts.Frame State Goal Nat Point) (stateAt : Nat → State)
    (horizon : Nat → Prop) (K : HistoricalClosure.Context A stateAt horizon Event)
    (g : Goal) (D : Model State Token State) (P : Purpose D)
    (H : Episode P) (actualPoint : State → Point)
    (only : ∀ p, Lifecycle.RootsOn A stateAt horizon p → p = g)
    (target_joint : ∀ x : State, P.target x ↔
      HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K)
        stateAt horizon x)
    (aligned : FactualEpisodeAlignment A g P H actualPoint) :
    PurposeLifecycle.Possible H := by
  apply Classical.byContradiction
  intro notPossible
  have notFacts : ¬ Facts.Possible A g := fun hp =>
    notPossible ((possible_iff_episode_possible A g P H actualPoint aligned).mp hp)
  have joint : HistoricalRoots.JointRealization A
      (HistoricalClosure.achievementSpan K) stateAt horizon
      (H.actual H.generated) := by
    intro p eligible
    have same : p = g := only p eligible.1
    subst p
    exact False.elim (notFacts eligible.2)
  exact notPossible ⟨H.generated, Nat.le_refl _,
    (target_joint (H.actual H.generated)).mpr joint⟩

theorem singleton_predicate_target_indicator_one
    (A : Facts.Frame State Goal Nat Point) (stateAt : Nat → State)
    (horizon : Nat → Prop) (K : HistoricalClosure.Context A stateAt horizon Event)
    (g : Goal) (D : Model State Token State) (P : Purpose D)
    (H : Episode P) (actualPoint : State → Point)
    (only : ∀ p, Lifecycle.RootsOn A stateAt horizon p → p = g)
    (target_joint : ∀ x : State, P.target x ↔
      HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K)
        stateAt horizon x)
    (aligned : FactualEpisodeAlignment A g P H actualPoint) :
    FactualPurposeQuantity.x H = 1 := by
  have hp := singleton_predicate_target_possible A stateAt horizon K g D P H
    actualPoint only target_joint aligned
  simp [FactualPurposeQuantity.x, hp]

/-- Under the explicitly achievement-specialized generation rule, the sole
historical root inherits the joint content. The specialization is a premise,
not a consequence of bare D16 or of normative validity alone; no present
factual achievement is inferred from an `ought`. -/
theorem self_content_of_generated_sole_root
    (A : Facts.Frame State Goal Nat Point) (stateAt : Nat → State)
    (horizon : Nat → Prop) (K : HistoricalClosure.Context A stateAt horizon Event)
    (N : Normative.Layer State) (time : Nat) (inside : horizon time) (g : Goal)
    (only : ∀ p, Lifecycle.RootsOn A stateAt horizon p → p = g)
    (norm : N.ought (stateAt time)
      (HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K)
        stateAt horizon))
    (generate : DirectGeneration.Rule A
      (fun p => Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p)
      (N.ought (stateAt time)) (stateAt time)) :
    Normative.Equivalent
      (Achievement.Realized A.history (HistoricalClosure.achievementSpan K) g)
      (HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K)
        stateAt horizon) := by
  exact DirectGeneration.sole_root_generated_content A stateAt horizon time inside g
    (fun p => Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p)
    (N.ought (stateAt time)) _ only norm generate

/-- No factual-success premise: the independent joint-realization norm and
D16(ii) content-generation rule yield actual possibility by self-reference.
The norm and generation rule are explicit substantive source conditions. -/
theorem generated_sole_root_facts_possible
    (A : Facts.Frame State Goal Nat Point) (stateAt : Nat → State)
    (horizon : Nat → Prop) (K : HistoricalClosure.Context A stateAt horizon Event)
    (N : Normative.Layer State) (time : Nat) (inside : horizon time) (g : Goal)
    (only : ∀ p, Lifecycle.RootsOn A stateAt horizon p → p = g)
    (norm : N.ought (stateAt time)
      (HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K)
        stateAt horizon))
    (generate : DirectGeneration.Rule A
      (fun p => Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p)
      (N.ought (stateAt time)) (stateAt time)) :
    Facts.Possible A g := by
  exact DirectGeneration.singleton_self_root_possible A stateAt horizon K (stateAt time) g
    only (self_content_of_generated_sole_root A stateAt horizon K N time inside g only
      norm generate)

/-- The singleton-to-D10 result with `selfContent` discharged by the existing
D16(ii) source rule. Actual-history alignment remains an independent bridge. -/
theorem generated_sole_root_indicator_one
    (A : Facts.Frame State Goal Nat Point) (stateAt : Nat → State)
    (horizon : Nat → Prop) (K : HistoricalClosure.Context A stateAt horizon Event)
    (N : Normative.Layer State) (time : Nat) (inside : horizon time) (g : Goal)
    (P : Purpose M) (H : Episode P) (actualPoint : Outcome → Point)
    (only : ∀ p, Lifecycle.RootsOn A stateAt horizon p → p = g)
    (norm : N.ought (stateAt time)
      (HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K)
        stateAt horizon))
    (generate : DirectGeneration.Rule A
      (fun p => Achievement.Realized A.history (HistoricalClosure.achievementSpan K) p)
      (N.ought (stateAt time)) (stateAt time))
    (aligned : FactualEpisodeAlignment A g P H actualPoint) :
    FactualPurposeQuantity.x H = 1 := by
  exact indicator_one_of_facts_possible A g P H actualPoint aligned
    (generated_sole_root_facts_possible A stateAt horizon K N time inside g only norm
      generate)

/-- The singleton argument supplies factual possibility; the explicitly
aligned D10 episode then has indicator one. `selfContent` remains a premise,
not a theorem of bare root uniqueness or thin governance. -/
theorem singleton_self_root_indicator_one
    (A : Facts.Frame State Goal Nat Point) (stateAt : Nat → State)
    (horizon : Nat → Prop) (K : HistoricalClosure.Context A stateAt horizon Event)
    (x : State) (g : Goal) (P : Purpose M) (H : Episode P)
    (actualPoint : Outcome → Point)
    (only : ∀ p, Lifecycle.RootsOn A stateAt horizon p → p = g)
    (selfContent : Normative.Equivalent
      (Achievement.Realized A.history (HistoricalClosure.achievementSpan K) g)
      (HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K)
        stateAt horizon))
    (aligned : FactualEpisodeAlignment A g P H actualPoint) :
    FactualPurposeQuantity.x H = 1 := by
  exact indicator_one_of_facts_possible A g P H actualPoint aligned
    (DirectGeneration.singleton_self_root_possible A stateAt horizon K x g only selfContent)

end ATI.Reconstruction.SingletonFactualIndicator
