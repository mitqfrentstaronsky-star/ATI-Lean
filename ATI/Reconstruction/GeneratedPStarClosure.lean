import ATI.Reconstruction.PurposeT19
import ATI.Reconstruction.FactualPurposeQuantity

namespace ATI.Reconstruction.PurposeT19
open PurposeStructure

universe s p i j e v t

variable {State : Type s} {Root : Type p} {Index : Type i}
variable {Point : Type j} {Event : Type e} {Value : Type v} {Token : Type t}
variable {A : Facts.Frame State Root Index Point} {stateAt : Index → State}
variable {horizon : Index → Prop}
variable (K : HistoricalClosure.Context A stateAt horizon Event)
variable (M : Model State Token State) (R : RootMeaning K M)
variable (C : Magnitude.Carrier Value) (weight : Event → Value)
variable (events : PaperI.FiniteMeasure.Enumeration
  (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
variable (positive : ∀ event,
  FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
    C.lt C.zero (weight event))

theorem numeric_target_iff_joint_realization (x : State) :
    (numericPurpose K M R C weight events positive).target x ↔
      HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K)
        stateAt horizon x := by
  change FiniteClosureContent.FullAmountReached
    (HistoricalClosure.closureFrame K) C weight events x ↔ _
  rw [← FiniteClosureContent.all_achieved_iff_full_amount
    (HistoricalClosure.closureFrame K) C weight events positive x]
  constructor
  · intro h p eligible
    exact (HistoricalClosure.selected_achievement_equivalent K ⟨p, eligible⟩ x).mpr
      (h ⟨p, eligible⟩)
  · intro h root
    exact (HistoricalClosure.selected_achievement_equivalent K root x).mp
      (h root.val root.property)

theorem numeric_target_of_common_terminal (terminal : State)
    (reached : ∀ root : HistoricalClosure.Selected A stateAt horizon,
      K.timeline.le (K.resolved root).endpoint (K.position terminal)) :
    (numericPurpose K M R C weight events positive).target terminal := by
  change FiniteClosureContent.FullAmountReached
    (HistoricalClosure.closureFrame K) C weight events terminal
  apply (FiniteClosureContent.all_achieved_iff_full_amount
    (HistoricalClosure.closureFrame K) C weight events positive terminal).mp
  intro root
  exact (FiniteClosureContent.achieved_iff_endpoint_reached
    (HistoricalClosure.closureFrame K) terminal root).mpr (reached root)

end ATI.Reconstruction.PurposeT19

/-!
An extensional, predicate-target account of the *new-admission case* in Paper
II's T19-FP analysis. The old closure constructs the full purpose first. The
fresh name is distinct from every old root; its eligibility still depends on
factual possibility. D16(ii) may instead reaffirm an already held P*; this
model construction is not a theorem that D16 always generates a fresh token.
No factual success is used to construct the purpose.
-/
namespace ATI.Reconstruction.GeneratedPStarClosure
open PurposeStructure
universe s p i j e v t

variable {State : Type s} {Root : Type p} {Index : Type i}
variable {Point : Type j} {Event : Type e} {Value : Type v} {Token : Type t}
variable {A : Facts.Frame State Root Index Point} {stateAt : Index → State}
variable {horizon : Index → Prop}

/-- A fresh identifier for the new-admission case, not an assertion that
every D16(ii) conversion must allocate a fresh token. -/
inductive GeneratedGoal (Root : Type p) where
  | old : Root → GeneratedGoal Root
  | pStar : GeneratedGoal Root

variable (K : HistoricalClosure.Context A stateAt horizon Event)
variable (M : Model State Token State) (R : PurposeT19.RootMeaning K M)
variable (C : Magnitude.Carrier Value) (weight : Event → Value)
variable (events : PaperI.FiniteMeasure.Enumeration
  (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
variable (positive : ∀ event,
  FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
    C.lt C.zero (weight event))

/-- The generated identifier denotes the already constructed *full* purpose.
This does not create a second purpose or assume that it succeeds. -/
def pStarPurpose : Purpose M :=
  PurposeT19.numericPurpose K M R C weight events positive

theorem pStarPurpose_identity :
    pStarPurpose K M R C weight events positive =
      PurposeT19.numericPurpose K M R C weight events positive := rfl

/-- Only the newly generated identifier needs a new interpretation here;
old root-purpose interpretations remain those of the original model. -/
def generatedGoalPurpose : GeneratedGoal Root → Option (Purpose M)
  | .old _ => none
  | .pStar => some (pStarPurpose K M R C weight events positive)

theorem pStar_goal_denotes_numericPurpose :
    generatedGoalPurpose K M R C weight events positive
      (GeneratedGoal.pStar : GeneratedGoal Root) =
        some (PurposeT19.numericPurpose K M R C weight events positive) := rfl

/-- The episode uses the supplied actual state trajectory. Its birth time is
separate from the purpose's target and is not a success witness. -/
def pStarEpisode (actualStates : Nat → State) (generated : Nat) :
    PurposeLifecycle.Episode (pStarPurpose K M R C weight events positive) :=
  ⟨actualStates, generated⟩

/-- Root membership is independent of factual success. -/
def UpdatedRoot (oldRoot : Root → Prop) : GeneratedGoal Root → Prop
  | .old p => oldRoot p
  | .pStar => True

theorem pStar_in_updated_roots (oldRoot : Root → Prop) :
    UpdatedRoot oldRoot (GeneratedGoal.pStar : GeneratedGoal Root) := True.intro

/-- D8 eligibility is applied only after root membership. P* is in the root
structure unconditionally, but not necessarily in its eligible subset. -/
def UpdatedEligible
    (H : PurposeLifecycle.Episode (pStarPurpose K M R C weight events positive)) :
    GeneratedGoal Root → Prop
  | .old p => HistoricalRoots.Eligible A stateAt horizon p
  | .pStar => PurposeLifecycle.Possible H

/-- The generated root is in R1 unconditionally; factual possibility only
filters the eligible subset E1. -/
theorem updated_eligible_iff_root_and_possible
    (H : PurposeLifecycle.Episode (pStarPurpose K M R C weight events positive))
    (g : GeneratedGoal Root) :
    UpdatedEligible K M R C weight events positive H g ↔
      UpdatedRoot (Lifecycle.RootsOn A stateAt horizon) g ∧
      match g with
      | .old p => Facts.Possible A p
      | .pStar => PurposeLifecycle.Possible H := by
  cases g with
  | old p => rfl
  | pStar => simp [UpdatedEligible, UpdatedRoot]

/-- Historical completion by a cutoff. Old roots retain their original
achievement semantics; the new root uses its own actual-history episode. -/
def UpdatedJoint
    (H : PurposeLifecycle.Episode (pStarPurpose K M R C weight events positive))
    (atCutoff : Nat → State) (cutoff : Nat) : Prop :=
  ∀ g : GeneratedGoal Root,
    UpdatedEligible K M R C weight events positive H g →
      match g with
      | .old p => Achievement.Realized A.history
          (HistoricalClosure.achievementSpan K) p (atCutoff cutoff)
      | .pStar => PurposeLifecycle.AchievedBy H cutoff

theorem updated_joint_iff_old_and_conditional_star
    (H : PurposeLifecycle.Episode (pStarPurpose K M R C weight events positive))
    (atCutoff : Nat → State) (cutoff : Nat) :
    UpdatedJoint K M R C weight events positive H atCutoff cutoff ↔
      HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K)
        stateAt horizon (atCutoff cutoff) ∧
      (PurposeLifecycle.Possible H → PurposeLifecycle.AchievedBy H cutoff) := by
  constructor
  · intro h
    constructor
    · intro p hp
      exact h (.old p) hp
    · intro hp
      exact h .pStar hp
  · rintro ⟨hold, hstar⟩ g hg
    cases g with
    | old p => exact hold p hg
    | pStar => exact hstar hg

/-- The non-self-referential numeric target absorbs the newly eligible P*
conjunct. This uses no premise asserting that P* is possible. The cutoff must
be an actual state of this very episode and no earlier than its generation. -/
theorem updated_joint_iff_original_target
    (H : PurposeLifecycle.Episode (pStarPurpose K M R C weight events positive))
    (cutoff : Nat) (afterBirth : H.generated ≤ cutoff) :
    UpdatedJoint K M R C weight events positive H H.actual cutoff ↔
      (pStarPurpose K M R C weight events positive).target (H.actual cutoff) := by
  rw [updated_joint_iff_old_and_conditional_star]
  rw [← PurposeT19.numeric_target_iff_joint_realization
    K M R C weight events positive (H.actual cutoff)]
  constructor
  · exact And.left
  · intro htarget
    refine ⟨htarget, ?_⟩
    intro _
    exact ⟨cutoff, afterBirth, Nat.le_refl _, htarget⟩

/-- Adding the new root does not strengthen the completed closure at an
actual cutoff after its birth. This is independent of P*'s possibility. -/
theorem updated_joint_iff_old_joint
    (H : PurposeLifecycle.Episode (pStarPurpose K M R C weight events positive))
    (cutoff : Nat) (afterBirth : H.generated ≤ cutoff) :
    UpdatedJoint K M R C weight events positive H H.actual cutoff ↔
      HistoricalRoots.JointRealization A (HistoricalClosure.achievementSpan K)
        stateAt horizon (H.actual cutoff) := by
  exact (updated_joint_iff_original_target K M R C weight events positive
    H cutoff afterBirth).trans
      (PurposeT19.numeric_target_iff_joint_realization
        K M R C weight events positive (H.actual cutoff))

/-- Direct self-inclusion reductio: once the old closure has a factual cutoff,
assuming the newly generated P* impossible contradicts its own target at that
cutoff. The old-closure witness, not P*'s success, is the input. -/
theorem pStar_possible_by_self_inclusion
    (H : PurposeLifecycle.Episode (pStarPurpose K M R C weight events positive))
    (cutoff : Nat) (afterBirth : H.generated ≤ cutoff)
    (oldJoint : HistoricalRoots.JointRealization A
      (HistoricalClosure.achievementSpan K) stateAt horizon (H.actual cutoff)) :
    PurposeLifecycle.Possible H := by
  apply Classical.byContradiction
  intro impossible
  have updated : UpdatedJoint K M R C weight events positive H H.actual cutoff :=
    (updated_joint_iff_old_joint K M R C weight events positive
      H cutoff afterBirth).mpr oldJoint
  have target := (updated_joint_iff_original_target K M R C weight events positive
    H cutoff afterBirth).mp updated
  exact impossible ⟨cutoff, afterBirth, target⟩

private theorem member_le_foldr_max (xs : List Nat) (base n : Nat)
    (member : n ∈ xs) : n ≤ xs.foldr max base := by
  induction xs with
  | nil => cases member
  | cons a rest ih =>
      rcases List.mem_cons.mp member with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem base_le_foldr_max (xs : List Nat) (base : Nat) :
    base ≤ xs.foldr max base := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a rest ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

/-- The latest old-root endpoint, or the new purpose's birth time if later.
This is a finite-history cutoff, not a prediction horizon. -/
def finiteClosureCutoff
    {A : Facts.Frame State Root Nat Point} {stateAt : Nat → State}
    {horizon : Nat → Prop}
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (generated : Nat)
    (roots : List (HistoricalClosure.Selected A stateAt horizon)) : Nat :=
  (roots.map fun r => (K.resolved r).endpoint).foldr max generated

/-- Finite success of all old eligible roots supplies factual success of the
new, full numeric purpose without assuming its own possibility. The context's
resolutions come only from old eligibility. `position_actual` and `time_order`
identify the actual observation path with that same historical clock. -/
theorem finite_old_closure_implies_pstar_possible
    {A : Facts.Frame State Root Nat Point} {stateAt : Nat → State}
    {horizon : Nat → Prop}
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (M : Model State Token State) (R : PurposeT19.RootMeaning K M)
    (C : Magnitude.Carrier Value) (weight : Event → Value)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
        C.lt C.zero (weight event))
    (generated : Nat)
    (roots : List (HistoricalClosure.Selected A stateAt horizon))
    (_nonempty : roots ≠ [])
    (complete : ∀ r : HistoricalClosure.Selected A stateAt horizon, r ∈ roots)
    (time_order : ∀ a b : Nat, K.timeline.le a b ↔ a ≤ b)
    (position_actual : ∀ t, K.position (stateAt t) = t) :
    PurposeLifecycle.Possible
      (pStarEpisode K M R C weight events positive stateAt generated) := by
  let T := finiteClosureCutoff K generated roots
  have hbirth : generated ≤ T :=
    base_le_foldr_max (roots.map fun r => (K.resolved r).endpoint) generated
  have hend : ∀ r : HistoricalClosure.Selected A stateAt horizon,
      K.timeline.le (K.resolved r).endpoint (K.position (stateAt T)) := by
    intro r
    rw [position_actual]
    exact (time_order _ _).mpr
      (member_le_foldr_max _ _ _ (List.mem_map.mpr ⟨r, complete r, rfl⟩))
  have htarget : (pStarPurpose K M R C weight events positive).target (stateAt T) :=
    PurposeT19.numeric_target_of_common_terminal K M R C weight events positive
      (stateAt T) hend
  exact ⟨T, hbirth, htarget⟩

/-- D9 is applied only after D8 factual possibility has been established. -/
theorem finite_old_closure_implies_pstar_indicator_one
    {A : Facts.Frame State Root Nat Point} {stateAt : Nat → State}
    {horizon : Nat → Prop}
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (M : Model State Token State) (R : PurposeT19.RootMeaning K M)
    (C : Magnitude.Carrier Value) (weight : Event → Value)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
        C.lt C.zero (weight event))
    (generated : Nat)
    (roots : List (HistoricalClosure.Selected A stateAt horizon))
    (nonempty : roots ≠ [])
    (complete : ∀ r : HistoricalClosure.Selected A stateAt horizon, r ∈ roots)
    (time_order : ∀ a b : Nat, K.timeline.le a b ↔ a ≤ b)
    (position_actual : ∀ t, K.position (stateAt t) = t) :
    FactualPurposeQuantity.x
      (pStarEpisode K M R C weight events positive stateAt generated) = 1 := by
  have hpossible := finite_old_closure_implies_pstar_possible
    K M R C weight events positive generated roots nonempty complete
    time_order position_actual
  simp [FactualPurposeQuantity.x, hpossible]

/-- In the final finite model the new root is eligible, not merely present.
The only success input is the old roots' `K.resolved` data. -/
theorem pStar_eligible_of_finite_old_closure
    {A : Facts.Frame State Root Nat Point} {stateAt : Nat → State}
    {horizon : Nat → Prop}
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (M : Model State Token State) (R : PurposeT19.RootMeaning K M)
    (C : Magnitude.Carrier Value) (weight : Event → Value)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
        C.lt C.zero (weight event))
    (generated : Nat)
    (roots : List (HistoricalClosure.Selected A stateAt horizon))
    (nonempty : roots ≠ [])
    (complete : ∀ r : HistoricalClosure.Selected A stateAt horizon, r ∈ roots)
    (time_order : ∀ a b : Nat, K.timeline.le a b ↔ a ≤ b)
    (position_actual : ∀ t, K.position (stateAt t) = t) :
    UpdatedEligible K M R C weight events positive
      (pStarEpisode K M R C weight events positive stateAt generated)
      (GeneratedGoal.pStar : GeneratedGoal Root) := by
  change PurposeLifecycle.Possible
    (pStarEpisode K M R C weight events positive stateAt generated)
  exact finite_old_closure_implies_pstar_possible
    K M R C weight events positive generated roots nonempty complete
    time_order position_actual

theorem updated_eligible_nonempty_of_finite_old_closure
    {A : Facts.Frame State Root Nat Point} {stateAt : Nat → State}
    {horizon : Nat → Prop}
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (M : Model State Token State) (R : PurposeT19.RootMeaning K M)
    (C : Magnitude.Carrier Value) (weight : Event → Value)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event,
      FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
        C.lt C.zero (weight event))
    (generated : Nat)
    (roots : List (HistoricalClosure.Selected A stateAt horizon))
    (nonempty : roots ≠ [])
    (complete : ∀ r : HistoricalClosure.Selected A stateAt horizon, r ∈ roots)
    (time_order : ∀ a b : Nat, K.timeline.le a b ↔ a ≤ b)
    (position_actual : ∀ t, K.position (stateAt t) = t) :
    ∃ g : GeneratedGoal Root,
      UpdatedEligible K M R C weight events positive
        (pStarEpisode K M R C weight events positive stateAt generated) g :=
  ⟨.pStar, pStar_eligible_of_finite_old_closure
    K M R C weight events positive generated roots nonempty complete
    time_order position_actual⟩

end ATI.Reconstruction.GeneratedPStarClosure
