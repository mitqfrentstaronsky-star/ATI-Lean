import ATI.Reconstruction.PurposeStructure
import ATI.Reconstruction.StandingNorms

/-! T19 numeric re-expression preserving D7 direction.

This module retains the historical T19 numeric proof and adds what it did not
previously track: the family of full root-purpose objects and its action relation.
The numeric purpose INHERITS that relation; it does not acquire an argmax policy.
The root interpretation below is an explicit representation obligation. Its target
agreement must hold throughout the supplied semantic State domain, not merely at
observed positions. This is not a completed physical realization or a proof that
such an interpretation exists for every historical model.
-/
namespace ATI.Reconstruction.PurposeT19
open PurposeStructure
universe s p i j e v t
variable {State : Type s} {Root : Type p} {Index : Type i}
variable {Point : Type j} {Event : Type e} {Value : Type v} {Token : Type t}
variable {A : Facts.Frame State Root Index Point} {stateAt : Index → State}
variable {horizon : Index → Prop}

/-- Preserve complete purpose objects supplied by the D7 interpretation.
The interface does NOT recreate a root object from an achievement truth value. -/
structure FactPurposeData
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (M : Model State Token State)
    (root : HistoricalClosure.Selected A stateAt horizon) where
  condition : State → State → Prop
  necessary : ∀ x outcome,
    Achievement.Realized A.history (HistoricalClosure.achievementSpan K) root.val outcome →
      condition x outcome
  directs : State → Token → Prop
  evaluation : ∀ x token, M.present x token →
    (directs x token ↔ condition x (M.predicts x token))

def factPurpose
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (M : Model State Token State)
    (root : HistoricalClosure.Selected A stateAt horizon)
    (D : FactPurposeData K M root) : Purpose M :=
  { target := Achievement.Realized A.history
      (HistoricalClosure.achievementSpan K) root.val
    condition := D.condition
    necessary := D.necessary
    directs := D.directs
    evaluation := D.evaluation }

structure RootMeaning (K : HistoricalClosure.Context A stateAt horizon Event)
    (M : Model State Token State) where
  data : ∀ root, FactPurposeData K M root
  faithful_governs : ∀ root x, A.faithful x root.val →
    Governs (factPurpose K M root (data root)) x

def RootMeaning.purpose
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (M : Model State Token State) (R : RootMeaning K M)
    (root : HistoricalClosure.Selected A stateAt horizon) : Purpose M :=
  factPurpose K M root (R.data root)

variable (K : HistoricalClosure.Context A stateAt horizon Event)
variable (M : Model State Token State) (R : RootMeaning K M)
/-- The original Facts root/fidelity interface now has operational meaning. -/
theorem held_root_governs (root : HistoricalClosure.Selected A stateAt horizon)
    (x : State) (held : A.root x root.val) :
      Governs (RootMeaning.purpose K M R root) x :=
  R.faithful_governs root x
    (A.purpose_requires_fidelity x root.val (Facts.root_is_operative A x root.val held))

variable (C : Magnitude.Carrier Value) (weight : Event → Value)
variable (events : PaperI.FiniteMeasure.Enumeration
  (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
variable (positive : ∀ event,
  FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event → C.lt C.zero (weight event))

include K M R C weight events positive

theorem family_target_is_numeric (x : State) :
    (family (RootMeaning.purpose K M R)).target x ↔
      FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events x := by
  have same : (family (RootMeaning.purpose K M R)).target x ↔
      FiniteClosureContent.AllAchieved (HistoricalClosure.closureFrame K) x := by
    constructor
    · intro h root
      exact (HistoricalClosure.selected_achievement_equivalent K root x).mp (h root)
    · intro h root
      exact (HistoricalClosure.selected_achievement_equivalent K root x).mpr (h root)
  exact same.trans (FiniteClosureContent.all_achieved_iff_full_amount
    (HistoricalClosure.closureFrame K) C weight events positive x)

/-- Fixed numeric expression of the same joint purpose, including its D.
No chosen-action argument and no candidate-dependent goal reconstruction. -/
def numericPurpose : Purpose M :=
  reexpress (family (RootMeaning.purpose K M R))
    (FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame K) C weight events)
    (family_target_is_numeric K M R C weight events positive)

theorem numeric_preserves_full_purpose :
    Equivalent (family (RootMeaning.purpose K M R)) (numericPurpose K M R C weight events positive) :=
  reexpress_equivalent _ _ _

theorem numeric_preserves_governance (x : State) :
    Governs (numericPurpose K M R C weight events positive) x ↔
      ∀ root, Governs (RootMeaning.purpose K M R root) x := by
  exact (equivalent_preserves_governance _ _
    (numeric_preserves_full_purpose K M R C weight events positive) x).symm.trans
      (family_governance (RootMeaning.purpose K M R) x)

/-- The old numeric derivation is reused without weakening its premises.
The conclusion is now the target projection of the full numeric purpose. -/
theorem numeric_target_derived (x : State)
    (roots : List (HistoricalClosure.Selected A stateAt horizon)) (nonempty : roots ≠ [])
    (complete : ∀ root, root ∈ roots) :
    T19.Derives A (HistoricalClosure.achievementSpan K) stateAt horizon
      (numericPurpose K M R C weight events positive).target :=
  T19.derive_universe_closure A stateAt horizon K x roots nonempty complete C weight events positive

/-- If the same full purpose governs the actual choice, its inherited root
constraints can exclude tokens. Destruction must be proved, never inferred
merely from a smaller numeric result or presumed by a self-prediction oracle. -/
theorem numeric_excludes_root_destroyer (x : State)
    (governs : Governs (numericPurpose K M R C weight events positive) x)
    (root : HistoricalClosure.Selected A stateAt horizon) (token : Token)
    (destroys : ¬ (RootMeaning.purpose K M R root).condition x (M.predicts x token)) :
    ¬ M.selected x token := by
  exact cannot_select_destroying_token (RootMeaning.purpose K M R root) x
    ((numeric_preserves_governance K M R C weight events positive x).mp governs root)
    token destroys

end ATI.Reconstruction.PurposeT19
