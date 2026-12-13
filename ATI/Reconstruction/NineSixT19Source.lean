import ATI.Reconstruction.NineSixCognition
import ATI.Reconstruction.PurposeT19

/-! SAME-scene provenance gate. An arbitrary purpose parameter or a T19
witness in an unrelated model is not sufficient. The source below must use
NineSixCognition.Snapshot and its actual representation/selection model.
This supplies a constructor when the scene's RootMeaning and adoption evidence
are proved. It does not claim those concrete data have already been constructed.
-/
namespace ATI.Reconstruction.NineSixT19Source
open PurposeStructure NineSixCognition
universe r i j e
variable {Root : Type r} {Index : Type i} {Point : Type j} {Event : Type e}
variable {A : Facts.Frame Snapshot Root Index Point}
variable {stateAt : Index → Snapshot} {horizon : Index → Prop}

structure Certified (A : Facts.Frame Snapshot Root Index Point)
    (W : Achievement.Span Snapshot Root Index) (stateAt : Index → Snapshot)
    (horizon : Index → Prop) (P : Purpose model) where
  reference : ReferenceEvidence P
  derived : T19.Derives A W stateAt horizon P.target

/-- The purpose object is computed from this scene's T19 inputs, not supplied
as an unconstrained target such as 'reach 9'. Its D is inherited as before. -/
def fromNumeric
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (meaning : PurposeT19.RootMeaning K model)
    (roots : List (HistoricalClosure.Selected A stateAt horizon)) (nonempty : roots ≠ [])
    (complete : ∀ root, root ∈ roots) (weight : Event → Nat)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ event, FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      Models.natCarrier.lt Models.natCarrier.zero (weight event))
    (reference : ReferenceEvidence
      (PurposeT19.numericPurpose K model meaning Models.natCarrier weight events positive)) :
    Certified A (HistoricalClosure.achievementSpan K) stateAt horizon
      (PurposeT19.numericPurpose K model meaning Models.natCarrier weight events positive) :=
  ⟨reference, PurposeT19.numeric_target_derived K model meaning Models.natCarrier
    weight events positive beforeChoice roots nonempty complete⟩

/-- End-to-end conditional signature: source, reference, dominance, terminal
rule, and the two actual TARGET evaluations are all visible. No source field
contains the conclusion 'select 9'. The evaluations are NOT yet discharged. -/
theorem certified_terminal_choice
    {W : Achievement.Span Snapshot Root Index} {P : Purpose model}
    (source : Certified A W stateAt horizon P) (actualChoice : Action)
    (governs : Governs P (resultOf actualChoice))
    (rule : TerminalDecision.Rule P (resultOf actualChoice))
    (nine_achieves : P.target (resultOf .nine))
    (six_fails : ¬ P.target (resultOf .six)) : actualChoice = .nine := by
  have same := (same_purpose_read_before_either_conditional P source.reference).1
  have n : (PurposeSelfReference.readPurpose source.reference.registry ()).target (resultOf .nine) := by
    rw [same]
    exact nine_achieves
  have s : ¬ (PurposeSelfReference.readPurpose source.reference.registry ()).target (resultOf .six) := by
    rw [same]
    exact six_fails
  exact (terminal_goal_determines_actual_choice P source.reference actualChoice governs rule n s).1

end ATI.Reconstruction.NineSixT19Source
