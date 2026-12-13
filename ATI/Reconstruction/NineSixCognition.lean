import ATI.Reconstruction.PurposeSelfReference
import ATI.Reconstruction.ProspectiveChoice
import ATI.Reconstruction.TerminalDecision

/-! The epistemic staging of the author's known 9/6 example.

`actualChoice` is an unknown variable in the specification; it is NOT an input
to the fixed purpose's target or to the recorded conditional amounts. Stages
separate actual cognitive tokens from occurrence of their referents. This module
implements reference to one's purpose FIRST. It does not supply a false proof
that arbitrary P is the established P*, or that P* rejects 6.
-/
namespace ATI.Reconstruction.NineSixCognition
open PurposeStructure PurposeSelfReference
abbrev Action := ProspectiveChoice.Path

inductive Stage where | reference | evaluate | execute deriving DecidableEq
inductive CognitiveToken where
  | ownPurpose
  | conditional (action : Action)
  deriving DecidableEq

def amount : Action → Nat := ProspectiveChoice.decision.amount

/-- Staging is part of the same state read by D7, not a separate label. -/
structure Snapshot where
  stage : Stage
  chosen : Option Action
  total : Nat

def beforeChoice : Snapshot := ⟨.reference, none, 0⟩
def atEvaluation : Snapshot := ⟨.evaluate, none, 0⟩
def resultOf (action : Action) : Snapshot := ⟨.execute, some action, amount action⟩

/-- Token occurrence is distinct from occurrence of its referent. -/
def tokenPresent (stage : Stage) (token : CognitiveToken) : Prop :=
  match token with
  | .ownPurpose => True
  | .conditional _ => stage ≠ .reference

def model : Model Snapshot Action Snapshot where
  present := fun snapshot action => tokenPresent snapshot.stage (.conditional action)
  predicts := fun _ action => resultOf action
  selected := fun snapshot action => snapshot.stage = .execute ∧ snapshot.chosen = some action
  selected_present := by
    intro snapshot action selected
    change snapshot.stage ≠ .reference
    rw [selected.1]
    decide

def occurred (stage : Stage) (actualChoice action : Action) : Prop :=
  stage = .execute ∧ actualChoice = action

/-- Evidence must come from an actual purpose registry. No blanket
`held := True` fixture is permitted to stand in for adoption of P*. -/
structure ReferenceEvidence (P : Purpose model) where
  registry : Registry model Unit Unit
  own : OwnPurpose registry beforeChoice () ()
  same_object : registry.purpose () = P

theorem first_step_references_own_purpose (P : Purpose model) (E : ReferenceEvidence P) :
    OwnPurpose E.registry beforeChoice () () := E.own

theorem same_purpose_read_before_either_conditional (P : Purpose model) (E : ReferenceEvidence P) :
    readPurpose E.registry () = P ∧
    ¬ model.present beforeChoice .nine ∧ ¬ model.present beforeChoice .six := by
  refine ⟨(reference_reads_same_full_purpose _ _ _ _ E.own).trans E.same_object, ?_, ?_⟩
  · exact fun h => h rfl
  · exact fun h => h rfl

theorem no_selection_before_reference_finishes (action : Action) :
    ¬ model.selected beforeChoice action := by
  intro h
  cases h.1

theorem d7_uses_the_actual_representation_stage (snapshot : Snapshot) (action : Action) :
    model.present snapshot action ↔ tokenPresent snapshot.stage (.conditional action) := Iff.rfl

theorem conditionals_are_cognitive_facts_not_occurrences (actualChoice : Action) :
    tokenPresent .evaluate (.conditional .nine) ∧
    tokenPresent .evaluate (.conditional .six) ∧
    ¬ occurred .evaluate actualChoice .nine ∧
    ¬ occurred .evaluate actualChoice .six := by
  refine ⟨by change Stage.evaluate ≠ Stage.reference; decide, by change Stage.evaluate ≠ Stage.reference; decide, ?_, ?_⟩ <;> intro h <;> cases h.1

/-- The known conditional is about what executing the action entails; it is
not an assertion that both antecedents occur. -/
theorem conditional_amount_is_correct (actualChoice action : Action)
    (execution : occurred .execute actualChoice action) :
    amount actualChoice = amount action := congrArg amount execution.2

theorem only_selected_referent_occurs (actualChoice : Action) :
    occurred .execute actualChoice actualChoice ∧
    ∀ other, other ≠ actualChoice → ¬ occurred .execute actualChoice other := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro other different h
  exact different h.2.symm

/-! The two conditional paths may share a cognitive prefix, but occurrences
after the one terminal choice have a branch tag. A single actual history can
contain events of only the selected branch. This exclusivity is a decision
fact, not a consequence of Paper I's no-self-edge typing rule (L-SEN). -/

abbrev BranchEvent := Action × Fin 9

def actualBranchHistory (actualChoice : Action) : List BranchEvent :=
  ((List.finRange 9).filter (fun event => decide (event.val < amount actualChoice))).map
    (fun event => (actualChoice, event))

def BranchOccurs (history : List BranchEvent) (branch : Action) : Prop :=
  ∃ event, event ∈ history ∧ event.1 = branch

theorem actual_branch_event_has_selected_tag (actualChoice : Action)
    (event : BranchEvent) (he : event ∈ actualBranchHistory actualChoice) :
    event.1 = actualChoice := by
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp he
  rfl

theorem single_choice_history_excludes_joint_branches
    (history : List BranchEvent) (actualChoice : Action)
    (singleChoice : ∀ event, event ∈ history → event.1 = actualChoice) :
    ¬ (BranchOccurs history .nine ∧ BranchOccurs history .six) := by
  rintro ⟨⟨nineEvent, hn, nineTag⟩, ⟨sixEvent, hs, sixTag⟩⟩
  have selectedNine : actualChoice = .nine := (singleChoice nineEvent hn).symm.trans nineTag
  have selectedSix : actualChoice = .six := (singleChoice sixEvent hs).symm.trans sixTag
  exact (by decide : (ProspectiveChoice.Path.nine : Action) ≠ .six)
    (selectedNine.symm.trans selectedSix)

theorem exclusive_paths_cannot_both_occur_in_one_history
    (actualChoice : Action) :
    ¬ (BranchOccurs (actualBranchHistory actualChoice) .nine ∧
       BranchOccurs (actualBranchHistory actualChoice) .six) := by
  exact single_choice_history_excludes_joint_branches _ actualChoice
    (actual_branch_event_has_selected_tag actualChoice)

theorem nine_history_has_only_nine_branch :
    BranchOccurs (actualBranchHistory .nine) .nine ∧
      ¬ BranchOccurs (actualBranchHistory .nine) .six := by
  constructor
  · refine ⟨(.nine, ⟨0, by decide⟩), ?_, rfl⟩
    simp [actualBranchHistory, amount, ProspectiveChoice.decision] <;> decide
  · intro six
    exact exclusive_paths_cannot_both_occur_in_one_history .nine
      ⟨⟨(.nine, ⟨0, by decide⟩), by
          simp [actualBranchHistory, amount, ProspectiveChoice.decision] <;> decide, rfl⟩, six⟩

theorem six_history_has_only_six_branch :
    BranchOccurs (actualBranchHistory .six) .six ∧
      ¬ BranchOccurs (actualBranchHistory .six) .nine := by
  constructor
  · refine ⟨(.six, ⟨0, by decide⟩), ?_, rfl⟩
    simp [actualBranchHistory, amount, ProspectiveChoice.decision] <;> decide
  · intro nine
    exact exclusive_paths_cannot_both_occur_in_one_history .six
      ⟨nine, ⟨(.six, ⟨0, by decide⟩), by
          simp [actualBranchHistory, amount, ProspectiveChoice.decision] <;> decide, rfl⟩⟩

/-- Same actual epistemic prefix for either possible assignment to the unknown.
The subject is not handed its future selection to justify its goal. -/
theorem cognitive_prefix_does_not_determine_choice :
    (∀ action, tokenPresent .evaluate (.conditional action)) ∧
    ¬ occurred .evaluate .nine .nine ∧ ¬ occurred .evaluate .six .six := by
  refine ⟨fun _ => by change Stage.evaluate ≠ Stage.reference; decide, ?_, ?_⟩ <;> intro h <;> cases h.1

/-- The precise remaining proof obligation is exposed: evaluate the 6-token
under the already referenced fixed purpose. No `amount 6 < amount 9` rule is
substituted for it. Once proved, exclusion is of ACTUAL selection. -/
theorem fixed_purpose_self_inference (P : Purpose model) (E : ReferenceEvidence P) (actualChoice : Action)
    (governs : Governs P (resultOf actualChoice))
    (violates : ¬ (readPurpose E.registry ()).condition
      (resultOf actualChoice) (resultOf .six)) : actualChoice ≠ .six := by
  have same := (same_purpose_read_before_either_conditional P E).1
  rw [same] at violates
  have excluded := cannot_select_destroying_token P (resultOf actualChoice) governs .six violates
  intro h
  apply excluded
  exact ⟨rfl, congrArg some h⟩

/-- The normative structural inference comes FIRST; factual path
classification is a consequence, not the source of the prohibition. The
fixed-purpose violation lemma is still an explicit, unresolved obligation. -/
theorem normative_exclusion_then_factual_classification (P : Purpose model) (E : ReferenceEvidence P) (actualChoice : Action)
    (governs : Governs P (resultOf actualChoice))
    (violates : ¬ (readPurpose E.registry ()).condition
      (resultOf actualChoice) (resultOf .six)) :
    actualChoice ≠ .six ∧
    TargetHistory.Impossible (ProspectiveChoice.actualHistory actualChoice) .six := by
  have excluded := fixed_purpose_self_inference P E actualChoice governs violates
  exact ⟨excluded, ProspectiveChoice.unselected_path_is_factually_impossible actualChoice .six excluded⟩

/-- Author-approved terminal rule removes the weak necessary-condition
surrogate. The two TARGET facts remain explicit obligations, not axioms. -/
theorem terminal_goal_excludes_six (P : Purpose model) (E : ReferenceEvidence P)
    (actualChoice : Action) (governs : Governs P (resultOf actualChoice))
    (rule : TerminalDecision.Rule P (resultOf actualChoice))
    (nine_achieves : (readPurpose E.registry ()).target (resultOf .nine))
    (six_fails : ¬ (readPurpose E.registry ()).target (resultOf .six)) : actualChoice ≠ .six := by
  have same := (same_purpose_read_before_either_conditional P E).1
  rw [same] at nine_achieves six_fails
  have reachable : TerminalDecision.Achievable P (resultOf actualChoice) := by
    refine ⟨.nine, ?_, nine_achieves⟩
    change Stage.execute ≠ Stage.reference
    decide
  have excluded := TerminalDecision.known_failure_is_not_selected P _ rule governs reachable .six six_fails
  intro h
  exact excluded ⟨rfl, congrArg some h⟩

theorem terminal_goal_determines_actual_choice (P : Purpose model) (E : ReferenceEvidence P)
    (actualChoice : Action) (governs : Governs P (resultOf actualChoice))
    (rule : TerminalDecision.Rule P (resultOf actualChoice))
    (nine_achieves : (readPurpose E.registry ()).target (resultOf .nine))
    (six_fails : ¬ (readPurpose E.registry ()).target (resultOf .six)) :
    actualChoice = .nine ∧
    TargetHistory.Impossible (ProspectiveChoice.actualHistory actualChoice) .six := by
  have excluded := terminal_goal_excludes_six P E actualChoice governs rule nine_achieves six_fails
  refine ⟨?_, ProspectiveChoice.unselected_path_is_factually_impossible actualChoice .six excluded⟩
  cases actualChoice with
  | nine => rfl
  | six => exact False.elim (excluded rfl)

end ATI.Reconstruction.NineSixCognition
