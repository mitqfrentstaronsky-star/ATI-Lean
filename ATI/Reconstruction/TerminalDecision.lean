import ATI.Reconstruction.PurposeStructure

/-! Author-confirmed D7 terminal rule (2026-09-28): for a fully known,
irreversible terminal decision, if a represented means achieves the SAME held
goal, a known goal-failing means cannot be selected under its effective dominance.
This is explicit source semantics for that ideal fragment, not a theorem of the
previous necessary-condition-only interface. No order, M, or argmax is assumed.
-/
namespace ATI.Reconstruction.TerminalDecision
open PurposeStructure
universe s t o
variable {State : Type s} {Token : Type t} {Outcome : Type o}
variable {M : Model State Token Outcome}

def Achievable (P : Purpose M) (x : State) : Prop :=
  ∃ token, M.present x token ∧ P.target (M.predicts x token)

/-- Conditional on known correct terminal consequences and irreversible choice.
Those applicability conditions must be verified when instantiating this rule. -/
def Rule (P : Purpose M) (x : State) : Prop :=
  Governs P x → Achievable P x →
    ∀ token, M.selected x token → P.target (M.predicts x token)

theorem known_failure_is_not_selected (P : Purpose M) (x : State)
    (rule : Rule P x) (governs : Governs P x) (reachable : Achievable P x)
    (token : Token) (fails : ¬ P.target (M.predicts x token)) : ¬ M.selected x token :=
  fun selected => fails (rule governs reachable token selected)

/-- Transfer the terminal rule only through a FULL purpose equivalence.
Its action-directing part, not merely common retrospective success, is used. -/
theorem equivalent_preserves_terminal_rule (P Q : Purpose M) (same : Equivalent P Q)
    (x : State) (rule : Rule P x) : Rule Q x := by
  intro governs reachable token selected
  have pg := (equivalent_preserves_governance P Q same x).mpr governs
  obtain ⟨alternative, present, achieves⟩ := reachable
  have pr : Achievable P x := ⟨alternative, present, (same.target _).mpr achieves⟩
  exact (same.target _).mp (rule pg pr token selected)

end ATI.Reconstruction.TerminalDecision
