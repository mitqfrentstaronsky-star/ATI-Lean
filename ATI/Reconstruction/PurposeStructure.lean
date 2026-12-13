import ATI.Reconstruction.Normative

/-! The D7(a) prerequisite-preservation projection of autonomous purposes.
Tokens are internal representations present in an actual system state. Outcome
is their semantic content domain, not a collection of physically real worlds.
This interface specifies functional constraints; it is not a physical coupling-
graph realization or an implementation of the revised D7 strict target-order
constraint, delegated dominance, or probabilistic ranking. It adds no ordering
on outcomes and no optimality principle. Full decision-point dominance is
modeled separately by `D7Action.PurposeDominance`.
-/
namespace ATI.Reconstruction.PurposeStructure
universe s t o i r

structure Model (State : Type s) (Token : Type t) (Outcome : Type o) where
  present : State → Token → Prop
  predicts : State → Token → Outcome
  selected : State → Token → Prop
  selected_present : ∀ x token, selected x token → present x token

/-- Target and its prerequisite-preservation projection are kept together.
`condition x` represents D7(a)'s C(s_target), evaluated at decision state x.
`necessary` expresses target presupposition, NOT L-NS constitutive history.
The condition is necessary, not asserted sufficient, for target realization.
The relation evaluates actual internal tokens by preservation of that condition.
-/
structure Purpose {State : Type s} {Token : Type t} {Outcome : Type o}
    (M : Model State Token Outcome) where
  target : Outcome → Prop
  condition : State → Outcome → Prop
  necessary : ∀ x outcome, target outcome → condition x outcome
  directs : State → Token → Prop
  evaluation : ∀ x token, M.present x token →
    (directs x token ↔ condition x (M.predicts x token))

variable {State : Type s} {Token : Type t} {Outcome : Type o}
variable {M : Model State Token Outcome}

def Governs (P : Purpose M) (x : State) : Prop :=
  ∀ token, M.selected x token → P.directs x token

/-- Scope audit: the current evaluation equivalence makes this interface
extensionally a condition-preservation constraint. It does not by itself
encode causal participation of the purpose in the selection procedure. -/
theorem governance_iff_selected_preserve_condition (P : Purpose M) (x : State) :
    Governs P x ↔
      ∀ token, M.selected x token → P.condition x (M.predicts x token) := by
  constructor
  · intro governs token selected
    exact (P.evaluation x token (M.selected_present x token selected)).mp
      (governs token selected)
  · intro preserves token selected
    exact (P.evaluation x token (M.selected_present x token selected)).mpr
      (preserves token selected)

/-- Historical realization is a projection of a purpose, not its identity. -/
def Recorded {Index : Type i} (P : Purpose M) (actual : Index → Outcome) :
    Normative.Claim Index := fun time => P.target (actual time)

/-- Re-expression preserves target meaning and direction on the system's
present representations. Equality along an actual history alone is insufficient.
-/
structure Equivalent (P Q : Purpose M) : Prop where
  target : ∀ outcome, P.target outcome ↔ Q.target outcome
  direction : ∀ x token, M.present x token → (P.directs x token ↔ Q.directs x token)

theorem equivalent_preserves_governance (P Q : Purpose M) (same : Equivalent P Q)
    (x : State) : Governs P x ↔ Governs Q x := by
  constructor
  · intro governs token selected
    exact (same.direction x token (M.selected_present x token selected)).mp (governs token selected)
  · intro governs token selected
    exact (same.direction x token (M.selected_present x token selected)).mpr (governs token selected)

theorem equivalent_preserves_record {Index : Type i} (P Q : Purpose M)
    (same : Equivalent P Q) (actual : Index → Outcome) :
    Normative.Equivalent (Recorded P actual) (Recorded Q actual) := fun _ => same.target _

theorem selected_preserves_condition (P : Purpose M) (x : State) (governs : Governs P x)
    (token : Token) (selected : M.selected x token) : P.condition x (M.predicts x token) :=
  (P.evaluation x token (M.selected_present x token selected)).mp (governs token selected)

theorem cannot_select_destroying_token (P : Purpose M) (x : State)
    (governs : Governs P x) (token : Token)
    (destroys : ¬ P.condition x (M.predicts x token)) : ¬ M.selected x token :=
  fun selected => destroys (selected_preserves_condition P x governs token selected)

/-- Equivalent target wording transports the EXISTING direction relation.
No new numeric evaluator is inferred from equality of target predicates. -/
def reexpress (P : Purpose M) (target : Outcome → Prop)
    (same : ∀ outcome, P.target outcome ↔ target outcome) : Purpose M where
  target := target
  condition := P.condition
  necessary := fun x outcome achieved => P.necessary x outcome ((same outcome).mpr achieved)
  directs := P.directs
  evaluation := P.evaluation

theorem reexpress_equivalent (P : Purpose M) (target : Outcome → Prop)
    (same : ∀ outcome, P.target outcome ↔ target outcome) :
    Equivalent P (reexpress P target same) := ⟨same, fun _ _ _ => Iff.rfl⟩

/-- Joint purpose keeps each constituent's action constraint as well as target.
This does not assert that the combined constraints have a feasible selection. -/
def joint (P Q : Purpose M) : Purpose M where
  target := fun outcome => P.target outcome ∧ Q.target outcome
  condition := fun x outcome => P.condition x outcome ∧ Q.condition x outcome
  necessary := fun x outcome h => ⟨P.necessary x outcome h.1, Q.necessary x outcome h.2⟩
  directs := fun x token => P.directs x token ∧ Q.directs x token
  evaluation := by
    intro x token present
    exact and_congr (P.evaluation x token present) (Q.evaluation x token present)

theorem joint_governance (P Q : Purpose M) (x : State) :
    Governs (joint P Q) x ↔ Governs P x ∧ Governs Q x := by
  constructor
  · intro h
    exact ⟨fun token selected => (h token selected).1, fun token selected => (h token selected).2⟩
  · intro h token selected
    exact ⟨h.1 token selected, h.2 token selected⟩

def family {Root : Type r} (purposes : Root → Purpose M) : Purpose M where
  target := fun outcome => ∀ root, (purposes root).target outcome
  condition := fun x outcome => ∀ root, (purposes root).condition x outcome
  necessary := fun x outcome h root => (purposes root).necessary x outcome (h root)
  directs := fun x token => ∀ root, (purposes root).directs x token
  evaluation := by
    intro x token present
    constructor
    · intro h root
      exact ((purposes root).evaluation x token present).mp (h root)
    · intro h root
      exact ((purposes root).evaluation x token present).mpr (h root)

theorem family_governance {Root : Type r} (purposes : Root → Purpose M) (x : State) :
    Governs (family purposes) x ↔ ∀ root, Governs (purposes root) x := by
  constructor
  · intro h root token selected
    exact h token selected root
  · intro h token selected root
    exact h root token selected

end ATI.Reconstruction.PurposeStructure
