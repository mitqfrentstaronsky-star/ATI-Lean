import ATI.Reconstruction.PurposeT19

namespace ATI.Reconstruction.BeliefReasoning

universe u
inductive Formula (Atom : Type u) where
  | atom : Atom → Formula Atom
  | bottom : Formula Atom
  | conj : Formula Atom → Formula Atom → Formula Atom
  | implies : Formula Atom → Formula Atom → Formula Atom

def Holds {Atom : Type u} (valuation : Atom → Prop) : Formula Atom → Prop
  | .atom a => valuation a
  | .bottom => False
  | .conj p q => Holds valuation p ∧ Holds valuation q
  | .implies p q => Holds valuation p → Holds valuation q

/-- A finite proof from explicitly recorded premises. Premises may be false.
These rules do not assert that a subject performs all available deductions. -/
inductive Derives {Atom : Type u} (premises : List (Formula Atom)) : Formula Atom → Prop where
  | premise {p} : p ∈ premises → Derives premises p
  | pair {p q} : Derives premises p → Derives premises q → Derives premises (.conj p q)
  | left {p q} : Derives premises (.conj p q) → Derives premises p
  | right {p q} : Derives premises (.conj p q) → Derives premises q
  | apply {p q} : Derives premises (.implies p q) → Derives premises p → Derives premises q

theorem inference_preserves_truth {Atom : Type u} {premises : List (Formula Atom)}
    {conclusion : Formula Atom} (proof : Derives premises conclusion)
    (valuation : Atom → Prop) (premises_true : ∀ p, p ∈ premises → Holds valuation p) :
    Holds valuation conclusion := by
  induction proof with
  | premise member => exact premises_true _ member
  | pair _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | left _ ih => exact ih.1
  | right _ ih => exact ih.2
  | apply _ _ ihpq ihp => exact ihpq ihp

structure Beliefs (Atom : Type u) where
  contents : List (Formula Atom)

/-- Recording a reasoning step requires its derivation. It does not require
or imply that all beliefs are true. -/
structure ReasoningStep {Atom : Type u} (B : Beliefs Atom) where
  conclusion : Formula Atom
  proof : Derives B.contents conclusion

def incorporate {Atom : Type u} {B : Beliefs Atom} (step : ReasoningStep B) : Beliefs Atom :=
  ⟨step.conclusion :: B.contents⟩

theorem recorded_inference_is_a_belief {Atom : Type u} {B : Beliefs Atom}
    (step : ReasoningStep B) : step.conclusion ∈ (incorporate step).contents :=
  List.mem_cons_self

theorem true_beliefs_remain_true_after_inference {Atom : Type u}
    {B : Beliefs Atom} (step : ReasoningStep B) (valuation : Atom → Prop)
    (correct : ∀ p, p ∈ B.contents → Holds valuation p) :
    ∀ p, p ∈ (incorporate step).contents → Holds valuation p := by
  intro p member
  rcases List.mem_cons.mp member with same | old
  · subst p
    exact inference_preserves_truth step.proof valuation correct
  · exact correct p old

theorem false_belief_is_representable :
    ∃ B : Beliefs Unit, Formula.atom () ∈ B.contents ∧
      ¬ Holds (fun _ : Unit => False) (Formula.atom ()) :=
  ⟨⟨[.atom ()]⟩, List.mem_cons_self, fun h => h⟩

/-- The atom refers directly to the SAME purpose prerequisite, not a new
predicate assumed equivalent to it. The negative conclusion must be derived. -/
theorem derived_prerequisite_violation_excludes_selection
    {State Token Outcome : Type} {M : PurposeStructure.Model State Token Outcome}
    (P : PurposeStructure.Purpose M) (state : State) (token : Token)
    (B : Beliefs Unit)
    (proof : Derives B.contents (.implies (.atom ()) .bottom))
    (evidence : ∀ p, p ∈ B.contents →
      Holds (fun _ : Unit => P.condition state (M.predicts state token)) p)
    (governs : PurposeStructure.Governs P state) : ¬ M.selected state token := by
  have violates : ¬ P.condition state (M.predicts state token) :=
    inference_preserves_truth proof
      (fun _ : Unit => P.condition state (M.predicts state token)) evidence
  exact PurposeStructure.cannot_select_destroying_token P state governs token violates

end ATI.Reconstruction.BeliefReasoning
