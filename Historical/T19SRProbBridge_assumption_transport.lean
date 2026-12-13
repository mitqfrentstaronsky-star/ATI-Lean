import ATI.Reconstruction.SRProbSystem
import ATI.Reconstruction.FaithfulPursuit
import ATI.Reconstruction.MinimalArgmax

/-! ARCHIVED: these conditional transports do not derive the T19/SR-prob bridge.
`factual_amount` assumes exact numerical agreement and `amount_upper` assumes
maximality. They are not consequences of reference to one actual history.
Preserved as a historical snapshot, outside the default import and audit scan. -/
namespace ATI.Reconstruction.T19SRProbBridge

open SRProbSystem

variable {Action Scenario : Type}

/- A candidate's predicted amount is calibrated against one fixed factual
amount function.  This is the semantic same-quantity statement. -/
structure ProjectionCalibration
    (S : System Action Scenario) (t19Amount : Action → Scenario → Nat) where
  predicted_eq : ∀ a s, S.projection.predictedAmount a s = t19Amount a s

def t19Value {Action Scenario : Type}
    (S : System Action Scenario) (t19Amount : Action → Scenario → Nat)
    (a : Action) : Nat :=
  expectation S (fun s => S.projection.cognizability a s * t19Amount a s)

theorem srprob_value_eq_t19_value
    (S : System Action Scenario) (t19Amount : Action → Scenario → Nat)
    (C : ProjectionCalibration S t19Amount) (a : Action) :
    srValue S a = t19Value S t19Amount a := by
  unfold srValue t19Value
  congr 2
  funext s
  rw [C.predicted_eq]

structure SemanticRepresentation (S : System Action Scenario) where
  factAmount : Action → Nat
  /-- The factual purpose amount is the weighted amount in the one fact domain. -/
  factual_amount : ∀ a, factAmount a = srValue S a

theorem srprob_represents_fact_amount
    (S : System Action Scenario) (R : SemanticRepresentation S)
    (a : Action) :
    srValue S a = R.factAmount a := by
  exact (R.factual_amount a).symm

theorem t19_order_reflected_by_srprob
    (S : System Action Scenario) (R : SemanticRepresentation S)
    {a b : Action}
    (fact_order : R.factAmount a ≤ R.factAmount b) :
    srValue S a ≤ srValue S b := by
  calc
    srValue S a = R.factAmount a := (R.factual_amount a).symm
    _ ≤ R.factAmount b := fact_order
    _ = srValue S b := R.factual_amount b

structure ActionNorm (S : System Action Scenario)
    (R : SemanticRepresentation S) where
  t19Target : Action → Prop
  /-- The T19 target supplies the factual upper bound over represented actions. -/
  amount_upper : ∀ a, t19Target a → ∀ b, R.factAmount b ≤ R.factAmount a

theorem t19_target_is_srprob_maximal
    (S : System Action Scenario) (R : SemanticRepresentation S)
    (N : ActionNorm S R) (a : Action)
    (target : N.t19Target a) :
    ∀ b, srValue S b ≤ srValue S a := by
  intro b
  calc
    srValue S b = R.factAmount b := (R.factual_amount b).symm
    _ ≤ R.factAmount a := N.amount_upper a target b
    _ = srValue S a := R.factual_amount a

/- Faithfulness does not itself imply the missing amount/order bridge. -/
theorem faithful_pursuit_does_not_supply_order
    : ∃ (P : FaithfulPursuit.Pursuit Unit Bool),
        FaithfulPursuit.FaithfulDuring P (fun _ => True) ∧
        ¬ SRProbSystem.Argmax P.information.factAmount false := by
  exact ⟨FaithfulPursuit.Boundary.pursuit,
    FaithfulPursuit.Boundary.faithful_and_fully_correct.1,
    FaithfulPursuit.Boundary.faithful_correct_target_compatible_choice_need_not_maximize.2.2⟩

/- The factual T19 content is kept separate from its numerical consequence. -/
structure T19CompletionBridge (Outcome : Type) where
  target : Outcome → Prop
  complete : Outcome → Prop
  amount : Outcome → Nat
  complete_exists : ∃ r, complete r ∧ target r
  target_iff_complete : ∀ r, target r ↔ complete r
  complete_amount_equal : ∀ r s, complete r → complete s → amount r = amount s
  incomplete_lower : ∀ r s, ¬ complete r → complete s → amount r < amount s

theorem t19_target_iff_argmax
    {Outcome : Type} (B : T19CompletionBridge Outcome) (r : Outcome)
    (present : True) :
    B.target r ↔ MinimalArgmax.Maximal (fun x => True) B.amount r := by
  let C : MinimalArgmax.Conditions (fun _ : Outcome => True) B.target B.amount :=
    { complete_exists := by
        obtain ⟨x, hc, ht⟩ := B.complete_exists
        exact ⟨x, trivial, ht⟩
      complete_equal := by
        intro left right _ _ hl hr
        exact B.complete_amount_equal left right
          ((B.target_iff_complete left).mp hl)
          ((B.target_iff_complete right).mp hr)
      incomplete_lower := by
        intro unfinished complete _ _ hu hc
        exact B.incomplete_lower unfinished complete
          (fun h => hu ((B.target_iff_complete unfinished).mpr h))
          ((B.target_iff_complete complete).mp hc) }
  exact MinimalArgmax.target_iff_maximal C r trivial

end ATI.Reconstruction.T19SRProbBridge
