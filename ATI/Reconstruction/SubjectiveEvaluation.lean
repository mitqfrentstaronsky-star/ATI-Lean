/-! Numerical scaffold for finite subjective evaluation, not a full Paper II
system class. `System` alone imposes no O4/O5/O6 or prediction correctness.
`subjectiveValue` is an Xcogn-weighted score, not automatically current D24's Qprior.
It does not itself implement the revised D26 or T19-FP-Prior rule. -/
namespace ATI.Reconstruction.SubjectiveEvaluation

structure SubjectivePurpose (State : Type) where
  target : State → Prop

structure DecisionProbability (Scenario : Type) where
  cases : List Scenario
  weight : Scenario → Nat
  weight_nonnegative : ∀ s, 0 ≤ weight s

structure ActionProjection (Action Scenario : Type) where
  predictedAmount : Action → Scenario → Nat
  cognizability : Action → Scenario → Nat

/- Xcogn is epistemic.  Certification is stronger than mere nonzero support;
the approved semantic direction is that sufficient certification yields 1. -/
structure CognitiveCertification (Action Scenario : Type) where
  certified : Action → Scenario → Prop
  cognizability : Action → Scenario → Nat
  certified_implies_one : ∀ a s, certified a s → cognizability a s = 1

structure System (Action Scenario : Type) where
  purpose : SubjectivePurpose (Action × Scenario)
  probability : DecisionProbability Scenario
  projection : ActionProjection Action Scenario

def CertifiedXcogn (C : CognitiveCertification Action Scenario)
    (a : Action) (s : Scenario) : Prop := C.certified a s

theorem certified_xcogn_is_one {Action Scenario : Type}
    (C : CognitiveCertification Action Scenario)
    {a : Action} {s : Scenario} (h : CertifiedXcogn C a s) :
    C.cognizability a s = 1 :=
  C.certified_implies_one a s h

/- The weights need not sum to one.  This is the finite-measure form of
expectation; normalization is optional and does not affect common-denominator
comparisons. -/
def expectation {Action Scenario : Type} (S : System Action Scenario)
    (f : Scenario → Nat) : Nat :=
  (S.probability.cases.map (fun s => S.probability.weight s * f s)).sum

def subjectiveValue {Action Scenario : Type} (S : System Action Scenario) (a : Action) : Nat :=
  expectation S (fun s =>
    S.projection.cognizability a s * S.projection.predictedAmount a s)

def PointwiseOrder {Action Scenario : Type}
    (S : System Action Scenario) (a b : Action) : Prop :=
  ∀ s, S.projection.cognizability a s * S.projection.predictedAmount a s ≤
    S.projection.cognizability b s * S.projection.predictedAmount b s

theorem weighted_term_mono {Action Scenario : Type}
    (S : System Action Scenario) {a b : Action}
    (s : Scenario) (h : PointwiseOrder S a b) :
    S.probability.weight s *
        (S.projection.cognizability a s * S.projection.predictedAmount a s) ≤
      S.probability.weight s *
        (S.projection.cognizability b s * S.projection.predictedAmount b s) := by
  exact Nat.mul_le_mul_left _ (h s)

theorem subjectiveValue_mono {Action Scenario : Type}
    (S : System Action Scenario) {a b : Action}
    (h : PointwiseOrder S a b) : subjectiveValue S a ≤ subjectiveValue S b := by
  unfold subjectiveValue expectation
  induction S.probability.cases with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (weighted_term_mono S s h) (ih)

theorem expectation_mono {Action Scenario : Type}
    (S : System Action Scenario) {f g : Scenario → Nat}
    (h : ∀ s, f s ≤ g s) : expectation S f ≤ expectation S g := by
  unfold expectation
  induction S.probability.cases with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (h s)) (ih)

theorem common_scale_preserves_order {Action : Type}
    (value : Action → Nat) (scale : Nat) {a b : Action}
    (h : value a ≤ value b) : scale * value a ≤ scale * value b :=
  Nat.mul_le_mul_left scale h

/- Exact calibration is a conditional numerical interface, not T19 provenance.
The former `subjective_target_eq` identified success with positive amount;
that ungrounded field has been removed. -/
structure PredictionCalibration {Action Scenario : Type}
    (S : System Action Scenario) (projectedAmount : Action → Scenario → Nat) : Prop where
  projected_amount_eq : ∀ (a : Action) (s : Scenario),
    S.projection.predictedAmount a s = projectedAmount a s

theorem calibrated_amount_order_implies_score_order
    {Action Scenario : Type} (S : System Action Scenario)
    (projectedAmount : Action → Scenario → Nat)
    (calibration : PredictionCalibration S projectedAmount)
    {a b : Action}
    (h : ∀ s,
      S.projection.cognizability a s * projectedAmount a s ≤
        S.projection.cognizability b s * projectedAmount b s) :
    subjectiveValue S a ≤ subjectiveValue S b := by
  apply subjectiveValue_mono S
  intro s
  rw [calibration.projected_amount_eq a s, calibration.projected_amount_eq b s]
  exact h s

def Argmax {Action : Type} (value : Action → Nat) (a : Action) : Prop :=
  ∀ b, value b ≤ value a

theorem selected_by_subjectiveValue_is_argmax {Action : Type}
    (value : Action → Nat) (a : Action)
    (selected : ∀ b, value b ≤ value a) : Argmax value a :=
  selected

end ATI.Reconstruction.SubjectiveEvaluation
