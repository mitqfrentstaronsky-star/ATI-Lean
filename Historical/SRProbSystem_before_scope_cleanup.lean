/-! SR-prob: a rational system using finite probability weights to pursue a
subjectively represented P*. Scenarios are information cases in one fact domain. -/
namespace ATI.Reconstruction.SRProbSystem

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

def srValue {Action Scenario : Type} (S : System Action Scenario) (a : Action) : Nat :=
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

theorem srValue_mono {Action Scenario : Type}
    (S : System Action Scenario) {a b : Action}
    (h : PointwiseOrder S a b) : srValue S a ≤ srValue S b := by
  unfold srValue expectation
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

theorem common_scale_preserves_argmax {Action : Type}
    (value : Action → Nat) (scale : Nat) {a b : Action}
    (h : value a ≤ value b) : scale * value a ≤ scale * value b :=
  Nat.mul_le_mul_left scale h

structure SingleFactDomain (Fact : Type) where
  fact : Fact
  projection : Fact → Action → Scenario → Nat

structure T19Correspondence {Action Scenario Fact : Type}
    (S : System Action Scenario) (U : SingleFactDomain Fact) where
  projected_amount_eq : ∀ (a : Action) (s : Scenario),
    S.projection.predictedAmount a s = U.projection U.fact a s
  subjective_target_eq : ∀ (a : Action) (s : Scenario),
    S.purpose.target (a, s) ↔
      U.projection U.fact a s > 0

theorem t19_amount_order_implies_sr_order
    {Action Scenario Fact : Type} (S : System Action Scenario)
    (U : SingleFactDomain Fact) (_C : T19Correspondence S U)
    {a b : Action}
    (h : ∀ s,
      S.projection.cognizability a s * U.projection U.fact a s ≤
        S.projection.cognizability b s * U.projection U.fact b s) :
    srValue S a ≤ srValue S b := by
  apply srValue_mono S
  intro s
  rw [_C.projected_amount_eq a s, _C.projected_amount_eq b s]
  exact h s

def Argmax {Action : Type} (value : Action → Nat) (a : Action) : Prop :=
  ∀ b, value b ≤ value a

theorem selected_by_srValue_is_argmax {Action : Type}
    (value : Action → Nat) (a : Action)
    (selected : ∀ b, value b ≤ value a) : Argmax value a :=
  selected

end ATI.Reconstruction.SRProbSystem

