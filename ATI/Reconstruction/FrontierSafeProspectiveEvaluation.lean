/-!
  Frontier-safe prospective evaluation.

  A certificate may compare ACT and REFLECT using current information, but it
  does not contain an object-level claim about a remote future cut.  This is
  deliberately an interface: no exact expected-M theorem is asserted here.
-/
namespace ATI.Reconstruction.FrontierSafeProspectiveEvaluation

structure Frame (Agent Action : Type) where
  act : Action
  reflect : Action → Prop
  score : Action → Nat
  certified : Action → Prop

def Prefers (F : Frame Agent Action) (a b : Action) : Prop :=
  F.score b < F.score a

structure Safety (Agent Action : Type) where
  frame : Frame Agent Action
  objectLevelDisc : Agent → Nat → Nat → Prop
  certificate_safe : ∀ agent action t k,
    frame.certified action → ¬ objectLevelDisc agent t k

theorem certificate_does_not_create_object_prediction
    {Agent Action : Type} (S : Safety Agent Action)
    (agent : Agent) (action : Action) (t k : Nat)
    (certified : S.frame.certified action) :
    ¬ S.objectLevelDisc agent t k :=
  S.certificate_safe agent action t k certified

theorem strict_certificate_preference
    {Agent Action : Type} (S : Safety Agent Action)
    (reflect : Action) (better : Action)
    (hbetter : S.frame.score better < S.frame.score reflect) :
    Prefers S.frame reflect better :=
  hbetter

end ATI.Reconstruction.FrontierSafeProspectiveEvaluation
