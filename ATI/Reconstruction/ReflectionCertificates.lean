import ATI.Reconstruction.FrontierNonAnticipation
import ATI.Reconstruction.ReflectionMeans

/-! Frontier-safe certificates are kept separate from object-level forecasts. -/
namespace ATI.Reconstruction.ReflectionCertificates

structure Certificate (Agent : Type) where
  safe : Agent → Nat → Prop
  doesNotDiscern : Agent → Nat → Nat → Prop

def FrontierSafe (C : Certificate Agent) (agent : Agent) (t k : Nat) : Prop :=
  C.safe agent t ∧ C.doesNotDiscern agent t k

theorem safe_certificate_has_no_object_discernment {Agent : Type}
    (C : Certificate Agent) (agent : Agent) (t k : Nat)
    (h : FrontierSafe C agent t k) : C.doesNotDiscern agent t k := h.2

end ATI.Reconstruction.ReflectionCertificates
