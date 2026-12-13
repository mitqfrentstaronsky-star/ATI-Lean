/-! Actual representation tokens and their referents. -/
namespace ATI.Reconstruction.ModelToken

structure Token (Agent Referent Index : Type) where
  owner : Agent
  formedAt : Index
  referent : Referent
  realized : Prop
  nontrivial : Prop

def Models (t : Token Agent Referent Index) : Prop :=
  t.realized ∧ t.nontrivial

theorem models_realized {Agent Referent Index : Type}
    (t : Token Agent Referent Index) (h : Models t) : t.realized := h.1

theorem models_nontrivial {Agent Referent Index : Type}
    (t : Token Agent Referent Index) (h : Models t) : t.nontrivial := h.2

end ATI.Reconstruction.ModelToken
