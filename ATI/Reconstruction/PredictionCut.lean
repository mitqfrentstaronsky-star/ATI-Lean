import ATI.Reconstruction.ModelToken

/-! A realized token can support a concrete future modeling cut. -/
namespace ATI.Reconstruction.PredictionCut

structure Frame (Agent Referent : Type) where
  tokens : Agent → Nat → List (ModelToken.Token Agent Referent Nat)
  supports : Referent → Nat → Prop

def ModeledCut (F : Frame Agent Referent) (agent : Agent) (t k : Nat) : Prop :=
  ∃ token : ModelToken.Token Agent Referent Nat,
    token ∈ F.tokens agent t ∧ ModelToken.Models token ∧
    token.owner = agent ∧ token.formedAt = t ∧ F.supports token.referent k

theorem modeled_cut_has_token {Agent Referent : Type}
    (F : Frame Agent Referent) (agent : Agent) (t k : Nat)
    (h : ModeledCut F agent t k) :
    ∃ token : ModelToken.Token Agent Referent Nat,
      token ∈ F.tokens agent t ∧ ModelToken.Models token ∧
      token.owner = agent ∧ token.formedAt = t ∧ F.supports token.referent k := h

end ATI.Reconstruction.PredictionCut
