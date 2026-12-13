import ATI.Reconstruction.PStarFrontierEndpoint

/-! Fact-level P* quantity over the frontier-defined window. -/
namespace ATI.Reconstruction.PStarFactQuantity

structure Frame (Agent Referent Amount : Type) where
  endpoint : PStarFrontierEndpoint.Frame Agent Referent
  generation : Agent → Nat
  windowAmount : Agent → Nat → Nat → Amount

def FactQuantity (F : Frame Agent Referent Amount) (agent : Agent) : Amount :=
  F.windowAmount agent (F.generation agent)
    (PStarFrontierEndpoint.PStarEndpoint F.endpoint agent)

/-! Membership in the factual P* quantity window.  This is an index-level
    predicate only; it does not assert that an event contributes any amount. -/
def InPStarWindow (F : Frame Agent Referent Amount) (agent : Agent) (t : Nat) : Prop :=
  F.generation agent ≤ t ∧
    t ≤ PStarFrontierEndpoint.PStarEndpoint F.endpoint agent

theorem in_pstar_window_of_bounds
    {Agent Referent Amount : Type} (F : Frame Agent Referent Amount)
    (agent : Agent) (t : Nat)
    (hgen : F.generation agent ≤ t)
    (hend : t ≤ PStarFrontierEndpoint.PStarEndpoint F.endpoint agent) :
    InPStarWindow F agent t :=
  ⟨hgen, hend⟩

structure FiniteFrame (Agent Referent Amount : Type) where
  endpoint : PStarFrontierEndpoint.FiniteFrame Agent Referent
  generation : Agent → Nat
  windowAmount : Agent → Nat → Nat → Amount

def FiniteFrame.toFrame {Agent Referent Amount : Type}
    (F : FiniteFrame Agent Referent Amount) : Frame Agent Referent Amount where
  endpoint := F.endpoint.toFrame
  generation := F.generation
  windowAmount := F.windowAmount

theorem finite_fact_quantity_eq_max_frontier
    {Agent Referent Amount : Type} (F : FiniteFrame Agent Referent Amount) (agent : Agent) :
    FactQuantity F.toFrame agent =
      F.windowAmount agent (F.generation agent)
        (PStarFrontierEndpoint.maxFrontierOf F.endpoint.record.toFrame agent
          (F.endpoint.pstarTimes agent)) := rfl

theorem fact_quantity_uses_pstar_endpoint {Agent Referent Amount : Type}
    (F : Frame Agent Referent Amount) (agent : Agent) :
    FactQuantity F agent = F.windowAmount agent (F.generation agent)
      (PStarFrontierEndpoint.PStarEndpoint F.endpoint agent) := rfl

end ATI.Reconstruction.PStarFactQuantity
