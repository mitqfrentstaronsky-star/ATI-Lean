import ATI.Reconstruction.HistoricalFrontier

/-! Object-level prediction cannot remain outside the realized frontier. -/
namespace ATI.Reconstruction.FrontierNonAnticipation

structure Frame (Agent Referent : Type) where
  frontier : HistoricalFrontier.Frame Agent Referent
  objectLevelDisc : Agent → Nat → Nat → Prop
  modeled : ∀ agent t k, objectLevelDisc agent t k →
    PredictionCut.ModeledCut frontier.prediction agent t k

theorem object_disc_le_frontier {Agent Referent : Type}
    (F : Frame Agent Referent) (agent : Agent) (t k : Nat)
    (h : F.objectLevelDisc agent t k) :
    k ≤ HistoricalFrontier.HistoricalFrontier F.frontier agent t :=
  HistoricalFrontier.modeled_cut_le_frontier F.frontier agent t k
    (F.modeled agent t k h)

theorem cannot_be_outside_frontier {Agent Referent : Type}
    (F : Frame Agent Referent) (agent : Agent) (t k : Nat)
    (hdisc : F.objectLevelDisc agent t k) (houtside :
      HistoricalFrontier.HistoricalFrontier F.frontier agent t < k) : False := by
  exact (Nat.not_lt_of_ge (object_disc_le_frontier F agent t k hdisc)) houtside

end ATI.Reconstruction.FrontierNonAnticipation
