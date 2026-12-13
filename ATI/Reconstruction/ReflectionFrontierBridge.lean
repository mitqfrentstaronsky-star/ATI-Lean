import ATI.Reconstruction.ReflectionMeans
import ATI.Reconstruction.PStarFrontierEndpoint

/-! Actual successful reflection extends the factual P* endpoint only when it
   occurs inside the actual P*-bearing history. -/
namespace ATI.Reconstruction.ReflectionFrontierBridge

theorem executed_reflection_le_pstar_endpoint
    {Agent Action Referent : Type}
    (P : PStarFrontierEndpoint.Frame Agent Referent)
    (E : ATI.Reconstruction.ReflectionMeans.ActualExecution Agent Action Referent)
    (same : E.prediction = P.frontier.prediction)
    (inPStar : E.executedAt ∈ P.pstarTimes E.agent) :
    E.cut ≤ PStarFrontierEndpoint.PStarEndpoint P E.agent := by
  calc
    E.cut ≤ HistoricalFrontier.HistoricalFrontier P.frontier E.agent E.executedAt :=
      ATI.Reconstruction.ReflectionMeans.actual_execution_reaches_frontier P.frontier E same
    _ ≤ PStarFrontierEndpoint.maxFrontierOf P.frontier E.agent (P.pstarTimes E.agent) :=
      PStarFrontierEndpoint.frontier_at_pstar_time_le_finite_max
        P.frontier E.agent (P.pstarTimes E.agent) E.executedAt inPStar
    _ = PStarFrontierEndpoint.PStarEndpoint P E.agent :=
      (P.endpoint_bridge E.agent).symm

theorem pstar_reflective_inclusion
    {Agent Action Referent : Type}
    (P : PStarFrontierEndpoint.Frame Agent Referent)
    (E : ATI.Reconstruction.ReflectionMeans.ActualExecution Agent Action Referent)
    (same : E.prediction = P.frontier.prediction)
    (inPStar : E.executedAt ∈ P.pstarTimes E.agent) :
    E.cut ≤ PStarFrontierEndpoint.PStarEndpoint P E.agent :=
  executed_reflection_le_pstar_endpoint P E same inPStar


end ATI.Reconstruction.ReflectionFrontierBridge
