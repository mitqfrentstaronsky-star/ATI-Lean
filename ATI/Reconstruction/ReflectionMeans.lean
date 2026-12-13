import ATI.Reconstruction.ProspectivePStar
import ATI.Reconstruction.HistoricalFrontier

/-! Reflection means and their frontier effects. -/
namespace ATI.Reconstruction.ReflectionMeans

structure Means (Agent Action : Type) where
  selected : Agent → Action
  extendsTo : Action → Nat

def Success {Agent Action : Type} (M : Means Agent Action) (action : Action)
    (frontier : Nat) : Prop :=
  frontier ≤ M.extendsTo action

def ModelsFutureCut {Agent Action : Type} (M : Means Agent Action)
    (action : Action) (cut : Nat) : Prop :=
  cut ≤ M.extendsTo action

theorem success_extends_frontier {Agent Action : Type}
    (M : Means Agent Action) (action : Action) (frontier : Nat)
    (h : Success M action frontier) : frontier ≤ M.extendsTo action := h

theorem success_models_future_cut {Agent Action : Type}
    (M : Means Agent Action) (action : Action) (cut : Nat)
    (h : Success M action cut) : ModelsFutureCut M action cut := h

/- An actual execution records the token that was physically formed.  The
   success predicate alone deliberately does not provide this witness. -/
structure ActualExecution (Agent Action Referent : Type) where
  means : Means Agent Action
  prediction : PredictionCut.Frame Agent Referent
  agent : Agent
  action : Action
  cut : Nat
  executedAt : Nat
  success : Success means action cut
  token : ModelToken.Token Agent Referent Nat
  token_mem : token ∈ prediction.tokens agent executedAt
  token_models : ModelToken.Models token
  token_owner : token.owner = agent
  token_time : token.formedAt = executedAt
  token_supports : prediction.supports token.referent cut

def actualModeledCut {Agent Action Referent : Type}
    (E : ActualExecution Agent Action Referent) :
    PredictionCut.ModeledCut E.prediction E.agent E.executedAt E.cut :=
  ⟨E.token, E.token_mem, E.token_models, E.token_owner,
    E.token_time, E.token_supports⟩

theorem actual_execution_reaches_frontier
    {Agent Action Referent : Type}
    (F : HistoricalFrontier.Frame Agent Referent)
    (E : ActualExecution Agent Action Referent)
    (same : E.prediction = F.prediction) :
    E.cut ≤ HistoricalFrontier.HistoricalFrontier F E.agent E.executedAt := by
  have hmode : PredictionCut.ModeledCut F.prediction E.agent E.executedAt E.cut := by
    simpa [same] using actualModeledCut E
  exact HistoricalFrontier.modeled_cut_le_frontier F E.agent E.executedAt E.cut hmode

theorem actual_execution_reaches_direct_frontier
    {Agent Action Referent : Type}
    (F : HistoricalFrontier.Frame Agent Referent)
    (E : ActualExecution Agent Action Referent)
    (same : E.prediction = F.prediction) :
    E.cut ≤ HistoricalFrontier.DirectFrontier F E.agent E.executedAt := by
  have hmode : PredictionCut.ModeledCut F.prediction E.agent E.executedAt E.cut := by
    simpa [same] using actualModeledCut E
  exact HistoricalFrontier.modeled_cut_le_direct_frontier F E.agent E.executedAt E.cut hmode

end ATI.Reconstruction.ReflectionMeans
