import ATI.Reconstruction.HistoricalFrontier

/-! P* bearing history and its frontier-defined endpoint. -/
namespace ATI.Reconstruction.PStarFrontierEndpoint

def maxFrontierOf {Agent Referent : Type}
    (F : HistoricalFrontier.Frame Agent Referent)
    (agent : Agent) (pstarTimes : List Nat) : Nat :=
  HistoricalFrontier.listMax
    (pstarTimes.map (HistoricalFrontier.HistoricalFrontier F agent))

/-- The direct analogue of `maxFrontierOf`; these two maxima are not
definitionally or generally equal. -/
def maxDirectOf {Agent Referent : Type}
    (F : HistoricalFrontier.Frame Agent Referent)
    (agent : Agent) (pstarTimes : List Nat) : Nat :=
  HistoricalFrontier.listMax
    (pstarTimes.map (HistoricalFrontier.DirectFrontier F agent))

namespace Counterexample

/-- A distant earlier direct front may survive in the historical ratchet at
a later P*-bearing time, even though that earlier time is not in the list. -/
def earlyDirect (t : Nat) : Nat := if t = 0 then 100 else t

theorem historical_max_ne_direct_max_on_later_pstar_time :
    HistoricalFrontier.listMax
        (([1] : List Nat).map (HistoricalFrontier.maxPast earlyDirect)) ≠
      HistoricalFrontier.listMax (([1] : List Nat).map earlyDirect) := by
  decide

end Counterexample

structure Frame (Agent Referent : Type) where
  frontier : HistoricalFrontier.Frame Agent Referent
  pstarTimes : Agent → List Nat
  endpoint : Agent → Nat
  /-- OPEN-1: not derivable from the existing T19/lifecycle interface. -/
  endpoint_bridge : ∀ agent,
    endpoint agent = maxFrontierOf frontier agent (pstarTimes agent)

/- A finite recorded P* history computes its endpoint directly. -/
structure FiniteFrame (Agent Referent : Type) where
  record : HistoricalFrontier.FiniteRecord Agent Referent
  pstarTimes : Agent → List Nat

def FiniteFrame.toFrame {Agent Referent : Type}
    (F : FiniteFrame Agent Referent) : Frame Agent Referent where
  frontier := F.record.toFrame
  pstarTimes := F.pstarTimes
  endpoint := fun agent => maxFrontierOf F.record.toFrame agent (F.pstarTimes agent)
  endpoint_bridge := fun _ => rfl

def BearsPStar (F : Frame Agent Referent) (agent : Agent) (t : Nat) : Prop :=
  t ∈ F.pstarTimes agent

theorem frontier_at_pstar_time_le_finite_max
    {Agent Referent : Type}
    (F : HistoricalFrontier.Frame Agent Referent) (agent : Agent)
    (pstarTimes : List Nat) (t : Nat) (ht : t ∈ pstarTimes) :
    HistoricalFrontier.HistoricalFrontier F agent t ≤
      maxFrontierOf F agent pstarTimes := by
  unfold maxFrontierOf
  apply HistoricalFrontier.le_listMax
  exact List.mem_map.mpr ⟨t, ht, rfl⟩

/-- The finite maximum is attained only under an explicit nonempty record
of P*-bearing times. This is a maximum of the supplied historical frontiers,
not an identification with a direct prediction-radius formula. -/
theorem maxFrontierOf_attained
    {Agent Referent : Type}
    (F : HistoricalFrontier.Frame Agent Referent) (agent : Agent)
    (pstarTimes : List Nat) (hne : pstarTimes ≠ []) :
    ∃ t, t ∈ pstarTimes ∧
      HistoricalFrontier.HistoricalFrontier F agent t =
        maxFrontierOf F agent pstarTimes := by
  have hmap : pstarTimes.map (HistoricalFrontier.HistoricalFrontier F agent) ≠ [] := by
    intro hempty
    exact hne (List.map_eq_nil_iff.mp hempty)
  have hmem := HistoricalFrontier.listMax_mem_of_ne_nil
    (pstarTimes.map (HistoricalFrontier.HistoricalFrontier F agent)) hmap
  obtain ⟨t, ht, heq⟩ := List.mem_map.mp hmem
  exact ⟨t, ht, heq⟩

def PStarEndpoint (F : Frame Agent Referent) (agent : Agent) : Nat :=
  F.endpoint agent

theorem pstar_frontier_upper {Agent Referent : Type}
    (F : Frame Agent Referent) (agent : Agent) (t : Nat)
    (hb : BearsPStar F agent t) :
    HistoricalFrontier.HistoricalFrontier F.frontier agent t ≤
      PStarEndpoint F agent := by
  calc
    HistoricalFrontier.HistoricalFrontier F.frontier agent t ≤
        maxFrontierOf F.frontier agent (F.pstarTimes agent) :=
      frontier_at_pstar_time_le_finite_max F.frontier agent (F.pstarTimes agent) t hb
    _ = PStarEndpoint F agent := (F.endpoint_bridge agent).symm

theorem pstar_endpoint_bridge {Agent Referent : Type}
    (F : Frame Agent Referent) (agent : Agent) :
    PStarEndpoint F agent = maxFrontierOf F.frontier agent (F.pstarTimes agent) :=
  F.endpoint_bridge agent

theorem pstar_endpoint_attained {Agent Referent : Type}
    (F : Frame Agent Referent) (agent : Agent)
    (hne : F.pstarTimes agent ≠ []) :
    ∃ t, BearsPStar F agent t ∧
      HistoricalFrontier.HistoricalFrontier F.frontier agent t =
        PStarEndpoint F agent := by
  obtain ⟨t, ht, hmax⟩ :=
    maxFrontierOf_attained F.frontier agent (F.pstarTimes agent) hne
  exact ⟨t, ht, hmax.trans (F.endpoint_bridge agent).symm⟩

theorem finite_endpoint_eq_max_frontier {Agent Referent : Type}
    (F : FiniteFrame Agent Referent) (agent : Agent) :
    PStarEndpoint (F.toFrame) agent =
      maxFrontierOf F.record.toFrame agent (F.pstarTimes agent) := rfl

end ATI.Reconstruction.PStarFrontierEndpoint
