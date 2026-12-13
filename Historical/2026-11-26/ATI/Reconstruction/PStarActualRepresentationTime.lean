import ATI.Reconstruction.ConcretePStarAgent
import ATI.Reconstruction.PStarFrontierEndpoint

/-!
The concrete registry reference, not an endpoint or a convenience list,
determines when this model actually represents the same full numeric purpose.
Representation is deliberately distinct from continuing D7 governance.
-/
namespace ATI.Reconstruction.PStarActualRepresentationTime

open PurposeSelfReference

def ActualPStarRepresentation (t : Nat) : Prop :=
  ∃ reference : Unit,
    OwnPurpose ConcretePStarAgent.registry
      (PStarCompatibleModel.stateAt t) reference .good

theorem actual_pstar_representation_iff_time_one (t : Nat) :
    ActualPStarRepresentation t ↔ t = 1 := by
  constructor
  · rintro ⟨_, own⟩
    have hp : PStarCompatibleModel.stateAt t =
        ConcretePStarAgent.afterReflection := own.present
    exact congrArg Prod.snd hp
  · intro ht
    subst t
    exact ⟨(), ConcretePStarAgent.own_reflected_purpose⟩

/-- The identifier denotes the already constructed full purpose object;
neither target-only equivalence nor the future endpoint is used. -/
theorem represented_purpose_is_numeric (t : Nat)
    (_h : ActualPStarRepresentation t) :
    ConcretePStarAgent.registry.purpose .good =
      ConcretePStarAgent.numericPurpose :=
  ConcretePStarAgent.same_object

/-- This finite list is filtered from the actual reference predicate.
`2` is justified below by the proof that its only occurrence is at time `1`. -/
noncomputable def actualPStarTimes : List Nat := by
  classical
  exact (List.range 2).filter ActualPStarRepresentation

theorem actual_pstar_times_spec (t : Nat) :
    t ∈ actualPStarTimes ↔ ActualPStarRepresentation t := by
  classical
  simp only [actualPStarTimes, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro hrep
    have ht : t = 1 := (actual_pstar_representation_iff_time_one t).mp hrep
    exact ⟨by omega, hrep⟩

theorem actual_pstar_times_nonempty : actualPStarTimes ≠ [] := by
  intro hempty
  have hmem : 1 ∈ actualPStarTimes :=
    (actual_pstar_times_spec 1).2
      ((actual_pstar_representation_iff_time_one 1).2 rfl)
  simp [hempty] at hmem

theorem actual_pstar_times_eq_singleton : actualPStarTimes = [1] := by
  classical
  have hzero : ¬ ActualPStarRepresentation 0 := by
    intro h
    have impossible := (actual_pstar_representation_iff_time_one 0).mp h
    omega
  have hone : ActualPStarRepresentation 1 :=
    (actual_pstar_representation_iff_time_one 1).2 rfl
  change [0, 1].filter (fun t => decide (ActualPStarRepresentation t)) = [1]
  simp [hzero, hone]

/-- Scheme B candidate, not a theorem identifying the old factual endpoint.
The input record must separately be shown to capture this subject's actual
formed modeling tokens; its cuts are complete only relative to its own
`PredictionCut.Frame`. No purpose identity or endpoint depends on this value. -/
noncomputable def directEndpointFromRecord {Referent : Type}
    (R : HistoricalFrontier.FiniteRecord Unit Referent) : Nat :=
  PStarFrontierEndpoint.maxDirectOf R.toFrame () actualPStarTimes

theorem directEndpointFromRecord_eq_time_add_radius {Referent : Type}
    (R : HistoricalFrontier.FiniteRecord Unit Referent) :
    directEndpointFromRecord R =
      HistoricalFrontier.listMax
        (actualPStarTimes.map (fun t => t + R.radius () t)) := by
  unfold directEndpointFromRecord PStarFrontierEndpoint.maxDirectOf
  have hmap : actualPStarTimes.map
        (HistoricalFrontier.DirectFrontier R.toFrame ()) =
      actualPStarTimes.map (fun t => t + R.radius () t) := by
    apply List.map_congr_left
    intro t _
    exact R.direct_eq_time_add_radius () t
  rw [hmap]

namespace Independence

/-- The old abstract frontier laws do not force `historical = maxPast direct`.
These two records satisfy every old field while sharing the direct function. -/
def emptyPrediction : PredictionCut.Frame Unit Unit where
  tokens := fun _ _ => []
  supports := fun _ _ => False

def exactHistorical : HistoricalFrontier.Frame Unit Unit where
  prediction := emptyPrediction
  direct := fun _ t => t
  historical := fun _ t => t
  modeled_cut_le_direct := by
    intro _ _ _ h
    obtain ⟨token, hmem, _⟩ := h
    simp [emptyPrediction] at hmem
  direct_le_historical := by intro _ _ _ h; exact h
  ratchet := by intro _ _ _ h; exact h

def inflatedHistorical : HistoricalFrontier.Frame Unit Unit where
  prediction := emptyPrediction
  direct := fun _ t => t
  historical := fun _ t => t + 1
  modeled_cut_le_direct := by
    intro _ _ _ h
    obtain ⟨token, hmem, _⟩ := h
    simp [emptyPrediction] at hmem
  direct_le_historical := by intro _ _ _ h; omega
  ratchet := by intro _ _ _ h; omega

noncomputable def firstEndpoint : PStarFrontierEndpoint.Frame Unit Unit where
  frontier := exactHistorical
  pstarTimes := fun _ => actualPStarTimes
  endpoint := fun _ =>
    PStarFrontierEndpoint.maxFrontierOf exactHistorical () actualPStarTimes
  endpoint_bridge := by intro _; rfl

noncomputable def secondEndpoint : PStarFrontierEndpoint.Frame Unit Unit where
  frontier := inflatedHistorical
  pstarTimes := fun _ => actualPStarTimes
  endpoint := fun _ =>
    PStarFrontierEndpoint.maxFrontierOf inflatedHistorical () actualPStarTimes
  endpoint_bridge := by intro _; rfl

/-- Same registry-derived P* time domain and same direct frontier, yet the
old abstract endpoint differs because its historical field is underconstrained.
This is not a counterexample to the tighter `FiniteRecord.toFrame` constructor. -/
theorem same_representation_and_direct_different_old_endpoint :
    firstEndpoint.pstarTimes () = secondEndpoint.pstarTimes () ∧
    (∀ t, HistoricalFrontier.DirectFrontier firstEndpoint.frontier () t =
      HistoricalFrontier.DirectFrontier secondEndpoint.frontier () t) ∧
    PStarFrontierEndpoint.PStarEndpoint firstEndpoint () ≠
      PStarFrontierEndpoint.PStarEndpoint secondEndpoint () := by
  refine ⟨rfl, (fun _ => rfl), ?_⟩
  change HistoricalFrontier.listMax (actualPStarTimes.map id) ≠
    HistoricalFrontier.listMax (actualPStarTimes.map (fun t => t + 1))
  rw [actual_pstar_times_eq_singleton]
  decide

end Independence

end ATI.Reconstruction.PStarActualRepresentationTime
