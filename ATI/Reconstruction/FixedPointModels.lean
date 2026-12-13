import ATI.Reconstruction.FixedPoint
import ATI.Reconstruction.HistoricalRootsModels

/-! Scope regression: an abandoned impossible root remains in the actual record
while being absent from the retained configuration. This fixture checks that
selection distinction, not full SE-open dynamics or physical fixed-point existence. -/
namespace ATI.Reconstruction.FixedPointModels
open HistoricalRootsModels

theorem abandoned_impossible_root_stays_in_history :
    Lifecycle.RootsOn agent id horizon .impossible ∧
    Facts.Impossible agent .impossible ∧
    ¬ Lifecycle.RootsOn agent (fun _ => 2) (fun t => t = 2) .impossible := by
  refine ⟨⟨0, by unfold horizon; decide, Or.inl ⟨by decide, rfl⟩⟩, ?_, ?_⟩
  · intro possible
    exact (TargetHistory.impossible_iff_not_possible history .impossible).mp impossible_target
      (Facts.possible_has_target_occurrence agent .impossible possible)
  · intro retained
    have held := (FixedPoint.snapshot_roots_iff agent 2 2 .impossible).mp retained
    simp [agent, current] at held

theorem retained_configuration_conforms_despite_past_failure :
    D16.RootConformance agent 2 := by
  intro p held
  have same : p = .later := by simpa [agent, current] using held
  subst p
  exact ⟨3, by change 2 ≤ 3; decide, rfl⟩

theorem repairing_impossible_root_changes_root_configuration :
    ¬ FixedPoint.RootStable agent 0 2 := by
  exact FixedPoint.impossible_root_forces_change agent 0 2
    retained_configuration_conforms_despite_past_failure .impossible
    (Or.inl ⟨by decide, rfl⟩) abandoned_impossible_root_stays_in_history.2.1

end ATI.Reconstruction.FixedPointModels
