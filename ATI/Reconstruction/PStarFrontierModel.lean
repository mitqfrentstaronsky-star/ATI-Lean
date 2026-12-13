import ATI.Reconstruction.PStarFrontierEndpoint

/-! A small finite witness for the computed frontier endpoint. -/
namespace ATI.Reconstruction.PStarFrontierModel

def tokenAt (t : Nat) : ModelToken.Token Unit Unit Nat where
  owner := ()
  formedAt := t
  referent := ()
  realized := True
  nontrivial := True

def record : HistoricalFrontier.FiniteRecord Unit Unit where
  prediction := {
    tokens := fun _ t => [tokenAt t]
    supports := fun _ k => k ≤ 2
  }
  cuts := fun _ _ => [0, 1, 2]
  cut_iff_member := by
    intro agent t k
    constructor
    · intro h
      rcases h with ⟨u, hu, hm, ho, ht, hs⟩
      have : u = tokenAt t := by simp at hu; exact hu
      subst u
      simp only [List.mem_cons]
      omega
    · intro h
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by simpa using h
      refine ⟨tokenAt t, by simp, ⟨True.intro, True.intro⟩, rfl, rfl, ?_⟩
      change k ≤ 2
      omega

def frame : PStarFrontierEndpoint.FiniteFrame Unit Unit where
  record := record
  pstarTimes := fun _ => [0, 1]

theorem endpoint_is_two :
    PStarFrontierEndpoint.PStarEndpoint frame.toFrame () = 2 := by
  rfl

theorem pstar_frontier_at_each_time_le_endpoint (t : Nat) (ht : t = 0 ∨ t = 1) :
    HistoricalFrontier.HistoricalFrontier frame.toFrame.frontier () t ≤
      PStarFrontierEndpoint.PStarEndpoint frame.toFrame () := by
  rcases ht with rfl | rfl <;> decide

end ATI.Reconstruction.PStarFrontierModel
