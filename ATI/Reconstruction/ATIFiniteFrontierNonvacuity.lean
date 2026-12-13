import ATI.Reconstruction.ATIFiniteFrontier
import ATI.Reconstruction.ATIReflectionTower
import ATI.Reconstruction.ATICompletionContent
import ATI.Reconstruction.ATIRatchetFinite

namespace ATI.Reconstruction.FiniteFrontierNonvacuity

open FiniteFrontier ReflectionTower CompletionContent

private def records : Records ℕ ℕ ℕ where
  inv := {2}
  record := id
  rec_injOn := by intro a ha b hb h; exact h
  formedBy := id
  events := {2}
  events_finite := Set.finite_singleton _
  formed_mem := fun _ h => h
  fiber_finite := fun e => Set.finite_singleton e

private def gap (m n : Bool) (_ : ℕ) : ℚ :=
  (if m then 1 else 0) - (if n then 1 else 0)

example : records.inv.Nonempty ∧ gap true false 2 ≠ 0 ∧ Hstar records gap id 0 = 2 := by
  have hmem : 2 ∈ records.inv := by simp [records]
  have hgap : gap true false 2 ≠ 0 := by norm_num [gap]
  have hs : 2 ∈ support records gap := ⟨hmem, true, false, hgap⟩
  refine ⟨⟨2, hmem⟩, hgap, le_antisymm ?_ (end_le_Hstar records gap id 0 hs)⟩
  apply le_of_not_gt
  intro h
  obtain ⟨b, hb, hend⟩ := minimal records gap id 0 (Nat.zero_le 2) h
  have hsingle : b = 2 := by simpa [records] using hb.1
  exact (lt_irrefl 2) (by simpa [hsingle] using hend)

private def depth (p : Bool) : ℕ := if p then 1 else 0
private def value (p : Bool) : ℚ := if p then 2 else 1

example : ∃ k, 0 < k ∧ k ≤ 1 ∧ Sufficient (Set.univ : Set Bool) depth value k ∧
    ∀ j < k, ¬ Sufficient (Set.univ : Set Bool) depth value j := by
  have bounded : ∀ p ∈ (Set.univ : Set Bool), depth p ≤ 1 := by
    intro p _
    cases p <;> simp [depth]
  obtain ⟨k, hk, hs, hmin⟩ :=
    exists_least_sufficient (Set.univ : Set Bool) depth value 1 bounded
  refine ⟨k, Nat.pos_of_ne_zero ?_, hk, hs, hmin⟩
  intro hz
  subst k
  obtain ⟨p, _, hd, hv⟩ := hs true (Set.mem_univ _)
  cases p <;> norm_num [depth, value] at *

example :
    (∀ m : Bool, ∑ ω : Unit, (fun _ _ => (1 : ℚ)) m ω = 1) ∧
    ¬ RealizationRelevant (prReach (fun (_ : Bool) (_ : Unit) => 1) (fun _ _ _ => False)) := by
  refine ⟨by intro m; simp, atInfinity_not_realizationRelevant _ _ ?_⟩
  intro m ω t
  exact not_false

open RatchetFinite

private def holding : Holding Bool ℕ ℕ ℕ Bool where
  decisions := Set.univ
  decisions_finite := Set.finite_univ
  records := fun _ => records
  diff := fun _ => gap
  endT := id
  time := fun d => if d then 5 else 0

private theorem holding_frontier (d : Bool) :
    frontier holding d = if d then 5 else 2 := by
  have hs : 2 ∈ support records gap :=
    ⟨by simp [records], true, false, by norm_num [gap]⟩
  have hlimit (t : ℕ) : Hstar records gap id t = max t 2 := by
    apply le_antisymm _ (max_le (le_Hstar records gap id t) (end_le_Hstar records gap id t hs))
    apply le_of_not_gt
    intro h
    obtain ⟨b, hb, hend⟩ := minimal records gap id t (le_max_left t 2) h
    have heq : b = 2 := by simpa [records] using hb.1
    exact (not_lt_of_ge (le_max_right t 2)) (by simpa [heq] using hend)
  change Hstar records gap id (if d then 5 else 0) = _
  rw [hlimit]
  cases d <;> decide

example : frontier holding false = 2 ∧ frontier holding true = 5 ∧ tauR holding = 5 := by
  refine ⟨holding_frontier false, holding_frontier true, le_antisymm ?_ ?_⟩
  · obtain ⟨d, _, hd⟩ := tauR_attained holding ⟨true, Set.mem_univ _⟩
    rw [← hd, holding_frontier]
    cases d <;> decide
  · have h := frontier_le_tauR holding (d := true) (Set.mem_univ _)
    rw [holding_frontier] at h
    exact h

example : ¬ Completes (Set.univ : Set ℕ) Set.univ :=
  not_completes_of_cofinal (fun n => ⟨n, ⟨Set.mem_univ _, Set.mem_univ _⟩, le_rfl⟩)

private def opts (_ : Unit) : Set Step := {Step.stop, Step.push 3, Step.push 7}

example :
    (∃ σ : Unit → Step, σ () = Step.push 7) ∧
      (∃ σ : Unit → Step, σ () = Step.stop) := by
  have hf : ∀ d, (opts d).Finite := by intro d; simp [opts]
  have hn : ∀ d, (opts d).Nonempty := fun _ => ⟨Step.stop, by simp [opts]⟩
  obtain ⟨push, hpush⟩ := optimal_strategy_exists opts hf hn (fun _ o => target o)
  obtain ⟨stop, hstop⟩ := optimal_strategy_exists opts hf hn (fun _ o => -(target o : ℚ))
  constructor
  · refine ⟨push, ?_⟩
    have h := (hpush ()).2 (Step.push 7) (by simp [opts])
    have hm := (hpush ()).1
    simp [opts] at hm
    rcases hm with eq | eq | eq <;> first | exact eq | exfalso; rw [eq] at h; norm_num [target] at h
  · refine ⟨stop, ?_⟩
    have h := (hstop ()).2 Step.stop (by simp [opts])
    have hm := (hstop ()).1
    simp [opts] at hm
    rcases hm with eq | eq | eq <;> first | exact eq | exfalso; rw [eq] at h; norm_num [target] at h

end ATI.Reconstruction.FiniteFrontierNonvacuity
