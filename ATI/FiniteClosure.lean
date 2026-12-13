import ATI.RootCoverage

/-!
An end-to-end finite history-closure result. It joins rooted governance,
successful realization coverage, partition-safe cumulative M, and prefix order.
It establishes terminal cumulative description, NOT a cross-world argmax and
NOT the normative step that places a root P* inside the agent's purpose system.
-/
namespace ATI.FiniteClosure
universe u v w z
variable {State : Type u} {Goal : Type v} {Event : Type w} {V : Type z}

def historyPrefix (events : Nat → Event) (n : Nat) : List Event := (List.range n).map events

theorem prefix_total (C : Magnitude.Carrier V) (weight : Event → V)
    (events : Nat → Event) (n : Nat) :
    Magnitude.total C weight (historyPrefix events n) =
      Magnitude.cumulative C (fun i => weight (events i)) n := by
  unfold historyPrefix
  rw [Magnitude.total_map]
  exact (Magnitude.cumulative_eq_history_total C (fun i => weight (events i)) n).symm

theorem successful_root_history_closure
    (C : Magnitude.Carrier V) (weight : Event → V) (events : Nat → Event) (terminal : Nat)
    (positive : ∀ n, n < terminal → C.lt C.zero (weight (events n)))
    (F : Calling.Frame State Goal) (x : State)
    (governs realized : Goal → Event → Prop) (successful : Goal → Prop)
    (localGovernance : ∀ e, e ∈ historyPrefix events terminal →
      ∃ p, Calling.Supported F x p ∧ governs p e)
    (inherits : ∀ child parent e, Calling.Active F x child parent →
      governs child e → governs parent e)
    (rootSuccess : ∀ root, F.root x root → successful root)
    (realizationIncludes : ∀ root e, F.root x root → successful root →
      governs root e → realized root e)
    (roots : List Goal) (belongs : Goal → Event → Bool)
    (listed : ∀ r, F.root x r → r ∈ roots)
    (marked : ∀ r e, realized r e → belongs r e = true) :
    Magnitude.total C weight (Coverage.coveredHistory (historyPrefix events terminal) roots belongs) =
      Magnitude.cumulative C (fun i => weight (events i)) terminal ∧
    ∀ k, k ≤ terminal → Magnitude.LE C
      (Magnitude.total C weight (historyPrefix events k))
      (Magnitude.total C weight (Coverage.coveredHistory (historyPrefix events terminal) roots belongs)) := by
  have coverage := RootCoverage.successful_roots_cover F x (historyPrefix events terminal)
    governs realized successful localGovernance inherits rootSuccess realizationIncludes
  have cover : ∀ e, e ∈ historyPrefix events terminal → ∃ r, F.root x r ∧ realized r e := by
    intro e he
    obtain ⟨r, hr, _, hre⟩ := coverage e he
    exact ⟨r, hr, hre⟩
  have amount := RootCoverage.root_cover_preserves_total C weight (historyPrefix events terminal)
    roots (F.root x) realized belongs cover listed marked
  have closed := amount.trans (prefix_total C weight events terminal)
  constructor
  · exact closed
  · intro k hk
    rw [closed, prefix_total]
    exact Magnitude.finite_terminal_dominates C (fun i => weight (events i)) terminal positive k hk

end ATI.FiniteClosure
