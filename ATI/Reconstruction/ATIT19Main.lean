import ATI.Reconstruction.T19Chain
import ATI.Reconstruction.ATICommonFullAmount
import ATI.Reconstruction.ATIT19Bridge

namespace ATI.Reconstruction.ATIT19Main

open T19Chain FirstOrderPolicy FullAmountChain CommonFullAmount ATIT19Bridge

/-- T19's root and possibility conclusion, obtained from the existing
generation rule and lifecycle alignment. -/
theorem root_and_possible {State Goal Index Point Event : Type*}
    (S : T19Setup State Goal Index Point Event) (G : PStarGeneration S) :
    ∃ p, S.A.root S.x p ∧ Facts.Possible S.A p := by
  obtain ⟨p, hroot, hcontent⟩ := S.pstar_root G.content G.generate
  exact ⟨p, hroot,
    S.pstar_possible G.content p hcontent (G.contentIsTarget p) G.position_actual⟩

open Classical in
/-- T19's generated root and the selected means' maximal expected window
quantity. Positivity (L-POS): the factual full amount is positive (`S.F_pos`),
and with E(F) > 0 (`hpos`, L-POS (ii)) the maximum E(M | c) is positive too.
Without `hpos` the maximality clause would hold trivially when every expected
quantity is 0, the case of an impossible purpose. -/
theorem t19_end_to_end {State Goal Index Point Event Means : Type*}
    [Fintype Means] [DecidableEq Means]
    (S : T19Setup State Goal Index Point Event) (G : PStarGeneration S)
    (V : PureQEvaluator) (B : OutcomeModel Means) (rep : Means → List (ℚ × List Event))
    (same : SameRule B rep (contentRule
      (PStarWindowEvents (HistoricalClosure.closureFrame S.K) (S.pstarSel G)) S.weight))
    (feasible : Means → Prop) (choose : (Means → ℚ) → {m // feasible m})
    (eval : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (hE : (world rep
      (PStarWindowEvents (HistoricalClosure.closureFrame S.K) (S.pstarSel G))
      S.weight feasible choose).IsEstimateOfF eval Fm)
    (hrem : D10Remainder (world rep
      (PStarWindowEvents (HistoricalClosure.closureFrame S.K) (S.pstarSel G))
      S.weight feasible choose) eval Fm)
    (m₀ : Means) (hpos : 0 < Fm m₀) :
    (∃ p, S.A.root S.x p ∧ Facts.Possible S.A p) ∧
      0 < S.F ∧
      feasible (choose (eval Fm)).1 ∧
      (∀ m, feasible m → qhat V B m ≤ qhat V B (choose (eval Fm))) ∧
      (∀ m, Fm m = qhat V B (choose (eval Fm))) ∧
      0 < qhat V B (choose (eval Fm)) := by
  let inWindow := PStarWindowEvents (HistoricalClosure.closureFrame S.K) (S.pstarSel G)
  let W := world rep inWindow S.weight feasible choose
  have readout (m : Means) : expectedQ W m = qhat V B m :=
    coverage rep V B inWindow S.weight same feasible choose m
  have hval : ∀ m, Fm m = qhat V B (choose (eval Fm)) := by
    intro m
    rw [← readout (choose (eval Fm))]
    exact (hE m).trans ((expectedF_common W eval Fm m).trans
      (expectedQ_pick W eval Fm).symm)
  refine ⟨root_and_possible S G, S.F_pos,
    pick_feasible rep inWindow S.weight feasible choose _, ?_, hval, ?_⟩
  · intro m hm
    rw [← readout m, ← readout (choose (eval Fm))]
    exact pick_max W eval Fm hrem m hm
  · rw [← hval m₀]
    exact hpos

end ATI.Reconstruction.ATIT19Main
