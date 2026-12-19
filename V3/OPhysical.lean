import V3.PhysicalReference
/- 唯一性仅针对固定物理增量后的等式右端。D 是参考状态的分布。 -/
namespace ATI.Reconstruction.OPhysical
open NoTruncation NormativeDirection Coupling OTransfer T19Closure
noncomputable section
variable {X G I T E : Type} (R : RootReadout X G I T E) (V W : Meter)

/-- The distribution concerns the reference state. The endpoint y is fixed. -/
def advance (d : Law X) (y : X) :=
  estimate V (fun z => rootAccumulated R y - rootAccumulated R z) d

theorem balance (d : Law X) (y : X) :
    advance R V d y = estimate W (rootRemaining R) d - rootRemaining R y := by
  have h : (fun z => rootAccumulated R y - rootAccumulated R z) =
      (fun z => rootRemaining R z - rootRemaining R y) := by
    funext z
    exact partition_balance R.weight
      (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) z)
      (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) y) R.events.events
  unfold advance
  rw [h,estimate_mean,estimate_mean]
  have sub : mean d (fun z => rootRemaining R z - rootRemaining R y) =
      mean d (rootRemaining R) - mean d (fun _ => rootRemaining R y) :=
    avg_sub d.rows Prod.snd (fun r => rootRemaining R r.1) (fun _ => rootRemaining R y)
  rw [sub,fixed]

theorem content (d : Law X) :
    Normative.Equivalent (fun y => rootRemaining R y = 0)
      (fun y => advance R V d y = estimate W (rootRemaining R) d) := by
  intro y
  dsimp only
  rw [balance R V W]
  grind only

theorem physical_ought (d : Law X) :
    R.N.ought R.x (fun y => advance R V d y = estimate W (rootRemaining R) d) :=
  (Normative.ought_equivalent _ _ _ _ (content R V W d)).mp (root_norm R)

/-- The test is the original target for every endpoint. No program supplied. -/
theorem only_threshold (d : Law X) (a : Rat) :
    Normative.Equivalent (fun y => rootRemaining R y = 0)
      (fun y => advance R V d y = a) ↔ a = estimate W (rootRemaining R) d := by
  constructor
  · intro eq
    have done : rootRemaining R (R.stage R.finish) = 0 := factual_terminal (rootChain R)
    exact ((eq _).mp done).symm.trans (((content R V W d) _).mp done)
  · intro h
    rw [h]
    exact content R V W d

theorem only_reader (f : Law X → Rat) :
    (∀ d, Normative.Equivalent (fun y => rootRemaining R y = 0)
      (fun y => advance R V d y = f d)) ↔ f = estimate W (rootRemaining R) := by
  constructor
  · intro h
    exact funext (fun d => (only_threshold R V W d _).mp (h d))
  · rintro rfl
    exact content R V W

theorem wrong_at_finish (d : Law X) (a : Rat)
    (bad : a ≠ estimate W (rootRemaining R) d) :
    rootRemaining R (R.stage R.finish) = 0 ∧ advance R V d (R.stage R.finish) ≠ a := by
  have done : rootRemaining R (R.stage R.finish) = 0 := factual_terminal (rootChain R)
  exact ⟨done,fun h => bad (h.symm.trans (((content R V W d) _).mp done))⟩

/- Test the alternative physical indicator in the same 6-unit record. -/
open NoTruncationTrace PhysicalReference
theorem nine_fails_on_six :
    ¬ Normative.Equivalent (fun y => rootRemaining (readout false) y = 0)
      (fun y => advance (readout false) V (point 0) y =
        estimate V (rootRemaining reweighted) (point 0)) := by
  rw [only_threshold (readout false) V V,estimate_mean,estimate_mean,pointE,pointE,
    indistinguishable_claim.2.2,indistinguishable_claim.2.1]
  decide +kernel
theorem clipped_nine (W : Meter) :
    rootRemaining reweighted (reweighted.stage reweighted.finish) = 0 ∧
    advance reweighted W (point 0) (reweighted.stage reweighted.finish) ≠ 6 := by
  apply wrong_at_finish reweighted W W
  rw [estimate_mean,pointE,indistinguishable_claim.2.2]
  decide +kernel

theorem both_scales (V : Meter) (d : Law Nat) :
    Normative.Equivalent
      (fun y => advance (readout false) V d y = estimate V (rootRemaining (readout false)) d)
      (fun y => advance reweighted V d y = estimate V (rootRemaining reweighted) d) := by
  intro y
  have h := congrFun same_zero y
  exact ((content (readout false) V V d y).symm.trans (Iff.of_eq h.symm)).trans
    (content reweighted V V d y)
end
end ATI.Reconstruction.OPhysical
#print axioms ATI.Reconstruction.OPhysical.balance
#print axioms ATI.Reconstruction.OPhysical.content
#print axioms ATI.Reconstruction.OPhysical.physical_ought
#print axioms ATI.Reconstruction.OPhysical.only_threshold
#print axioms ATI.Reconstruction.OPhysical.only_reader
#print axioms ATI.Reconstruction.OPhysical.wrong_at_finish
#print axioms ATI.Reconstruction.OPhysical.nine_fails_on_six
#print axioms ATI.Reconstruction.OPhysical.clipped_nine
#print axioms ATI.Reconstruction.OPhysical.both_scales
