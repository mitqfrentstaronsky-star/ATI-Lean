import T19PStarDecision
import T19ConcreteBridge
import T19ScopeBoundary

/-! 复用原 9/6 示例的事件、概率、局部标签、同一规则、相同菜单与比较记录。
    目的改为窗口的累积过程，保留局部失败。单独构造与之相符的选择事实，
    并证明原示例的拒绝、原选择都无法用相同规则从这张根表产生。 -/
namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine
open ForwardDefinition AdvanceDefinition LocalDecision Coupling FailureExample
noncomputable section

theorem old_not_star :
    loseNine.status = .failed ∧ ¬ purpose.purpose.target (point loseNine) ∧
    ATI.TargetHistory.outcome (StarProcess.process 0 [2]) () = .succeeded := by
  refine ⟨rfl,?_,ATI.TargetHistory.possible_outcome _ _ (StarProcess.possible _ _)⟩
  rw [row_target]
  decide

theorem original_row :
    through d 2 loseNine = [1,4] ∧ credit d 2 loseNine = 0 ∧
    d10At d 0 (fun _ => [2]) 2 loseNine = 9 ∧
    credit d 2 (forRoot loseNine) = 9 := by
  unfold d10At
  rw [StarProcess.full]
  decide +kernel

theorem numbers : value d f reader 2 true = 9 ∧ value d f reader 2 false = 6 ∧
    rule (value d f reader 2) = true ∧ ¬ GeneralChoice.Uses rule (value d f reader 2) false := by
  rw [faithful d f fold units resp]
  have cmd : rule (raw d f 2) = true := decide_eq_true reversed.2
  refine ⟨readings.1,readings.2.1,cmd,?_⟩
  exact fun h => Bool.false_ne_true ((GeneralChoice.same_command h).trans cmd)

theorem common_cut : endAt d f ms 0 = 2 := by
  have upper : frontAt d f ms ≤ 2 := by
    refine (physical_front d f ms 2).mpr ⟨by decide,?_⟩
    intro m n hm hn i hi
    have far : ATI.PStarWindow.peak (dates d (projected f) ms) ≤ i :=
      Nat.le_trans (by decide +kernel : ATI.PStarWindow.peak (dates d (projected f) ms) ≤ 2) hi
    rw [← expected_eq d f (i+1), ← expected_eq d f i,
      bounded d (projected f) ms hm far, bounded d (projected f) ms hn far]
  have lower : ¬ frontAt d f ms ≤ 1 := by
    intro h
    have bad := ((physical_front d f ms 1).mp h).2 true false
      (by decide) (by decide) 1 (Nat.le_refl 1)
    exact (by decide +kernel :
      raw d f 2 true - raw d f 2 false ≠ raw d f 1 true - raw d f 1 false) bad
  unfold endAt
  omega

/-- 旧表曾把 6 判作严格优于 9。新表上同一判断不再满足推进来源。 -/
theorem wrong_direction :
    ¬ source d f ms 0 calls log reader (model.present 1) (purpose.advances 1) id := by
  intro src
  obtain ⟨_,cert⟩ := src false true trivial trivial (by unfold tested; decide) ⟨rfl,rfl⟩
  have lt : value d f reader (endAt d f ms 0) true < value d f reader (endAt d f ms 0) false :=
    sound (observedTape d) _ calls (local_accurate _ (fun _ => 0)) cert
  rw [common_cut, numbers.1,numbers.2.1] at lt
  exact (by decide +kernel : ¬ (9 : Rat) < 6) lt

/-- 表征同时含切口和局部结果。P* 看前者是否覆盖窗口，
    物理计量用后者的事件表，局部成败不决定 P* 的达成。 -/
abbrev Out := Nat × Law (Row Nat)
def agency : PurposeStructure.Model Nat Bool Out where
  present := fun _ _ => True
  predicts := fun _ a => (2,f a)
  selected := fun _ a => a = rule (value d f reader 2)
  selected_present := fun _ _ _ => trivial

def rootPurpose : AdvancePurpose agency where
  purpose := {
    target := fun o => (StarProcess.process 0 [2]).actual o.1 = (StarProcess.process 0 [2]).target ()
    condition := fun _ _ => True
    necessary := fun _ _ _ => trivial
    directs := fun _ _ => True
    evaluation := fun _ _ _ => Iff.rfl
  }
  advances := fun _ a b => a = true ∧ b = false

abbrev stars : Unit → AdvancePurpose agency := fun _ => rootPurpose
def atCut (i : Nat) : Out := (i,factualRead i)

theorem target (i : Nat) (y : Law (Row Nat)) :
    rootPurpose.purpose.target (i,y) ↔ 2 ≤ i := by
  apply StarProcess.first_completion (base := 0) (ends := [2])
  exact .push .initial (by unfold ATI.WindowOnly.Update; decide)

theorem identified : OpenHistory.TargetMatch R 1 stars atCut () reflection :=
  ⟨matching.content,fun i => target i (factualRead i)⟩

theorem faithful_order (a b : Bool) :
    rootPurpose.advances 1 a b ↔ value d f reader 2 b < value d f reader 2 a := by
  rw [faithful d f fold units resp]
  change a = true ∧ b = false ↔ _
  cases a <;> cases b <;> decide +kernel

theorem backed (K : Prop → Prop) :
    source d f ms 0 calls log reader (agency.present 1) (rootPurpose.advances 1) K := by
  unfold source
  rw [common_cut]
  apply (sourcing_iff (observedTape d) calls ⟨(),trivial⟩ moving).mpr
  intro a b _ _ _ j
  exact Eq.mp (congrArg K (propext (faithful_order a b))) j

theorem conform : Conforms rootPurpose 1 := by
  intro m sel
  change m = rule (value d f reader 2) at sel
  rw [numbers.2.2.1] at sel
  subst m
  refine ⟨trivial,trivial,?_⟩
  rintro ⟨_,_,h⟩
  exact Bool.false_ne_true h.2.symm

theorem pick_nine : agency.selected 1 true ∧
    GeneralChoice.Top (agency.present 1) (raw d f 2) true ∧
    whole d f ms 0 reader rule = 9 ∧
    BoundEquivalenceGoal actualRecord r stars atCut 1 () := by
  have sel : agency.selected 1 true := numbers.2.2.1.symm
  have use : GeneralChoice.Uses rule (value d f reader (endAt d f ms 0)) true := by
    rw [common_cut]
    have hu : GeneralChoice.Uses rule (value d f reader 2) (rule (value d f reader 2)) :=
      .applyScore _ rfl
    rw [numbers.2.2.1] at hu
    exact hu
  have cov (a : Bool) (ha : agency.present 1 a) (_ : a ≠ true) : tested log a true :=
    checked a true ((menu_ok a).mp ha) (by decide)
  have main := t19_star d f ms 0 calls log (p := rootPurpose) (x := 1)
    menu_ok fold units resp (backed Not) conform sel cov use
  have top := main.2.1
  have eq := main.2.2.1
  rw [common_cut] at top eq
  refine ⟨sel,top,eq.trans readings.1,?_⟩
  have b := t19_star_bound d ms 0 calls log Example.Arithmetic.meter actualRecord
    identified Prod.snd menu_ok fold units resp (backed id) (backed Not) checked
  change BoundEquivalenceGoal actualRecord
    (view d f Example.Arithmetic.meter 1 (agency.present 1) (endAt d f ms 0)) stars atCut 1 () at b
  rw [common_cut] at b
  exact b

/-- 真正改变物理后果时，预期会变化。例如另一行只发生共同过去的 1。 -/
def onlyPast : Row Nat := ⟨[],by decide,.failed⟩
def realShortfall (a : Bool) := if a then push risk
    (fun b => if b.status = .failed then onlyPast else b) else point winSix

theorem changed_events :
    value d realShortfall reader 2 true = 5 ∧ value d realShortfall reader 2 false = 6 ∧
    rule (value d realShortfall reader 2) = false := by
  rw [faithful d realShortfall fold units resp]
  decide +kernel

/-- 历史入选反例也不能把不可能的普通根当成 P*。 -/
theorem long_root (m : Bool) (h : Facts.Possible (ScopeBoundary.agent m) true) :
    ScopeBoundary.counted m 2 := by
  have yes := (ScopeBoundary.long_iff m).mp
    ⟨⟨2,trivial,Or.inr rfl⟩,h⟩
  exact (ScopeBoundary.counted_iff m 2).mpr (Or.inr ⟨yes,by decide⟩)

#print axioms original_row
#print axioms numbers
#print axioms pick_nine
#print axioms changed_events
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine
