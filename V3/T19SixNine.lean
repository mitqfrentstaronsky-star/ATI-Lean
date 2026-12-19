import V3.T19ScaleFree
import V3.T19WindowWitness
namespace ATI.Reconstruction.HistoricalReversal.Process.SixNine
open ATI.PStarWindow
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open ZeroDecision ProjectedSpan
noncomputable section

open WindowProof NoTruncationTrace RootAuthority
open WindowWitness WindowWitness.A

/-! The restricted menu has certain 6 and certain 9. Both come from
    the same preview module and use different physical event records. -/
def available (a : A) := a ≠ risky
def two := { trial with represented := available }
def model : PurposeStructure.Model Nat A Obs where
  present := fun _ => available
  predicts := fun _ => predictionAt
  selected := fun _ a => Value.scan [sure] low quantity = a
  selected_present := by
    intro _ a e
    subst a
    unfold available
    decide +kernel

def goal : Value.Valued model where
  purpose := {
    target := fulfilled
    condition := fun _ _ => True
    necessary := fun _ _ _ => True.intro
    directs := fun _ _ => True
    evaluation := fun _ _ _ => Iff.rfl
  }
  value := fun _ => quantity
def family : Unit → AdvancePurpose model := fun _ => goal.general

theorem use_value : Value.GovernsWhile goal (fun t => t = 0)
    (fun _ => Value.scan [sure] low) := by
  apply Value.scan_governs goal _ (fun _ => low) (fun _ => [sure])
  · intro _ _ a
    change a ≠ risky ↔ a ∈ [low,sure]
    cases a <;> simp
  · exact fun _ _ => trivial
  · exact fun _ _ _ => Iff.rfl

theorem original : Self.Updated Example.src family actualAt 0 () :=
  ⟨⟨WholeWindow.update.adopted.1,actual_goal⟩,
    WholeWindow.update.sole,actual_token⟩

theorem datum : Subdivision.delta Example.src 0 1 = 9 := by
  change rootRemaining (readout true) ((readout true).stage 0) -
    rootRemaining (readout true) ((readout true).stage 1) = _
  rw [root_stage, root_stage]
  change U (record true) 0 - U (record true) 1 = _
  rw [initial_left true, finished true 1 (by decide)]
  decide +kernel

theorem calibration : Subdivision.Anchor Example.src weighted 0 1 :=
  (Subdivision.anchor_iff Example.src Check.original_consistent weighted 0 1).mpr
    (Example.Arithmetic.meter.certain _)

theorem forecasts : Subdivision.ModelLaw (M := model) 0 two display resolved :=
  fun a _ => model_law a True.intro

theorem tests : ∀ m, model.present 0 m →
    Subdivision.Check weighted (Subdivision.delta Example.src 0 1)
      (display (model.predicts 0 m)) := by
  intro m _
  rw [datum]
  apply Subdivision.meter_check Example.Arithmetic.meter (by decide +kernel)
  change ∀ z ∈ table (law m), 0 ≤ z.1 ∧ 0 ≤ z.2
  cases m <;> decide +kernel

theorem bound2 : wnd.B (model.present 0) = 1 := by
  have s : separates (model.present 0) block :=
    ⟨low,sure,by exact nofun,by exact nofun,by decide +kernel⟩
  have ends : SameEnds wnd (model.present 0) [1] := by
    intro k
    constructor
    · intro h
      have h' := List.mem_singleton.mp h
      subst k
      exact ⟨block,List.mem_cons_self,s,rfl⟩
    · rintro ⟨j,hj,_,rfl⟩
      have hj' : j = block := List.mem_singleton.mp hj
      subst j
      exact List.mem_cons_self
  unfold Window.B
  rw [front_eq wnd _ ends]
  rfl

theorem read_two : Measured (M := model) 0 two wnd := by
  refine ⟨⟨rfl,bound2⟩,?_⟩
  intro m _
  rw [bound2]
  have h := measured.blocks m True.intro
  rw [bound] at h
  exact h

theorem gap : prior two resolved sure - prior two resolved low = 3 := by
  change prior trial resolved sure - prior trial resolved low = _
  rw [prediction,prediction]
  decide +kernel

/-- No selection, scan correctness or value identity is assumed here.
    Even a different numerical reader must reject six on passing these checks.
    The numeric purpose may have any other prerequisites. -/
theorem cannot_permit_six (V : Subdivision.Reader) (p : AdvancePurpose model)
    (anch : Subdivision.Anchor Example.src V 0 1)
    (pass : ∀ m, model.present 0 m → Subdivision.Check V (Subdivision.delta Example.src 0 1)
      (display (model.predicts 0 m)))
    (acts : Value.Represents p 0 (fun m => V (display (model.predicts 0 m)))) :
    ¬ Permits p 0 low := by
  apply Subdivision.normative_direction_necessary Example.src 0 two Check.original_consistent
    (by rw [datum]; decide +kernel) anch forecasts pass acts (m := sure) (by exact nofun)
    (by exact nofun)
  have h := gap
  grind only

theorem common_unit_refutes_cap :
    ¬ Subdivision.Shared (fun z => min z 6) 9 6 := by
  intro h
  have e := Subdivision.cross h
  revert e
  decide +kernel

/-- A full positive instance. The concrete rule is used only for existence. -/
theorem example_checked :
    model.selected 0 sure ∧ ¬ Permits (family ()) 0 low ∧
    BoundEquivalenceGoal Example.src two family actualAt 0 () ∧
    Governance.Conforms Example.src Check.noneCalled 0 () two family actualAt ∧
    GeneralChoice.Top (model.present 0) (prior two resolved) sure ∧
    GeneralChoice.Top (model.present 0) (Joint.total two) sure ∧
    (∀ K, wnd.b (model.present 0) ≤ K → GeneralChoice.Top (model.present 0) (wnd.q K) sure) ∧
    forecastRemaining Example.src two sure = 0 ∧ forecastRemaining Example.src two low = 3 := by
  have sel : model.selected 0 sure := by
    change Value.scan [sure] low quantity = sure
    decide +kernel
  have acts : Value.Represents (family ()) 0 (fun m => weighted (display (model.predicts 0 m))) :=
    Value.included goal 0
  obtain ⟨_,boundG,conform,top,q,all,_⟩ :=
    Subdivision.t19_local Example.src 0 two wnd family actualAt () Check.noneCalled
      Check.original_consistent (by rw [datum]; decide +kernel) calibration forecasts tests acts
      original (fun _ => Iff.rfl) (fun a _ => base a) read_two (use_value 0 rfl).1 sel
  refine ⟨sel,cannot_permit_six weighted (family ()) calibration tests acts,boundG,
    conform,top,q,all,?_⟩
  have e (a : A) : forecastRemaining Example.src two a = 9 - quantity a := by
    unfold forecastRemaining balanceAt
    rw [← eventReport_eq_gain]
    change estimate _ _ _ - eventReport trial a = _
    rw [metering]
    have h := Example.start_value Example.Arithmetic.meter
    exact congrArg (fun z => z - quantity a) h
  rw [e,e]
  decide +kernel

end
end ATI.Reconstruction.HistoricalReversal.Process.SixNine
