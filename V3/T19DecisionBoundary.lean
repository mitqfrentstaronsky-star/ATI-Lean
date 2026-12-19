import V3.T19SixNine
namespace ATI.Reconstruction.HistoricalReversal.Process.Subdivision
open ATI.PStarWindow
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open ZeroDecision ProjectedSpan
noncomputable section
variable {S G I P E B X Act Out : Type} {M : PurposeStructure.Model S Act Out}
variable (R : RootReadout S G I P E) (x : S) (r : PreviewRound S E B X Act) (w : Window Act)
open WindowProof

/-- Post-hoc representability is as strong as the full comparison goal.
    Do not replace an audit of a fixed algorithm by this existential. -/
theorem representation_iff
    (gs : G → AdvancePurpose M) (read : S → Out) (star : G)
    {display : Out → Table} {i j : S}
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (ad : AdoptedJoint R gs read x star)
    (pos : 0 < delta R i j)
    (matchLaw : ModelLaw (M := M) x r display resolved)
    (physical : ∀ m, M.present x m → ∀ z ∈ display (M.predicts x m), 0 ≤ z.1 ∧ 0 ≤ z.2)
    (b : Rat) (base : ∀ a, M.present x a → mean (records r a) (fun C => Q C r.start) = b) :
    (∃ V : Reader, Anchor R V i j ∧
      (∀ m, M.present x m → Check V (delta R i j) (display (M.predicts x m))) ∧
      Value.Represents (gs star) x (fun m => V (display (M.predicts x m)))) ↔
    BoundEquivalenceGoal R r gs read x star := by
  let T : Instruments r := fun m => Indicator.standard (records r m).rows
  have nz : delta R i j ≠ 0 := by grind only
  rw [adopted_equivalence_iff R r gs read x star ad]
  constructor
  · rintro ⟨V,one,tests,actual⟩
    exact numerical_order x r gs star actual
      (derived_reading R x r ok nz one matchLaw tests T) b base
  · intro e
    have one : Anchor R r.meter.v i j :=
      (anchor_iff R ok _ _ _).mpr (r.meter.certain _)
    have tests (a : Act) (ha : M.present x a) :=
      meter_check r.meter pos _ (physical a ha)
    have role := derived_reading R x r ok nz one matchLaw tests T
    refine ⟨r.meter.v,one,tests,?_⟩
    intro a c ha hc
    rw [e a c ha hc,role a ha,role c hc,forward,forward,base a ha,base c hc]
    grind only

/-- Nonnegativity required above concerns physical entries of a table.
    Here it is obtained for the canonical display, with arbitrary flags. -/
theorem display_nonneg (flags : Flags E Act) (a : Act) :
    ∀ z ∈ Joint.table (records r a) (d10 r flags a), 0 ≤ z.1 ∧ 0 ≤ z.2 := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  refine ⟨(records r a).pos u hu,?_⟩
  change 0 ≤ d10 r flags a u.1
  rw [d10_read]
  cases flags a u.1
  · exact Rat.le_refl
  · exact accumulated_nonneg _ _ _ u.1.positive

end
end ATI.Reconstruction.HistoricalReversal.Process.Subdivision

namespace ATI.Reconstruction.HistoricalReversal.Process.WindowWitness
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof RootAuthority A
noncomputable section

/-- A normalized, same-two-case test of additivity. All three observations
    use the original probabilities. No subprobability calls are needed. -/
theorem normalized_failure :
    price [(1/2,6),(1/2,0)] = 2 ∧ price [(1/2,0),(1/2,15)] = 5 ∧
    price [(1/2,6+0),(1/2,0+15)] = 9 ∧ (2:Rat)+5 ≠ 9 := by
  decide +kernel

theorem valuation_anchor : Subdivision.Anchor Example.src price 0 1 :=
  (Subdivision.anchor_iff Example.src Check.original_consistent _ 0 1).mpr (certain _)

/-- Predictions, operative score, actual direction, and original calibration
    all exist in this one instance. Neither the facts nor the complete raw log
    force an additive representation of the operative direction. -/
theorem no_other_reader :
    ¬ ∃ V : Subdivision.Reader, Subdivision.Anchor Example.src V 0 1 ∧
      (∀ m, agency.present 0 m → Subdivision.Check V (Subdivision.delta Example.src 0 1)
        (display (agency.predicts 0 m))) ∧
      Value.Represents (team ()) 0 (fun m => V (display (agency.predicts 0 m))) := by
  rintro ⟨V,cal,h,actual⟩
  have no := Subdivision.normative_direction_necessary Example.src 0 trial
    Check.original_consistent (by rw [SixNine.datum]; decide +kernel) cal model_law h actual
    (m := risky) (c := sure) True.intro True.intro bad
  exact no ((causal 0 rfl).1 sure command.1)

theorem actual_is_calibrated :
    Subdivision.Anchor Example.src price 0 1 ∧
    Value.Represents (team ()) 0 (fun m => price (display (agency.predicts 0 m))) ∧
    (∀ y, fulfilled (actualAt y) ↔ jointContent Example.src y) ∧
    (∀ m, fulfilled (predictionAt m)) ∧
    EquivalentOn trial.represented (Permission.ruleNorm Example.src trial)
      (descentV Example.src trial) ∧
    ¬ BoundEquivalenceGoal Example.src trial team actualAt 0 () := by
  refine ⟨valuation_anchor,Value.included purpose 0,actual_goal,fun a z => (raw a z).2.2,
    (Permission.norm_equivalence Example.src trial Example.open_cut).2,?_⟩
  intro goal
  have ab := (adopted_equivalence_iff Example.src trial team actualAt 0 ()
    updated.content.adopted).mp goal risky sure True.intro True.intro
  rw [metering,metering] at ab
  have d : v sure < v risky := ab.mpr (by decide +kernel)
  revert d
  decide +kernel

end
end ATI.Reconstruction.HistoricalReversal.Process.WindowWitness
