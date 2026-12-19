import V3.T19OriginBalance
import V3.T19OriginPartition
import V3.T19FourExample
import V3.T19FourWitness
import V3.T19PureExamples

namespace ATI.Reconstruction.HistoricalReversal.Process.Origin
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied
noncomputable section
variable {S H I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (r : PreviewRound S E B X A)

/-- The order is obtained from the judgments. Calibration identifies the
    quantity on the issued process only. No score input equation is needed. -/
theorem merged_t19 (R : RootReadout S H I P E) (calls : S → H → H → Prop)
    (x : S) (gs : H → AdvancePurpose M) (read : S → O) (star : H)
    {L : Journal A} {c : A} {pastQ : B → Rat}
    (up : Self.Updated R gs read x star)
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (binds : Practical R calls x r L ((gs star).advances x))
    (done : Examined R calls x r L (M.present x) c)
    (dom : AdvanceDefinition.Conforms (gs star) x) (sel : M.selected x c)
    (base : SamePast r (M.present x) pastQ)
    {G : (A → Rat) → A} {v : A → Rat} (exec : Production r G v)
    (call : GeneralChoice.Uses G v c)
    {V : ATI.FourScore.Reader} (h : ATI.FourScore.Origin.Audit V) :
    R.N.ought R.x (Self.tokenDone R star) ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    fullHat r exec V resolved = prior r resolved c ∧
    remainder r exec c = 0 ∧
    (∀ m, M.present x m →
      remainder r exec m = fullHat r exec V resolved - prior r resolved m ∧
      0 ≤ remainder r exec m) ∧
    (∀ π : Law A, Applied.Supported (M.present x) π →
      returnQ r resolved π ≤ fullHat r exec V resolved ∧
      (returnQ r resolved π < fullHat r exec V resolved ↔
        ∃ z ∈ π.rows, 0 < z.2 ∧ prior r resolved z.1 < prior r resolved c)) := by
  obtain ⟨ought,_,_,top,_,_,mixing⟩ := pure_issued R calls x r gs read star up ok
    binds done dom sel (prefix_mean r base)
  have eq := calibrated r exec h resolved call
  refine ⟨ought,top,eq,issued_zero r exec call,?_,?_⟩
  · intro a ha
    have link := physical_balance r exec h call base top.1 ha
    refine ⟨link,?_⟩
    rw [link,eq]
    have le := top.2 a ha
    grind only
  · intro π inside
    rw [eq]
    exact ⟨(mixing π inside).1,(mixing π inside).2.1⟩
end
end ATI.Reconstruction.HistoricalReversal.Process.Origin
