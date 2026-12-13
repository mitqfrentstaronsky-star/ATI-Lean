import ATI.Reconstruction.PurposeT19Argmax
import ATI.Reconstruction.NormativePurpose
import ATI.Reconstruction.SEPProspectiveJudgment

/-! End-to-end conditional assembly. The historical T19 norm is derived by
T19's existing calculus. Its full Purpose object becomes a normative purpose,
is adopted by completed reflection, and receives the author-approved SE-p
prospective obligation. Selection needs actual compliance separately.
The weak-dominance audit must not use this conditional assembly as an
independent derivation of quantitative direction.
This does not derive the SE-p extension from the older T19, guarantee accurate
forecasts, or build a physical rational agent. -/
namespace ATI.Reconstruction.T19ProspectiveAssembly
open PurposeStructure

variable {State Root Index Point Event Token UptakeIndex UptakePoint : Type}
variable {A : Facts.Frame State Root Index Point}
variable {stateAt : Index → State} {horizon : Index → Prop}
variable (K : HistoricalClosure.Context A stateAt horizon Event)
variable (M : Model State Token State) (meaning : PurposeT19.RootMeaning K M)
variable (weight : Event → Nat)
variable (events : PaperI.FiniteMeasure.Enumeration
  (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
variable (positive : ∀ e,
  FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) e →
  Models.natCarrier.lt Models.natCarrier.zero (weight e))

local notation "Pstar" => PurposeT19.numericPurpose K M meaning Models.natCarrier weight events positive
local notation "reader" => (fun _ : Unit =>
  PurposeT19Argmax.fromNumeric K M meaning Models.natCarrier weight events positive)

/-- Uses the actual T19 derivation, not an assumed maximality conclusion. -/
theorem t19_to_adopted_prospective_norm
    (N : Normative.Layer State)
    (rules : T19.SourceRules A N (HistoricalClosure.achievementSpan K) stateAt horizon)
    (before after : State) (highest : D16.RootPossibilityNorm A N before)
    (roots : List (HistoricalClosure.Selected A stateAt horizon))
    (nonempty : roots ≠ []) (complete : ∀ r, r ∈ roots)
    (uptake : Facts.Frame State (Purpose M) UptakeIndex UptakePoint)
    (recognizes : State → Purpose M → Prop) (step : State → State → Prop)
    (recognized : recognizes before Pstar)
    (completed : ContentReflection.Completed uptake N
      (NormativePurpose.reflection M recognizes step) before after)
    (forecast : State → Unit → Token → List (Nat × State))
    (represented : State → Token → Prop) (selected : State → Token)
    (sep : SEPProspectiveJudgment.SEPClause reader N
      (fun y _ => uptake.operative y Pstar) forecast represented selected) :
    N.ought before (Pstar).target ∧ uptake.operative after Pstar ∧
    N.ought after (fun y => represented y (selected y) ∧ ∀ other,
      represented y other →
      SEPProspectiveJudgment.expected reader () (forecast y () other) ≤
      SEPProspectiveJudgment.expected reader () (forecast y () (selected y))) := by
  have derived := PurposeT19.numeric_target_derived K M meaning Models.natCarrier
    weight events positive before roots nonempty complete
  have required := T19.derivation_sound A N (HistoricalClosure.achievementSpan K)
    stateAt horizon rules before highest (Pstar).target derived
  let normative := NormativePurpose.ofRequired M N before Pstar required
  have operative : uptake.operative after Pstar :=
    NormativePurpose.recognized_norm_becomes_operative_purpose M N uptake recognizes
      step before after normative recognized completed
  refine ⟨required, operative, ?_⟩
  exact SEPProspectiveJudgment.obligation_preserves_maximal_content reader N
    (fun y _ => uptake.operative y Pstar) forecast represented selected sep after () operative

/-- Actual choice consequence needs compliance; an ought is not treated as fact. -/
theorem compliant_t19_reader_excludes_lower
    (forecast : Token → List (Nat × State)) (represented : Token → Prop)
    (selected higher lower : Token)
    (uses : SEPProspectiveJudgment.D7Uses
      (SEPProspectiveJudgment.purposeEvaluator reader) () forecast represented selected)
    (present : represented higher)
    (better : SEPProspectiveJudgment.expected reader () (forecast lower) <
      SEPProspectiveJudgment.expected reader () (forecast higher)) : selected ≠ lower :=
  SEPProspectiveJudgment.compliant_d7_excludes_lower reader () forecast represented
    selected higher lower uses present better

end ATI.Reconstruction.T19ProspectiveAssembly
