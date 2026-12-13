import ATI.Reconstruction.ConcretePStarAgent
import ATI.Reconstruction.ReflectiveOptimization

/-!
The two layers are deliberately separate. A conditional branch is present
content of the agent's model, not an additional actual history. It represents
what D10's posterior quantity *would* be if its outcome were factual. A later
physical-realization theorem may compare such content with the one actual
`FactualPurposeQuantity.Q`; none is assumed here.
-/
namespace ATI.Reconstruction.RepresentedPStarOutcome

open FirstOrderPolicy

/-- A conditional case carries the Paper I interaction history represented
for the purpose's evaluation window. We use the same finite Nat-valued history
as ProspectivePhysicalM.S, then cast its measured amount to the rational
coordinates of OutcomeModel. -/
structure RepresentedPurposeCase
    {State Token Outcome : Type*}
    {M : PurposeStructure.Model State Token Outcome}
    (P : PurposeStructure.Purpose M) where
  representedAchieved : Bool
  System : Type
  Event : Type
  windowHistory : ATI.PaperI.ReaderIntegrated.MeasuredInteractionHistory System Event Nat

def RepresentedPurposeCase.representedM
    {State Token Outcome : Type*}
    {M : PurposeStructure.Model State Token Outcome}
    {P : PurposeStructure.Purpose M} (c : RepresentedPurposeCase P) : ℚ :=
  (c.windowHistory.M : ℚ)

/-- All prospective cases below concern this same complete D7 object. -/
abbrev RepresentedPStarCase :=
  RepresentedPurposeCase ConcretePStarAgent.numericPurpose

def representedIndicator (c : RepresentedPStarCase) : ℚ :=
  if c.representedAchieved then 1 else 0

/-- Representational D10 form `χ̂ · M̂` in the current local rational model.
This is NOT `FactualPurposeQuantity.Q` of a realized episode. -/
def representedPosteriorQ (c : RepresentedPStarCase) : ℚ :=
  representedIndicator c * c.representedM

theorem represented_achieved_Q_eq_M (c : RepresentedPStarCase)
    (h : c.representedAchieved = true) :
    representedPosteriorQ c = c.representedM := by
  simp [representedPosteriorQ, representedIndicator, h]

theorem represented_nonachievement_case_Q_eq_zero (c : RepresentedPStarCase)
    (h : c.representedAchieved = false) :
    representedPosteriorQ c = 0 := by
  simp [representedPosteriorQ, representedIndicator, h]

structure PStarSemanticBranch where
  probability : ℚ
  case : RepresentedPStarCase

/-- Q is derived from the represented achievement indicator and represented
window M; it is never supplied as a branch field. -/
def PStarSemanticBranch.q (b : PStarSemanticBranch) : ℚ :=
  representedPosteriorQ b.case

/-- A finite means-conditioned subjective distribution. The two constraints
are exactly what the existing raw `OutcomeModel` requires for projection. -/
structure PStarSemanticOutcomeModel (Means : Type*) where
  branches : Means → List PStarSemanticBranch
  nonnegative : ∀ m b, b ∈ branches m → 0 ≤ b.probability
  normalized : ∀ m, ((branches m).map PStarSemanticBranch.probability).sum = 1

def projectPStarOutcomeModel {Means : Type*}
    (semantic : PStarSemanticOutcomeModel Means) : OutcomeModel Means where
  branches := fun m => (semantic.branches m).map fun b => (b.probability, b.q)
  nonnegative := by
    intro m p q hpq
    obtain ⟨b, hb, hpair⟩ := List.mem_map.mp hpq
    have hp : b.probability = p := congrArg Prod.fst hpair
    exact hp ▸ semantic.nonnegative m b hb
  normalized := by
    intro m
    simpa [List.map_map, Function.comp_def] using semantic.normalized m

/-- Agreement with the raw numerical projection only. This is not a proof
that the represented achievement status or M estimate faithfully denotes P*. -/
def PStarProjectionAgreement {Means : Type*}
    (raw : OutcomeModel Means) (semantic : PStarSemanticOutcomeModel Means) : Prop :=
  raw = projectPStarOutcomeModel semantic

theorem qhat_eq_expected_represented_pstar_Q
    {Means : Type*} [Fintype Means] [DecidableEq Means]
    (V : PureQEvaluator) (raw : OutcomeModel Means)
    (semantic : PStarSemanticOutcomeModel Means)
    (hfid : PStarProjectionAgreement raw semantic) (m : Means) :
    qhat V raw m =
      ((semantic.branches m).map fun b =>
        b.probability * representedPosteriorQ b.case).sum := by
  subst raw
  rw [qhat_eq_conditional_expectedQ]
  simp [projectPStarOutcomeModel, PStarSemanticBranch.q,
    List.map_map, Function.comp_def]

theorem qhat_eq_expected_represented_indicator_times_M
    {Means : Type*} [Fintype Means] [DecidableEq Means]
    (V : PureQEvaluator) (raw : OutcomeModel Means)
    (semantic : PStarSemanticOutcomeModel Means)
    (hfid : PStarProjectionAgreement raw semantic) (m : Means) :
    qhat V raw m =
      ((semantic.branches m).map fun b =>
        b.probability *
          (representedIndicator b.case * b.case.representedM)).sum := by
  simpa only [representedPosteriorQ] using
    qhat_eq_expected_represented_pstar_Q V raw semantic hfid m

/-- Finite current-model expectation in D24 algebraic form. Recognized
feasibility, O-FC/L-OS, and full local numerical-representation fidelity are
not certified by this definition; it is not omniscient factual future M. -/
def ProspectiveJ {Means : Type*}
    (V : PureQEvaluator) (semantic : PStarSemanticOutcomeModel Means)
    (m : Means) : ℝ :=
  (qhat V (projectPStarOutcomeModel semantic) m : ℝ)

theorem ProspectiveJ_eq_expected_represented_PStarQ
    {Means : Type*} [Fintype Means] [DecidableEq Means]
    (V : PureQEvaluator) (semantic : PStarSemanticOutcomeModel Means)
    (m : Means) :
    ProspectiveJ V semantic m =
      (((semantic.branches m).map fun b =>
        b.probability * representedPosteriorQ b.case).sum : ℝ) := by
  exact congrArg (fun q : ℚ => (q : ℝ))
    (qhat_eq_expected_represented_pstar_Q V
      (projectPStarOutcomeModel semantic) semantic rfl m)

/-- On the successful closure domain, the existing evaluator reads the
conditional expectation of Paper I M directly from the represented histories. -/
theorem ProspectiveJ_eq_expected_window_M_of_achieved
    {Means : Type*} [Fintype Means] [DecidableEq Means]
    (V : PureQEvaluator) (semantic : PStarSemanticOutcomeModel Means)
    (m : Means)
    (achieved : ∀ b ∈ semantic.branches m, b.case.representedAchieved = true) :
    ProspectiveJ V semantic m =
      (((semantic.branches m).map fun b =>
        b.probability * (b.case.windowHistory.M : ℚ)).sum : ℝ) := by
  rw [ProspectiveJ_eq_expected_represented_PStarQ]
  apply congrArg (fun xs : List ℚ => (xs.sum : ℝ))
  apply List.map_congr_left
  intro b hb
  rw [represented_achieved_Q_eq_M b.case (achieved b hb)]
  rfl

theorem J_eq_ProspectiveJ
    {State Means : Type*} [Fintype Means] [DecidableEq Means]
    (V : PureQEvaluator) (raw : State → OutcomeModel Means)
    (semantic : State → PStarSemanticOutcomeModel Means)
    (hfid : ∀ s, PStarProjectionAgreement (raw s) (semantic s))
    (s : State) (m : Means) :
    ReflectiveOptimization.J V raw s m = ProspectiveJ V (semantic s) m := by
  change (qhat V (raw s) m : ℝ) =
    (qhat V (projectPStarOutcomeModel (semantic s)) m : ℝ)
  rw [hfid s]

/-- Solvers may have different computational estimates, but none owns a
second semantic objective. Consistency is an explicit algorithm hypothesis. -/
structure Estimator (State Means : Type*) where
  estimate : Nat → State → Means → ℝ

def ConsistentWithProspectiveJ {State Means : Type*}
    (V : PureQEvaluator) (semantic : State → PStarSemanticOutcomeModel Means)
    (E : Estimator State Means) : Prop :=
  ∀ s m, Filter.Tendsto (fun n => E.estimate n s m) Filter.atTop
    (nhds (ProspectiveJ V (semantic s) m))

theorem consistent_estimators_same_limit
    {State Means : Type*}
    (V : PureQEvaluator) (semantic : State → PStarSemanticOutcomeModel Means)
    (E₁ E₂ : Estimator State Means)
    (h₁ : ConsistentWithProspectiveJ V semantic E₁)
    (h₂ : ConsistentWithProspectiveJ V semantic E₂)
    (s : State) (m : Means) :
    Filter.Tendsto (fun n => E₁.estimate n s m - E₂.estimate n s m)
      Filter.atTop (nhds (0 : ℝ)) := by
  simpa only [sub_self] using (h₁ s m).sub (h₂ s m)

/-- The common exact argmax set is a description of the one current-model
`ProspectiveJ`, not an additional normative objective or a tie breaker. -/
def ProspectiveArgMax {Means : Type*}
    (V : PureQEvaluator) (semantic : PStarSemanticOutcomeModel Means)
    (candidates : Finset Means) : Set Means :=
  {m | m ∈ candidates ∧
    ∀ other ∈ candidates, ProspectiveJ V semantic other ≤ ProspectiveJ V semantic m}

theorem exact_estimate_argmax_eq_prospective_argmax
    {Means : Type*} (V : PureQEvaluator)
    (semantic : PStarSemanticOutcomeModel Means)
    (candidates : Finset Means) (estimate : Means → ℝ)
    (exact : ∀ m ∈ candidates, estimate m = ProspectiveJ V semantic m) :
    {m | m ∈ candidates ∧ ∀ other ∈ candidates, estimate other ≤ estimate m} =
      ProspectiveArgMax V semantic candidates := by
  ext m
  constructor
  · rintro ⟨hm, hmax⟩
    refine ⟨hm, ?_⟩
    intro other ho
    rw [← exact other ho, ← exact m hm]
    exact hmax other ho
  · rintro ⟨hm, hmax⟩
    refine ⟨hm, ?_⟩
    intro other ho
    rw [exact other ho, exact m hm]
    exact hmax other ho

end ATI.Reconstruction.RepresentedPStarOutcome
