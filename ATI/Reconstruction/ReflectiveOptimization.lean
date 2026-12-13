import ATI.Reconstruction.D7Action
import ATI.Reconstruction.FirstOrderPolicy
import ATI.Reconstruction.FrontierNonAnticipation
import Mathlib.Topology.Instances.Real.Lemmas

/-! Algorithms for a fixed current epistemic model of the one factual P* Q.
`J` is only the real-valued view of the existing conditional `qhat`. Search
scores and bounds are computational representations, never new evaluands. -/
namespace ATI.Reconstruction.ReflectiveOptimization

open Filter FirstOrderPolicy
open scoped Topology

universe u v w

variable {State : Type u} {Means : Type v}

/-- A state-indexed fixed conditional outcome model. Its means are the
existing action-conditioned means of `OutcomeModel`, not new policies. -/
def J (V : PureQEvaluator) (model : State → OutcomeModel Means)
    (s : State) (m : Means) : ℝ :=
  (qhat V (model s) m : ℝ)

theorem J_eq_qhat (V : PureQEvaluator)
    (model : State → OutcomeModel Means) (s : State) (m : Means) :
    J V model s m = (qhat V (model s) m : ℝ) := rfl

abbrev IsAct (State : Type u) (Means : Type v) := State → Means → Prop
abbrev IsReflect (State : Type u) (Means : Type v) := State → Means → Prop

/-- Existing pure-Q calibration/mixture theorem gives the conditional
expectation formula. `OutcomeModel` does not itself carry a proof that its
branch Q entries represent the full `numericPurpose`; that identity remains
an explicit representation-fidelity obligation at each instantiation. -/
theorem J_eq_expected_Qstar [Fintype Means] [DecidableEq Means]
    (V : PureQEvaluator)
    (model : State → OutcomeModel Means) (s : State) (m : Means) :
    J V model s m =
      ((((model s).branches m).map (fun pair => pair.1 * pair.2)).sum : ℚ) := by
  exact congrArg (fun z : ℚ => (z : ℝ))
    (qhat_eq_conditional_expectedQ V (model s) m)

/-- ACT/REFLECT are predicates on the same means type. Admission is conditional
on the existing represented-feasibility evidence, not on the label. -/
theorem reflection_is_admissible_means
    (C : PStarCompleteEstimate Means)
    (IsReflect : State → Means → Prop) (s : State) (m : Means)
    (classification_faithful : ∀ r, IsReflect s r → C.representedFeasible r)
    (reflected : IsReflect s m) :
    C.representedFeasible m := classification_faithful m reflected

/-- A finite nonempty class has a best represented value. -/
def classValue (objective : State → Means → ℝ) (s : State)
    (xs : Finset Means) (nonempty : xs.Nonempty) : ℝ :=
  xs.sup' nonempty (objective s)

/-- Strict class comparison excludes an ACT selection under full D7, provided
the same P*-owned ordering is used by that decision. This bridge is explicit. -/
theorem strictly_reflect_if_reflection_value_greater
    {Outcome : Type w} [DecidableEq Means]
    (objective : State → Means → ℝ) (s : State)
    (acts refs : Finset Means) (ha : acts.Nonempty) (hr : refs.Nonempty)
    (IsReflect : State → Means → Prop)
    (refs_reflect : ∀ r, r ∈ refs → IsReflect s r)
    (D : ATI.Reconstruction.D7Action.Decision Means Outcome)
    (G : ATI.Reconstruction.D7Action.Goal Outcome)
    (full : ATI.Reconstruction.D7Action.PurposeDominance G D)
    (represented : ∀ m, m ∈ acts ∪ refs → D.represented m)
    (selected : D.selected ∈ acts ∪ refs)
    (sameOrder : ∀ higher lower, D.represented higher → D.represented lower →
      objective s lower < objective s higher → full.advances higher lower)
    (greater : classValue objective s acts ha < classValue objective s refs hr) :
    IsReflect s D.selected := by
  rcases Finset.mem_union.mp selected with inAct | inRef
  · obtain ⟨r, rmem, rvalue⟩ := Finset.exists_mem_eq_sup' hr (objective s)
    have lower : objective s D.selected ≤ classValue objective s acts ha :=
      Finset.le_sup' (objective s) inAct
    have better : objective s D.selected < objective s r := by
      rw [show classValue objective s refs hr = objective s r from rvalue] at greater
      exact lt_of_le_of_lt lower greater
    have excluded := full.strict_direction r D.selected
      (represented r (Finset.mem_union_right acts rmem))
      (represented D.selected selected)
      (sameOrder r D.selected
        (represented r (Finset.mem_union_right acts rmem))
        (represented D.selected selected) better)
    exact False.elim (excluded rfl)
  · exact refs_reflect D.selected inRef

theorem strictly_act_if_action_value_greater
    {Outcome : Type w} [DecidableEq Means]
    (objective : State → Means → ℝ) (s : State)
    (acts refs : Finset Means) (ha : acts.Nonempty) (hr : refs.Nonempty)
    (IsAct : State → Means → Prop)
    (acts_act : ∀ a, a ∈ acts → IsAct s a)
    (D : ATI.Reconstruction.D7Action.Decision Means Outcome)
    (G : ATI.Reconstruction.D7Action.Goal Outcome)
    (full : ATI.Reconstruction.D7Action.PurposeDominance G D)
    (represented : ∀ m, m ∈ acts ∪ refs → D.represented m)
    (selected : D.selected ∈ acts ∪ refs)
    (sameOrder : ∀ higher lower, D.represented higher → D.represented lower →
      objective s lower < objective s higher → full.advances higher lower)
    (greater : classValue objective s refs hr < classValue objective s acts ha) :
    IsAct s D.selected := by
  rcases Finset.mem_union.mp selected with inAct | inRef
  · exact acts_act D.selected inAct
  · obtain ⟨a, amem, avalue⟩ := Finset.exists_mem_eq_sup' ha (objective s)
    have lower : objective s D.selected ≤ classValue objective s refs hr :=
      Finset.le_sup' (objective s) inRef
    have better : objective s D.selected < objective s a := by
      rw [show classValue objective s acts ha = objective s a from avalue] at greater
      exact lt_of_le_of_lt lower greater
    have excluded := full.strict_direction a D.selected
      (represented a (Finset.mem_union_left refs amem))
      (represented D.selected selected)
      (sameOrder a D.selected
        (represented a (Finset.mem_union_left refs amem))
        (represented D.selected selected) better)
    exact False.elim (excluded rfl)

/- D7 does not resolve ties. Neither strict theorem has an equality branch. -/

/-- Sound numerical enclosures of the same `J`; bounds are algorithm data. -/
structure JBounds (objective : State → Means → ℝ) where
  lower : State → Means → ℝ
  upper : State → Means → ℝ
  lower_sound : ∀ s m, lower s m ≤ objective s m
  upper_sound : ∀ s m, objective s m ≤ upper s m

def CertifiedWinner {objective : State → Means → ℝ}
    (B : JBounds objective) (s : State) (candidates : Finset Means)
    (winner : Means) : Prop :=
  winner ∈ candidates ∧
    ∀ m ∈ candidates, m ≠ winner → B.upper s m < B.lower s winner

theorem certifiedWinner_strictly_optimal
    {objective : State → Means → ℝ} (B : JBounds objective)
    (s : State) (candidates : Finset Means) (winner : Means)
    (h : CertifiedWinner B s candidates winner) :
    ∀ m ∈ candidates, m ≠ winner → objective s m < objective s winner := by
  intro m hm different
  exact lt_of_le_of_lt (B.upper_sound s m)
    (lt_of_lt_of_le (h.2 m hm different) (B.lower_sound s winner))

/-- Existing FNA already absorbs each actual object-level discovery into the
realized historical frontier. No frontier value is postulated. -/
def FrontierClosed {Agent Referent : Type}
    (F : FrontierNonAnticipation.Frame Agent Referent)
    (agent : Agent) (t : Nat) : Prop :=
  ∀ k, F.objectLevelDisc agent t k →
    k ≤ HistoricalFrontier.HistoricalFrontier F.frontier agent t

theorem frontier_closed {Agent Referent : Type}
    (F : FrontierNonAnticipation.Frame Agent Referent)
    (agent : Agent) (t : Nat) : FrontierClosed F agent t := by
  intro k discovered
  exact FrontierNonAnticipation.object_disc_le_frontier F agent t k discovered

/-- A refinement event records only temporal succession and which cuts were
actually discovered; its `recorded` field is representation fidelity. -/
structure RefineTransition {Agent Referent : Type}
    (F : FrontierNonAnticipation.Frame Agent Referent)
    (agent : Agent) (before after : Nat) where
  precedes : before ≤ after
  discovered : Nat → Prop
  recorded : ∀ k, discovered k → F.objectLevelDisc agent after k

theorem refinement_preserves_frontier_closed {Agent Referent : Type}
    (F : FrontierNonAnticipation.Frame Agent Referent)
    (agent : Agent) (before after : Nat)
    (_ : FrontierClosed F agent before)
    (_ : RefineTransition F agent before after) :
    FrontierClosed F agent after := frontier_closed F agent after

theorem refinement_absorbs_discovery {Agent Referent : Type}
    (F : FrontierNonAnticipation.Frame Agent Referent)
    (agent : Agent) (before after k : Nat)
    (transition : RefineTransition F agent before after)
    (found : transition.discovered k) :
    k ≤ HistoricalFrontier.HistoricalFrontier F.frontier agent after :=
  frontier_closed F agent after k (transition.recorded k found)

/-- Branch-and-bound's surviving-candidate test. -/
def CanStillWin {objective : State → Means → ℝ}
    (B : JBounds objective) (s : State) (candidates : Finset Means)
    (m : Means) : Prop :=
  m ∈ candidates ∧
    ∀ incumbent ∈ candidates, B.lower s incumbent ≤ B.upper s m

theorem prune_if_upper_below_incumbent_lower
    {objective : State → Means → ℝ} (B : JBounds objective)
    (s : State) (m incumbent : Means)
    (h : B.upper s m < B.lower s incumbent) :
    objective s m < objective s incumbent :=
  lt_of_le_of_lt (B.upper_sound s m)
    (lt_of_lt_of_le h (B.lower_sound s incumbent))

theorem pruned_candidate_cannot_be_strict_winner
    {objective : State → Means → ℝ} (B : JBounds objective)
    (s : State) (candidates : Finset Means) (m incumbent : Means)
    (hi : incumbent ∈ candidates)
    (h : B.upper s m < B.lower s incumbent) :
    ¬ CanStillWin B s candidates m := by
  intro survives
  exact (not_le_of_gt h) (survives.2 incumbent hi)

/-- Greedy VOC is a difference of evaluations of the same factual P* target. -/
def VOC (objective : State → Means → ℝ)
    (s : State) (reflect act : Means) : ℝ :=
  objective s reflect - objective s act

theorem voc_pos_iff_reflection_has_higher_Qprior
    (objective : State → Means → ℝ) (s : State) (r a : Means) :
    0 < VOC objective s r a ↔ objective s a < objective s r := by
  simp [VOC, sub_pos]

def GreedyVOC (objective : State → Means → ℝ) (s : State)
    (refs : Finset Means) (act reflect : Means) : Prop :=
  reflect ∈ refs ∧
    ∀ r ∈ refs, VOC objective s r act ≤ VOC objective s reflect act

/-- Residual-aware truncation never silently sets the uncomputed tail to 0. -/
structure ResidualBounds (objective : State → Means → ℝ) (Frontier : Type w) where
  truncated : State → Frontier → Means → ℝ
  tailLower : State → Frontier → Means → ℝ
  tailUpper : State → Frontier → Means → ℝ
  lower_sound : ∀ s f m, truncated s f m + tailLower s f m ≤ objective s m
  upper_sound : ∀ s f m, objective s m ≤ truncated s f m + tailUpper s f m

def ResidualBounds.toJBounds {objective : State → Means → ℝ}
    {Frontier : Type w} (R : ResidualBounds objective Frontier)
    (f : Frontier) : JBounds objective where
  lower := fun s m => R.truncated s f m + R.tailLower s f m
  upper := fun s m => R.truncated s f m + R.tailUpper s f m
  lower_sound := fun s m => R.lower_sound s f m
  upper_sound := fun s m => R.upper_sound s f m

theorem ra_mpc_certified_choice_sound
    {objective : State → Means → ℝ} {Frontier : Type w}
    (R : ResidualBounds objective Frontier) (f : Frontier)
    (s : State) (candidates : Finset Means) (winner : Means)
    (certificate : CertifiedWinner (R.toJBounds f) s candidates winner) :
    ∀ m ∈ candidates, m ≠ winner → objective s m < objective s winner :=
  certifiedWinner_strictly_optimal (R.toJBounds f) s candidates winner certificate

/-- MCTS/UCB scores schedule computation only. They are not `J` and cannot
appear in a certified final-execution theorem. -/
structure SearchScheduler (State : Type u) (Means : Type v) where
  estimate : Nat → State → Means → ℝ
  searchScore : Nat → State → Means → ℝ
  chooseNextToSample : Nat → State → Finset Means → Means
  sampled_mem : ∀ n s candidates, candidates.Nonempty →
    chooseNextToSample n s candidates ∈ candidates

/-- Final execution consumes a `J`-bound certificate, never a search score. -/
def chooseMeansToExecute {objective : State → Means → ℝ}
    (B : JBounds objective) (s : State) (candidates : Finset Means)
    (certified : {m : Means // CertifiedWinner B s candidates m}) : Means :=
  certified.1

theorem chooseMeansToExecute_sound {objective : State → Means → ℝ}
    (B : JBounds objective) (s : State) (candidates : Finset Means)
    (certified : {m : Means // CertifiedWinner B s candidates m}) :
    ∀ m ∈ candidates, m ≠ chooseMeansToExecute B s candidates certified →
      objective s m < objective s (chooseMeansToExecute B s candidates certified) :=
  certifiedWinner_strictly_optimal B s candidates certified.1 certified.2

/-- With finitely many candidates and a unique strict `J` winner, pointwise
convergence of both bound sequences yields one common finite certificate
stage. No separate numerical gap or computable stopping time is assumed. -/
theorem finite_certification_complete
    {M : Type v} [Fintype M]
    (objective : M → ℝ) (lower upper : ℕ → M → ℝ)
    (winner : M)
    (lower_converges : ∀ m, Tendsto (fun n => lower n m) atTop (𝓝 (objective m)))
    (upper_converges : ∀ m, Tendsto (fun n => upper n m) atTop (𝓝 (objective m)))
    (unique : ∀ m, m ≠ winner → objective m < objective winner) :
    ∃ N, ∀ m, m ≠ winner → upper N m < lower N winner := by
  have each (m : M) :
      ∀ᶠ n : ℕ in atTop, m ≠ winner → upper n m < lower n winner := by
    by_cases different : m = winner
    · subst m
      exact Filter.Eventually.of_forall (fun _ h => False.elim (h rfl))
    · exact (Filter.Tendsto.eventually_lt (upper_converges m)
        (lower_converges winner) (unique m different)).mono
        (fun _ improvement _ => improvement)
  have all : ∀ᶠ n : ℕ in atTop,
      ∀ m : M, m ≠ winner → upper n m < lower n winner :=
    Filter.eventually_all.mpr each
  exact all.exists

/-- Sound enclosures turn the finite separating stage into the same strict
winner certificate used by branch-and-bound and residual-aware MPC. -/
theorem finite_certification_yields_certified_winner
    {M : Type v} [Fintype M] [DecidableEq M]
    (objective : M → ℝ) (lower upper : ℕ → M → ℝ)
    (lower_sound : ∀ n m, lower n m ≤ objective m)
    (upper_sound : ∀ n m, objective m ≤ upper n m)
    (winner : M)
    (lower_converges : ∀ m, Tendsto (fun n => lower n m) atTop (𝓝 (objective m)))
    (upper_converges : ∀ m, Tendsto (fun n => upper n m) atTop (𝓝 (objective m)))
    (unique : ∀ m, m ≠ winner → objective m < objective winner) :
    ∃ N, CertifiedWinner
      ({ lower := fun (_ : Unit) m => lower N m
         upper := fun (_ : Unit) m => upper N m
         lower_sound := fun _ m => lower_sound N m
         upper_sound := fun _ m => upper_sound N m } :
        JBounds (fun (_ : Unit) m => objective m))
      () Finset.univ winner := by
  obtain ⟨N, gap⟩ := finite_certification_complete
    objective lower upper winner lower_converges upper_converges unique
  exact ⟨N, Finset.mem_univ winner, fun m _ different => gap m different⟩

end ATI.Reconstruction.ReflectiveOptimization
