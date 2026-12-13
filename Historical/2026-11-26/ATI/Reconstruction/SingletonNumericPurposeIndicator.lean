import ATI.Reconstruction.PurposeModel
import ATI.Reconstruction.SingletonFactualIndicator

/-!
An instance of the singleton/D10 bridge for the *existing* full numeric
purpose of `PurposeModel`, using exactly `StandingModel.agent.history.actual`.
This is a finite model witness, not a theorem that every adopted P* succeeds.
The standing model already specifies a successful actual history; in
particular, its `eligible` proof contains its own factual-possibility proof.
-/
namespace ATI.Reconstruction.SingletonNumericPurposeIndicator

open SingletonFactualIndicator

/-- The D10 episode is indexed by the complete T19 numeric purpose; its
trajectory is the standing agent's already-defined actual history. -/
def actualEpisode : PurposeLifecycle.Episode PurposeModel.numericPurpose where
  actual := StandingModel.agent.history.actual
  generated := StandingModel.context.generated ()

theorem only_root (p : Unit)
    (_ : Lifecycle.RootsOn StandingModel.agent id StandingModel.horizon p) : p = () := by
  cases p
  rfl

/-- In this particular model the eligible root is known to be `()`.
`StandingModel.eligible` itself uses the model's factual possibility witness;
therefore this proof is not a possibility-free derivation of self-content. -/
theorem self_content : Normative.Equivalent
    (Achievement.Realized StandingModel.agent.history
      (HistoricalClosure.achievementSpan StandingModel.context) ())
    (HistoricalRoots.JointRealization StandingModel.agent
      (HistoricalClosure.achievementSpan StandingModel.context)
      id StandingModel.horizon) := by
  intro x
  constructor
  · intro realized p _
    cases p
    exact realized
  · intro joint
    exact joint () StandingModel.eligible

/-- The standing witness refutes only the over-broad specialization that
generates a currently active root with factual-achievement content for *every*
T19 claim. Root conformance holds at state `0`; achievement does not. This
does not refute D16(ii), nor require P* to succeed at generation. -/
theorem standing_generation_rule_not_instantiated :
    ¬ DirectGeneration.Rule StandingModel.agent
      (fun p => Achievement.Realized StandingModel.agent.history
        (HistoricalClosure.achievementSpan StandingModel.context) p)
      (T19.Derives StandingModel.agent
        (HistoricalClosure.achievementSpan StandingModel.context)
        id StandingModel.horizon) 0 := by
  intro generate
  obtain ⟨p, _, same⟩ := generate (D16.RootConformance StandingModel.agent)
    T19.Derives.highest
  cases p
  have conforms : D16.RootConformance StandingModel.agent 0 := StandingModel.conforms 0
  have realized : StandingModel.goalContent 0 := (same 0).mpr conforms
  have tooEarly := (StandingModel.goal_content 0).mp realized
  omega

/-- The root's achievement content and the full numeric purpose have the
same target proposition on this model's state domain. This is target content
identity, not a new purpose object or a factual success witness. -/
theorem numeric_target_iff_root_content (x : Nat) :
    PurposeModel.numericPurpose.target x ↔ StandingModel.goalContent x := by
  have numeric := PurposeT19.numeric_target_iff_full_amount
    StandingModel.context PurposeModel.model PurposeModel.meaning Models.natCarrier
    (fun _ => 1) StandingModel.events PurposeModel.positive x
  have joint := DirectGeneration.joint_iff_amount
    StandingModel.agent id StandingModel.horizon StandingModel.context Models.natCarrier
    (fun _ => 1) StandingModel.events PurposeModel.positive x
  exact numeric.trans (joint.symm.trans (self_content x).symm)

theorem actual_episode_alignment :
    FactualEpisodeAlignment StandingModel.agent () PurposeModel.numericPurpose
      actualEpisode id := by
  refine ⟨?_, ?_, ?_⟩
  · intro time
    rfl
  · intro time
    change PurposeModel.numericPurpose.target (min time 2) ↔ min time 2 = 2
    rw [numeric_target_iff_root_content, StandingModel.goal_content]
    omega
  · intro time
    change (0 ≤ time) ↔ (0 ≤ time)
    rfl

/-- The existing actual history does not satisfy the numeric target at its
generation time. Content generation therefore cannot mean present success. -/
theorem numeric_target_not_reached_at_generation :
    ¬ PurposeModel.numericPurpose.target (actualEpisode.actual actualEpisode.generated) := by
  change ¬ PurposeModel.numericPurpose.target 0
  intro h
  have reached : 2 ≤ (0 : Nat) :=
    (StandingModel.goal_content 0).mp ((numeric_target_iff_root_content 0).mp h)
  omega

/-- The same unchanged history reaches that same target later, at time 2. -/
theorem numeric_target_reached_at_two :
    PurposeModel.numericPurpose.target (actualEpisode.actual 2) := by
  change PurposeModel.numericPurpose.target 2
  exact (numeric_target_iff_root_content 2).mpr
    ((StandingModel.goal_content 2).mpr (by omega))

theorem actual_root_possible_from_singleton : Facts.Possible StandingModel.agent () :=
  DirectGeneration.singleton_self_root_possible
    StandingModel.agent id StandingModel.horizon StandingModel.context 0 () only_root
    self_content

/-- The predicate-target route uses the *same* actual-history alignment.
Here that alignment still depends on `self_content`, hence on the standing
model's independently witnessed `eligible`; this is not a non-preloaded
general success theorem. -/
theorem actual_numeric_episode_possible : PurposeLifecycle.Possible actualEpisode :=
  singleton_predicate_target_possible StandingModel.agent id StandingModel.horizon
    StandingModel.context () PurposeModel.model PurposeModel.numericPurpose actualEpisode id
    only_root
    (fun x => PurposeT19.numeric_target_iff_joint_realization StandingModel.context
      PurposeModel.model PurposeModel.meaning Models.natCarrier (fun _ => 1)
      StandingModel.events PurposeModel.positive x)
    actual_episode_alignment

/-- A concrete model instance, not an unconditional result about all P* agents. -/
theorem actual_numeric_pstar_indicator_one :
    FactualPurposeQuantity.x actualEpisode = 1 := by
  simp [FactualPurposeQuantity.x, actual_numeric_episode_possible]

end ATI.Reconstruction.SingletonNumericPurposeIndicator
