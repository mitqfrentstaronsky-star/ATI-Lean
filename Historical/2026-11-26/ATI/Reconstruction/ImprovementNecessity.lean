import ATI.Reconstruction.FirstOrderPolicyD7

/-! The front end of D7 policy formation. Accessibility records actual control
over a revision. Issuance is a decision event, not a definition in terms of
the absence of revisions. No scalar evaluator is used in this module. -/
namespace ATI.Reconstruction.ImprovementNecessity

universe u v

def AvailableStrictImprovement {Policy : Type u}
    (represented : Policy → Prop) (accessible : Policy → Policy → Prop)
    (advances : Policy → Policy → Prop) (current revised : Policy) : Prop :=
  accessible current revised ∧ represented current ∧ represented revised ∧
    advances revised current

def HasAvailableStrictImprovement {Policy : Type u}
    (represented : Policy → Prop) (accessible : Policy → Policy → Prop)
    (advances : Policy → Policy → Prop) (current : Policy) : Prop :=
  ∃ revised, AvailableStrictImprovement represented accessible advances current revised

/-- Full D7 excludes issuance of an inferior policy when a genuinely
accessible, represented strict advance remains. No finiteness is required.
The bare D7 strict clause is stronger than the accessibility-gated statement;
the policy-level corollary below is the explicit control-sensitive version. -/
theorem d7_issued_policy_has_no_accessible_strict_advance
    {Policy : Type u} {Outcome : Type v}
    {G : D7Action.Goal Outcome} {D : D7Action.Decision Policy Outcome}
    (full : D7Action.PurposeDominance G D)
    (accessible : Policy → Policy → Prop) (current : Policy)
    (issued : D.selected = current) :
    ¬ HasAvailableStrictImprovement D.represented accessible
      full.advances current := by
  rintro ⟨revised, _, current_rep, revised_rep, advance⟩
  exact (full.strict_direction revised current revised_rep current_rep advance) issued

/-- The policy-level core interface yields the same one-step exclusion.
The final marker is not defined as absence of an improvement. -/
theorem policy_core_final_has_no_accessible_strict_advance
    {Means : Type u} [Fintype Means]
    (accessible : FirstOrderPolicy.ChoicePolicy Means →
      FirstOrderPolicy.ChoicePolicy Means → Prop)
    (D : FirstOrderPolicy.PolicyDominanceCore accessible)
    (current : FirstOrderPolicy.ChoicePolicy Means) (final : D.final current) :
    ¬ HasAvailableStrictImprovement (fun _ => True) accessible
      D.advances current := by
  rintro ⟨revised, access, _, _, advance⟩
  exact D.strict_direction current revised final access advance

/-- In the policy-level D7 realization, a strictly advancing alternative
cannot be accessible from an issued final policy. This formalizes the control
boundary without claiming an external force actually exists. -/
theorem issued_strict_advance_inaccessible
    {Means : Type u} [Fintype Means]
    (accessible : FirstOrderPolicy.ChoicePolicy Means →
      FirstOrderPolicy.ChoicePolicy Means → Prop)
    (D : FirstOrderPolicy.PolicyDominanceCore accessible)
    (current revised : FirstOrderPolicy.ChoicePolicy Means)
    (final : D.final current) (advance : D.advances revised current) :
    ¬ accessible current revised := by
  intro access
  exact D.strict_direction current revised final access advance

/-- A trigger-specific, order-level revision ability. The trigger can be
supplied by a concrete representation; the capability itself mentions no
numeric evaluator or preferred policy. -/
structure StrictAdvanceRevisionCapability (Policy : Type u)
    (trigger represented : Policy → Prop)
    (accessible advances : Policy → Policy → Prop) where
  improve : ∀ current, trigger current →
    ∃ revised, AvailableStrictImprovement represented accessible advances
      current revised

/-- The existing numerical revision capability realizes the abstract
advance-level capability only after the explicit same-order fidelity bridge.
This does not define the D7 order numerically. -/
def numericalRevisionToStrictAdvance
    {Means : Type u} [Fintype Means] [DecidableEq Means]
    (feasible : Means → Prop) (q : Means → ℚ)
    (accessible : FirstOrderPolicy.ChoicePolicy Means →
      FirstOrderPolicy.ChoicePolicy Means → Prop)
    (C : FirstOrderPolicy.ImprovingRevisionCapability feasible q accessible)
    (D : FirstOrderPolicy.PolicyDominanceCore accessible)
    (F : FirstOrderPolicy.PolicyValueFidelityCore feasible accessible D q) :
    StrictAdvanceRevisionCapability (FirstOrderPolicy.ChoicePolicy Means)
      (fun current => FirstOrderPolicy.Supported current feasible ∧
        ∃ low high, feasible low ∧ feasible high ∧
          0 < current.weight low ∧ q low < q high)
      (fun current => FirstOrderPolicy.Supported current feasible)
      accessible D.advances where
  improve := by
    intro current opportunity
    obtain ⟨supported, low, high, low_ok, high_ok, positive, better⟩ := opportunity
    obtain ⟨revised, access, revised_supported, improvement⟩ :=
      C.improve current low high supported low_ok high_ok positive better
    exact ⟨revised, access, supported, revised_supported,
      F.improvement_advances current revised access supported
        revised_supported improvement⟩

/-- An autonomous formation process: `step` records actual revision, while
`issued` independently records that the procedure released an output.
The two capability clauses say that available improvements can be taken and
that an unblocked process can issue when it has no step left. -/
structure Formation (Policy : Type u) where
  represented : Policy → Prop
  accessible : Policy → Policy → Prop
  advances : Policy → Policy → Prop
  issued : Policy → Prop
  step : Policy → Policy → Prop
  step_sound : ∀ current revised, step current revised →
    AvailableStrictImprovement represented accessible advances current revised
  continue_if_available : ∀ current, represented current →
    HasAvailableStrictImprovement represented accessible advances current →
      ∃ revised, step current revised
  issue_if_stuck : ∀ current, represented current →
    (¬ ∃ revised, step current revised) → issued current

/-- Well-foundedness is oriented against an infinite ascending `step` chain:
the relation passed to `WellFounded` has the improved policy first. -/
theorem wellFounded_formation_reaches_issued_unimprovable
    {Policy : Type u} (F : Formation Policy)
    (wf : WellFounded (fun revised current => F.step current revised))
    (start : Policy) (represented_start : F.represented start) :
    ∃ finish, Relation.ReflTransGen F.step start finish ∧
      F.issued finish ∧
      ¬ HasAvailableStrictImprovement F.represented F.accessible
        F.advances finish := by
  have descend : ∀ current, Acc (fun revised prior => F.step prior revised) current →
      F.represented current →
      ∃ finish, Relation.ReflTransGen F.step current finish ∧
        F.issued finish ∧
        ¬ HasAvailableStrictImprovement F.represented F.accessible
          F.advances finish := by
    intro current acc
    induction acc with
    | intro current predecessors ih =>
      intro current_rep
      by_cases available : HasAvailableStrictImprovement
          F.represented F.accessible F.advances current
      · obtain ⟨next, step⟩ := F.continue_if_available current current_rep available
        obtain ⟨finish, path, issued, unavailable⟩ :=
          ih next step (F.step_sound current next step).2.2.1
        exact ⟨finish, Relation.ReflTransGen.head step path, issued, unavailable⟩
      · have no_step : ¬ ∃ next, F.step current next := by
          rintro ⟨next, step⟩
          exact available ⟨next, F.step_sound current next step⟩
        exact ⟨current, Relation.ReflTransGen.refl,
          F.issue_if_stuck current current_rep no_step, available⟩
  exact descend start (wf.apply start) represented_start

/-- Finiteness is required of the policy states themselves, not of the means
over which a probability distribution is defined. -/
theorem finite_policy_formation_reaches_issued_unimprovable
    {Policy : Type u} [Finite Policy] (F : Formation Policy)
    (irrefl : ∀ p, ¬ F.advances p p)
    (trans : ∀ a b c, F.advances a b → F.advances b c → F.advances a c)
    (start : Policy) (represented_start : F.represented start) :
    ∃ finish, Relation.ReflTransGen F.step start finish ∧
      F.issued finish ∧
      ¬ HasAvailableStrictImprovement F.represented F.accessible
        F.advances finish := by
  let relation : Policy → Policy → Prop := fun revised current =>
    F.advances revised current
  letI : IsIrrefl Policy relation := ⟨fun p h => irrefl p h⟩
  letI : IsTrans Policy relation := ⟨fun a b c hab hbc => trans a b c hab hbc⟩
  letI : IsStrictOrder Policy relation := ⟨⟩
  have wf_advance : WellFounded relation :=
    Set.wellFoundedOn_univ.mp (Set.finite_univ.wellFoundedOn)
  have wf_step : WellFounded (fun revised current => F.step current revised) :=
    wf_advance.mono (by
      intro revised current h
      exact (F.step_sound current revised h).2.2.2)
  exact wellFounded_formation_reaches_issued_unimprovable
    F wf_step start represented_start

end ATI.Reconstruction.ImprovementNecessity
