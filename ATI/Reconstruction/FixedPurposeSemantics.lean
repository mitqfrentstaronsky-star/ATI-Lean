import ATI.Reconstruction.D7Action

/-! Fixed target semantics for restarting the choice problem.
A target is held fixed before a decision. Its interpretation on represented
outcomes is distinct from its extension along a recorded history. This does
not posit additional real worlds. No optimality rule is introduced.

The diagnostic below is NOT another 6/9 choice model or a full T19 countermodel:
it checks loss of target information under restriction to an observation domain.
The final bridge uses an actual T19 derivation of ONE fixed claim, together with
D7's explicit means constraint. It does not prove that the derived target rejects
6; that obligation remains visible and is not inserted as a hidden source rule.
-/
namespace ATI.Reconstruction.FixedPurposeSemantics
universe u v i j o a

structure Target (Outcome : Type o) where
  achieves : Outcome → Prop

def Recorded {Outcome : Type o} {Index : Type i}
    (target : Target Outcome) (record : Index → Outcome) : Normative.Claim Index :=
  fun t => target.achieves (record t)

def SameTarget {Outcome : Type o} (left right : Target Outcome) : Prop :=
  ∀ outcome, left.achieves outcome ↔ right.achieves outcome

theorem same_target_preserves_record {Outcome : Type o} {Index : Type i}
    (left right : Target Outcome) (same : SameTarget left right) (record : Index → Outcome) :
    Normative.Equivalent (Recorded left record) (Recorded right record) :=
  fun t => same (record t)

/-- Target equivalence may be recovered from a record only when that record
covers the entire evaluation domain. Existing actual-history interfaces do not
provide this coverage. No such coverage is assumed in the decision bridge. -/
theorem record_equivalence_recovers_target_with_coverage
    {Outcome : Type o} {Index : Type i} (left right : Target Outcome)
    (record : Index → Outcome) (covers : ∀ outcome, ∃ t, record t = outcome)
    (same : Normative.Equivalent (Recorded left record) (Recorded right record)) :
    SameTarget left right := by
  intro outcome
  obtain ⟨t, ht⟩ := covers outcome
  exact ht ▸ same t

/-- Diagnostic goals, NOT definitions or derivations of P*. -/
def atLeastSix : Target Nat := ⟨fun n => 6 ≤ n⟩
def atLeastNine : Target Nat := ⟨fun n => 9 ≤ n⟩

/-- A pre-decision record, with no eventual choice filled in. -/
def observedPrefix : Unit → Nat := fun _ => 0

theorem same_record_does_not_mean_same_target :
    Normative.Equivalent (Recorded atLeastSix observedPrefix)
      (Recorded atLeastNine observedPrefix) ∧ ¬ SameTarget atLeastSix atLeastNine := by
  constructor
  · intro t
    change (6 ≤ 0) ↔ (9 ≤ 0)
    omega
  · intro same
    have bad := (same 6).mp (by change 6 ≤ 6; decide)
    change 9 ≤ 6 at bad
    omega

/-- Even a record containing eventual achievement of both targets need not
separate their meanings. The premise is a domain restriction, not a chosen
physical future and not a proposed model of P*'s decision. -/
theorem zero_nine_record_loses_distinction {Index : Type i} (record : Index → Nat)
    (range : ∀ t, record t = 0 ∨ record t = 9) :
    Normative.Equivalent (Recorded atLeastSix record) (Recorded atLeastNine record) := by
  intro t
  change (6 ≤ record t) ↔ (9 ≤ record t)
  rcases range t with zero | nine <;> omega

/-- No interpretation depending ONLY on the restricted claim can faithfully
recover arbitrary original target evaluation at 6. This pinpoints why an extra
semantic map cannot simply be appended after extensional collapse. -/
theorem no_recovery_from_record_alone :
    ¬ ∃ recover : Normative.Claim Unit → Nat → Prop,
      ∀ target : Target Nat, ∀ outcome,
        recover (Recorded target observedPrefix) outcome ↔ target.achieves outcome := by
  rintro ⟨recover, faithful⟩
  have equalClaims := Normative.equivalent_claims_equal _ _
    same_record_does_not_mean_same_target.1
  have low : recover (Recorded atLeastSix observedPrefix) 6 :=
    (faithful atLeastSix 6).mpr (by change 6 ≤ 6; decide)
  rw [equalClaims] at low
  have bad := (faithful atLeastNine 6).mp low
  change 9 ≤ 6 at bad
  omega

/-- ONE fixed T19-derived target, with its interpretation on the decision's
state domain retained. The target is not a function of the selected action. -/
structure Established {State : Type u} {Purpose : Type v} {Index : Type i}
    {Point : Type j} (A : Facts.Frame State Purpose Index Point)
    (W : Achievement.Span State Purpose Index) (stateAt : Index → State)
    (horizon : Index → Prop) where
  target : Target State
  derived : T19.Derives A W stateAt horizon target.achieves

/-- D7 decision for that SAME fixed target. `condition` is justified from its
achievement criterion. The source clause constrains actual selection, not merely
an independent normative-permission label. It does not guarantee achievement. -/
structure Governed {State : Type u} {Purpose : Type v} {Index : Type i}
    {Point : Type j} {A : Facts.Frame State Purpose Index Point}
    {W : Achievement.Span State Purpose Index} {stateAt : Index → State}
    {horizon : Index → Prop} (P : Established A W stateAt horizon)
    (Action : Type a) where
  decision : D7Action.Decision Action State
  condition : State → Prop
  necessary : ∀ outcome, P.target.achieves outcome → condition outcome
  dominance : condition (decision.predicted decision.selected)

/-- Infer the norm for the fixed target using the existing calculus. -/
theorem established_is_required {State : Type u} {Purpose : Type v} {Index : Type i}
    {Point : Type j} {A : Facts.Frame State Purpose Index Point}
    {W : Achievement.Span State Purpose Index} {stateAt : Index → State}
    {horizon : Index → Prop} (P : Established A W stateAt horizon)
    (N : Normative.Layer State) (rules : T19.SourceRules A N W stateAt horizon)
    (x : State) (highest : D16.RootPossibilityNorm A N x) : N.ought x P.target.achieves :=
  T19.derivation_sound A N W stateAt horizon rules x highest _ P.derived

/-- A sound self-description of actual selection: once a represented action
is proved to destroy this fixed purpose's necessary condition, it cannot be
this system's choice. No prediction of which action is selected is a premise. -/
theorem fixed_purpose_excludes_action {State : Type u} {Purpose : Type v} {Index : Type i}
    {Point : Type j} {A : Facts.Frame State Purpose Index Point}
    {W : Achievement.Span State Purpose Index} {stateAt : Index → State}
    {horizon : Index → Prop} {P : Established A W stateAt horizon} {Action : Type a}
    (D : Governed P Action) (action : Action)
    (destroys : ¬ D.condition (D.decision.predicted action)) :
    D.decision.selected ≠ action := by
  intro same
  exact destroys (same ▸ D.dominance)

/-- The genuine, existing T19 numeric conclusion has an Established instance.
No diagnostic target 'reach 9' is substituted for that conclusion. -/
def standingConclusion : Established StandingModel.agent
    (HistoricalClosure.achievementSpan StandingModel.context) id StandingModel.horizon where
  target := ⟨FiniteClosureContent.FullAmountReached
    (HistoricalClosure.closureFrame StandingModel.context)
    Models.natCarrier (fun _ => 1) StandingModel.events⟩
  derived := StandingModel.t19_numeric_norm 0

end ATI.Reconstruction.FixedPurposeSemantics
