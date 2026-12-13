import ATI.Reconstruction.FrontierSafeCertificate

/-!
  A first concrete frontier-safe certificate rule.

  This is a finite additive semantic model.  It uses no remote probability or
  expected-M prediction.  The decomposition of the factual P* amount is kept
  as a separate semantic condition from the frontier-safe evidence.
-/
namespace ATI.Reconstruction.ConservativeReflection

open ATI.Reconstruction.FrontierSafeCertificate

/-! ### Finite continuation traces

These are deliberately factual objects, not prospective scores.  A trace is a
finite list of interactions and its amount is the non-negative sum of their
magnitudes.  The embedding carries a structural decomposition witness; no
amount inequality is supplied as a field.
-/
structure ContinuationTrace (Event : Type) where
  events : List Event
  nodup : events.Nodup

def traceAmount {Event : Type} (magnitude : Event → Nat)
    (τ : ContinuationTrace Event) : Nat :=
  (τ.events.map magnitude).sum

private theorem list_sum_append (xs ys : List Nat) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

structure ContinuationEmbedding {Event : Type} [DecidableEq Event]
    (magnitude : Event → Nat)
    (actTrace reflectTrace : ContinuationTrace Event) where
  embed : Event → Event
  preservesMembership : ∀ e, e ∈ actTrace.events → embed e ∈ reflectTrace.events
  injectiveOnAct : ∀ e₁ e₂,
    e₁ ∈ actTrace.events → e₂ ∈ actTrace.events →
      embed e₁ = embed e₂ → e₁ = e₂
  preservesMagnitude : ∀ e, e ∈ actTrace.events →
    magnitude (embed e) = magnitude e
  decomposition : ∃ extra : List Event,
    reflectTrace.events = actTrace.events.map embed ++ extra

theorem continuation_embedding_nonloss
    {Event : Type} [DecidableEq Event]
    (magnitude : Event → Nat)
    (actTrace reflectTrace : ContinuationTrace Event)
    (E : ContinuationEmbedding magnitude actTrace reflectTrace) :
    traceAmount magnitude actTrace ≤ traceAmount magnitude reflectTrace := by
  rcases E.decomposition with ⟨extra, hdecomp⟩
  unfold traceAmount
  rw [hdecomp, List.map_append, list_sum_append]
  have hmap : (actTrace.events.map E.embed).map magnitude =
      actTrace.events.map magnitude := by
    simpa [List.map_map, Function.comp_def] using
      (List.map_congr_left (l := actTrace.events)
        (f := magnitude ∘ E.embed) (g := magnitude)
        (fun e he => E.preservesMagnitude e he))
  rw [hmap]
  exact Nat.le_add_right _ _

/-! A strict extension adds one positive event outside the ACT image. -/
structure StrictExtension {Event : Type} [DecidableEq Event]
    (magnitude : Event → Nat)
    (actTrace reflectTrace : ContinuationTrace Event)
  extends ContinuationEmbedding magnitude actTrace reflectTrace where
  extraEvent : Event
  extra_mem : extraEvent ∈ reflectTrace.events
  extra_not_in_image : ∀ e, e ∈ actTrace.events → embed e ≠ extraEvent
  extra_positive : 0 < magnitude extraEvent
  extra_decomposition : ∃ before after : List Event,
    reflectTrace.events = actTrace.events.map embed ++ before ++
      extraEvent :: after

/-! The strict theorem is stated separately; it exposes the exact additive
    condition needed for strictness without adding a numeric amount field. -/
theorem strict_extension_gain
    {Event : Type} [DecidableEq Event]
    (magnitude : Event → Nat)
    (actTrace reflectTrace : ContinuationTrace Event)
    (E : StrictExtension magnitude actTrace reflectTrace)
    :
    traceAmount magnitude actTrace < traceAmount magnitude reflectTrace := by
  rcases E.extra_decomposition with ⟨before, after, hdecomp⟩
  unfold traceAmount
  rw [hdecomp, List.map_append, List.map_append, list_sum_append,
    list_sum_append, List.map_cons, List.sum_cons]
  have hmap : (actTrace.events.map E.embed).map magnitude =
      actTrace.events.map magnitude := by
    simpa [List.map_map, Function.comp_def] using
      (List.map_congr_left (l := actTrace.events)
        (f := magnitude ∘ E.embed) (g := magnitude)
        (fun e he => E.preservesMagnitude e he))
  rw [hmap]
  have hpos := E.extra_positive
  omega

structure ConservativeReflection (Agent Action Referent : Type) where
  evidence : SafeEvidence Agent Action Referent
  proposedCut : Nat
  currentFrontier : Nat
  extendsBeyondCurrent : currentFrontier < proposedCut
  continuationPreserving : Prop
  currentRangeAct : Nat
  currentRangeReflect : Nat
  currentRangeNonLoss : currentRangeAct ≤ currentRangeReflect
  actContinuation : Nat
  reflectContinuation : Nat
  continuationNonLoss : actContinuation ≤ reflectContinuation
  strictAdded : Nat
  factAmountAct : Nat
  factAmountReflect : Nat
  factAmountAct_decomp : factAmountAct = currentRangeAct + actContinuation
  factAmountReflect_decomp :
    factAmountReflect = currentRangeReflect + reflectContinuation + strictAdded

/-! The original witness is intentionally retained as a semantic/factual
    witness.  Its numeric `continuationNonLoss` is not itself a
    frontier-safe certificate and is not claimed to be derived from ATI. -/

structure CommonPrefix (Event : Type) where
  trace : ContinuationTrace Event

structure BranchTrace (Event : Type) where
  base : ContinuationTrace Event
  continuation : ContinuationTrace Event

def branchAmount {Event : Type} (magnitude : Event → Nat)
    (B : BranchTrace Event) : Nat :=
  traceAmount magnitude B.base + traceAmount magnitude B.continuation

theorem common_prefix_equal_amount
    {Event : Type} (magnitude : Event → Nat)
    (P : CommonPrefix Event) :
    traceAmount magnitude P.trace = traceAmount magnitude P.trace := rfl

theorem branch_embedding_weak_dominance
    {Event : Type} [DecidableEq Event]
    (magnitude : Event → Nat) (P : CommonPrefix Event)
    (actContinuation reflectContinuation : ContinuationTrace Event)
    (E : ContinuationEmbedding magnitude actContinuation reflectContinuation) :
    branchAmount magnitude
        { base := P.trace, continuation := actContinuation } ≤
      branchAmount magnitude
        { base := P.trace, continuation := reflectContinuation } := by
  unfold branchAmount
  have h := continuation_embedding_nonloss magnitude actContinuation
    reflectContinuation E
  simpa using Nat.add_le_add_left h (traceAmount magnitude P.trace)

theorem branch_strict_extension_dominance
    {Event : Type} [DecidableEq Event]
    (magnitude : Event → Nat) (P : CommonPrefix Event)
    (actContinuation reflectContinuation : ContinuationTrace Event)
    (E : StrictExtension magnitude actContinuation reflectContinuation) :
    branchAmount magnitude
        { base := P.trace, continuation := actContinuation } <
      branchAmount magnitude
        { base := P.trace, continuation := reflectContinuation } := by
  unfold branchAmount
  have h := strict_extension_gain magnitude actContinuation reflectContinuation E
  simpa using Nat.add_lt_add_left h (traceAmount magnitude P.trace)

/-! This is the history-structural replacement for the older numeric witness.
    Both branches share `commonPrefix`; all branch amounts are definitions over
    traces, not freely supplied `factAmount` fields. -/
structure StructuralConservativeReflection
    (Agent Action Referent Event : Type) [DecidableEq Event] where
  evidence : SafeEvidence Agent Action Referent
  proposedCut : Nat
  currentFrontier : Nat
  extendsBeyondCurrent : currentFrontier < proposedCut
  commonPrefix : CommonPrefix Event
  magnitude : Event → Nat
  actContinuation : ContinuationTrace Event
  reflectContinuation : ContinuationTrace Event
  continuationEmbedding :
    ContinuationEmbedding magnitude actContinuation reflectContinuation

theorem structural_continuation_nonloss
    {Agent Action Referent Event : Type} [DecidableEq Event]
    (C : StructuralConservativeReflection Agent Action Referent Event) :
    traceAmount C.magnitude C.actContinuation ≤
      traceAmount C.magnitude C.reflectContinuation :=
  continuation_embedding_nonloss C.magnitude C.actContinuation
    C.reflectContinuation C.continuationEmbedding

theorem structural_common_prefix_equal
    {Agent Action Referent Event : Type} [DecidableEq Event]
    (C : StructuralConservativeReflection Agent Action Referent Event) :
    traceAmount C.magnitude C.commonPrefix.trace =
      traceAmount C.magnitude C.commonPrefix.trace := rfl

def StructuralConservativeReflection.toConservativeReflection
    {Agent Action Referent Event : Type} [DecidableEq Event]
    (C : StructuralConservativeReflection Agent Action Referent Event) :
    ConservativeReflection Agent Action Referent :=
  { evidence := C.evidence
    proposedCut := C.proposedCut
    currentFrontier := C.currentFrontier
    extendsBeyondCurrent := C.extendsBeyondCurrent
    continuationPreserving := True
    currentRangeAct := traceAmount C.magnitude C.commonPrefix.trace
    currentRangeReflect := traceAmount C.magnitude C.commonPrefix.trace
    currentRangeNonLoss := Nat.le_refl _
    actContinuation := traceAmount C.magnitude C.actContinuation
    reflectContinuation := traceAmount C.magnitude C.reflectContinuation
    continuationNonLoss := structural_continuation_nonloss C
    strictAdded := 0
    factAmountAct := branchAmount C.magnitude
      { base := C.commonPrefix.trace, continuation := C.actContinuation }
    factAmountReflect := branchAmount C.magnitude
      { base := C.commonPrefix.trace, continuation := C.reflectContinuation }
    factAmountAct_decomp := rfl
    factAmountReflect_decomp := by simp [branchAmount, Nat.add_assoc] }

def PStarWeakPreference (amount : Action → Nat) (a b : Action) : Prop :=
  amount b ≤ amount a

def PStarStrictPreference (amount : Action → Nat) (a b : Action) : Prop :=
  amount b < amount a

theorem conservative_reflection_weakly_sound
    {Agent Action Referent : Type}
    (C : ConservativeReflection Agent Action Referent) :
    C.factAmountAct ≤ C.factAmountReflect := by
  rw [C.factAmountAct_decomp, C.factAmountReflect_decomp]
  have hCurrent := C.currentRangeNonLoss
  have hContinuation := C.continuationNonLoss
  omega

theorem structural_conservative_reflection_weakly_sound
    {Agent Action Referent Event : Type} [DecidableEq Event]
    (C : StructuralConservativeReflection Agent Action Referent Event) :
    branchAmount C.magnitude
        { base := C.commonPrefix.trace, continuation := C.actContinuation } ≤
      branchAmount C.magnitude
        { base := C.commonPrefix.trace, continuation := C.reflectContinuation } :=
  branch_embedding_weak_dominance C.magnitude C.commonPrefix
    C.actContinuation C.reflectContinuation C.continuationEmbedding

/-!
### Boundary with actual reflection executions

`ReflectionMeans.ActualExecution` currently witnesses an actual model token,
not an interaction event carrying a positive magnitude.  Consequently this
file proves `StrictExtension → strict continuation gain`, but does not claim
that every actual reflection supplies such an event.  Likewise the existing
P* bridge proves the executed cut lies below the P* endpoint; it does not yet
provide event-membership in the P* quantity window.  Those are explicit
ontology/interface gaps, rather than silently-added assumptions.
-/

theorem conservative_reflection_strictly_sound
    {Agent Action Referent : Type}
    (C : ConservativeReflection Agent Action Referent)
    (strict : 0 < C.strictAdded ∨
      C.currentRangeAct < C.currentRangeReflect ∨
      C.actContinuation < C.reflectContinuation) :
    C.factAmountAct < C.factAmountReflect := by
  rw [C.factAmountAct_decomp, C.factAmountReflect_decomp]
  have hCurrent := C.currentRangeNonLoss
  have hContinuation := C.continuationNonLoss
  omega

def conservativeReflectionRule
    {Agent Action Referent : Type} (amount : Action → Nat) :
    CertificateRule Agent Action Referent where
  premises := fun E => ∃ C : ConservativeReflection Agent Action Referent,
    C.evidence = E ∧ C.factAmountAct = amount E.act ∧
      C.factAmountReflect = amount E.reflect
  conclusion := fun _ => .supportsReflect

theorem conservativeReflectionRule_sound
    {Agent Action Referent : Type} (amount : Action → Nat) :
    SoundForPStar (conservativeReflectionRule (Agent := Agent)
      (Action := Action) (Referent := Referent) amount)
      (PStarWeakPreference amount) := by
  intro E applies
  rcases applies.1 with ⟨C, same, actAmount, reflectAmount⟩
  change amount E.act ≤ amount E.reflect
  rw [← actAmount, ← reflectAmount]
  exact conservative_reflection_weakly_sound C

end ATI.Reconstruction.ConservativeReflection
