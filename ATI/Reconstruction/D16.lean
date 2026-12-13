import ATI.Reconstruction.Facts
import ATI.Reconstruction.Normative

/-!
Reconstruction of the distinction in D16(iv), and of reflection stages.
D7/D17 actual-purpose constitutive conditions are explicit supplied interfaces.
No alternative-policy domain is required by this normative layer.
Completed reflection is an operational condition, not a consequence of merely
possessing the capacity to reflect. No specific M-content theorem is presumed.
-/
namespace ATI.Reconstruction.D16
universe u v i j

variable {State : Type u} {Goal : Type v}
variable {Index : Type i} {Point : Type j}

local notation "AgentFrame" => Facts.Frame State Goal Index Point

def RootConformance (A : AgentFrame) : Normative.Claim State :=
  fun x => ∀ p, A.root x p → Facts.Possible A p

/-- D16(iv): a norm about factual possibility, not actual compliance or knowledge. -/
def RootPossibilityNorm (A : AgentFrame) (N : Normative.Layer State) (x : State) : Prop :=
  N.ought x (RootConformance A)

def NoImpossibleRoot (A : AgentFrame) : Normative.Claim State :=
  fun x => ∀ p, Facts.Impossible A p → ¬ A.root x p

theorem conformance_iff_no_impossible_root (A : AgentFrame) (x : State) :
    RootConformance A x ↔ NoImpossibleRoot A x := by
  constructor
  · intro hc p hi hr
    exact hi (hc p hr)
  · intro hn p hr
    exact Classical.byContradiction (fun hp =>
      hn p hp hr)

theorem root_norm_iff_ought_no_impossible_root
    (A : AgentFrame) (N : Normative.Layer State) (x : State) :
    RootPossibilityNorm A N x ↔ N.ought x (NoImpossibleRoot A) :=
  Normative.ought_equivalent N x _ _ (conformance_iff_no_impossible_root A)

/-- An operative D7/D17 purpose, not a verbal label and not target success. -/
def Pursuit (A : AgentFrame) (p : Goal) : Normative.Claim State :=
  fun x => A.operative x p

def ShouldPursue (A : AgentFrame) (N : Normative.Layer State) (x : State) (p : Goal) : Prop :=
  N.ought x (Pursuit A p)

structure Reflection (State : Type u) (Goal : Type v) where
  recognizes : State → Goal → Prop
  step : State → State → Prop

def Ready (A : AgentFrame) (N : Normative.Layer State) (R : Reflection State Goal)
    (x : State) (p : Goal) : Prop :=
  ShouldPursue A N x p ∧ R.recognizes x p

/-- Capacity alone does not say that reflection has happened at x. -/
def GenerationCapacity (A : AgentFrame) (N : Normative.Layer State)
    (R : Reflection State Goal) (x : State) : Prop :=
  ∀ p, Ready A N R x p → ∃ y, R.step x y ∧ A.operative y p

/-- Completed normative uptake; an explicit condition on a transition. -/
def CompletedReflection (A : AgentFrame) (N : Normative.Layer State)
    (R : Reflection State Goal) (x y : State) : Prop :=
  R.step x y ∧ ∀ p, Ready A N R x p → A.operative y p

theorem completed_reflection_has_capacity
    (A : AgentFrame) (N : Normative.Layer State) (R : Reflection State Goal)
    (x y : State) (hc : CompletedReflection A N R x y) : GenerationCapacity A N R x := by
  intro p hp
  exact ⟨y, hc.1, hc.2 p hp⟩

theorem completed_reflection_operationalizes_norm
    (A : AgentFrame) (N : Normative.Layer State) (R : Reflection State Goal)
    (x y : State) (p : Goal) (hc : CompletedReflection A N R x y)
    (hn : ShouldPursue A N x p) (hr : R.recognizes x p) : A.operative y p :=
  hc.2 p ⟨hn, hr⟩

theorem absent_ready_purpose_excludes_completed_fixed_point
    (A : AgentFrame) (N : Normative.Layer State) (R : Reflection State Goal)
    (x : State) (p : Goal) (hr : Ready A N R x p) (ha : ¬ A.operative x p) :
    ¬ CompletedReflection A N R x x := by
  intro hc
  exact ha (hc.2 p hr)

/-- Generation is not automatically generation of an independently binding root. -/
theorem operative_independent_is_root (A : AgentFrame) (x : State) (p : Goal)
    (ho : A.operative x p) (hi : A.independent x p) : A.root x p := by
  exact (A.root_iff x p).2 ⟨ho, hi⟩

theorem completed_independent_purpose_excludes_conflicting_root
    (A : AgentFrame) (N : Normative.Layer State) (R : Reflection State Goal)
    (x y : State) (p q : Goal) (hc : CompletedReflection A N R x y)
    (hr : Ready A N R x p) (hi : A.independent y p)
    (conflict : A.incompatible y p q) : ¬ A.root y q := by
  intro hq
  have hp := operative_independent_is_root A y p (hc.2 p hr) hi
  exact Facts.incompatible_roots_excluded A y p q conflict ⟨hp, hq⟩

/-- Pointwise clauses only; this is not a completed semantics of all SE-open or A3. -/
structure ClausesAt (A : AgentFrame) (N : Normative.Layer State)
    (R : Reflection State Goal) (identifiedConflict : State → Goal → Goal → Prop)
    (x : State) : Prop where
  purpose_bearing : Facts.PurposeBearing A x
  generation_capacity : GenerationCapacity A N R x
  no_identified_root_conflict : ∀ p q, identifiedConflict x p q →
    ¬ (A.root x p ∧ A.root x q)
  root_possibility_norm : RootPossibilityNorm A N x

/-- The manifestation-span requirement is kept separate from a pointwise check. -/
def ClausesOn {Time : Type} (A : AgentFrame) (N : Normative.Layer State)
    (R : Reflection State Goal) (identifiedConflict : State → Goal → Goal → Prop)
    (stateAt : Time → State) (manifests : Time → Prop) : Prop :=
  ∀ t, manifests t → ClausesAt A N R identifiedConflict (stateAt t)

end ATI.Reconstruction.D16
