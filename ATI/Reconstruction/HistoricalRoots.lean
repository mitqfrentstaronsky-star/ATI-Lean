import ATI.Reconstruction.Lifecycle

/-!
Author clarification: T19 includes factually possible roots held later in the
purpose history, not only the roots held at the state where the norm is stated.
The domain is actual purpose tokens over the supplied horizon. This is neither
an omniscient decision algorithm nor a claim that those future roots are active now.

The historical achievement requirement below records the author's clarified
normative scope. It is NOT derived from the old exclusion-only D16 interface.
Only finite nonempty aggregation is proved from the approved conjunction rule;
no infinitary obligation rule or factual successful closure is silently added.
-/
namespace ATI.Reconstruction.HistoricalRoots
universe u v i j

variable {State : Type u} {Goal : Type v} {Index : Type i} {Point : Type j}

def Eligible (A : Facts.Frame State Goal Index Point) (stateAt : Index → State)
    (horizon : Index → Prop) (p : Goal) : Prop :=
  Lifecycle.RootsOn A stateAt horizon p ∧ Facts.Possible A p

theorem held_later_possible_root_is_eligible
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State)
    (horizon : Index → Prop) (t : Index) (p : Goal)
    (inside : horizon t) (held : A.root (stateAt t) p)
    (possible : Facts.Possible A p) : Eligible A stateAt horizon p :=
  ⟨⟨t, inside, held⟩, possible⟩

theorem impossible_root_excluded (A : Facts.Frame State Goal Index Point)
    (stateAt : Index → State) (horizon : Index → Prop) (p : Goal)
    (impossible : TargetHistory.Impossible A.history p) : ¬ Eligible A stateAt horizon p :=
  fun h => (TargetHistory.impossible_iff_not_possible A.history p).mp impossible
    (Facts.possible_has_target_occurrence A p h.2)

theorem token_impossible_root_excluded (A : Facts.Frame State Goal Index Point)
    (stateAt : Index → State) (horizon : Index → Prop) (p : Goal)
    (impossible : Facts.Impossible A p) : ¬ Eligible A stateAt horizon p :=
  fun h => impossible h.2

/-- Source-backed normative scope, stronger than a statement about current roots.
It does not imply that all qualifying purposes are already achieved or held. -/
def EachRequired (A : Facts.Frame State Goal Index Point) (N : Normative.Layer State)
    (W : Achievement.Span State Goal Index) (stateAt : Index → State)
    (horizon : Index → Prop) (x : State) : Prop :=
  ∀ p, Eligible A stateAt horizon p → N.ought x (Achievement.Realized A.history W p)

def JointRealization (A : Facts.Frame State Goal Index Point)
    (W : Achievement.Span State Goal Index) (stateAt : Index → State)
    (horizon : Index → Prop) : Normative.Claim State :=
  fun x => ∀ p, Eligible A stateAt horizon p → Achievement.Realized A.history W p x

theorem finite_historical_roots_jointly_required
    (A : Facts.Frame State Goal Index Point) (N : Normative.Layer State)
    (closed : Normative.ConjunctionClosed N) (W : Achievement.Span State Goal Index)
    (stateAt : Index → State) (horizon : Index → Prop) (x : State)
    (norm : EachRequired A N W stateAt horizon x)
    (roots : List Goal) (nonempty : roots ≠ [])
    (eligible : ∀ p, p ∈ roots → Eligible A stateAt horizon p) :
    N.ought x (Achievement.JointRealization A.history W roots) :=
  Achievement.finite_joint_of_individual_obligations A.history N closed W x roots nonempty
    (fun p hp => norm p (eligible p hp))

/-- The whole historical family follows when it has a complete finite list.
List membership, not an added current-root assumption, fixes the domain. -/
theorem finite_complete_history_jointly_required
    (A : Facts.Frame State Goal Index Point) (N : Normative.Layer State)
    (closed : Normative.ConjunctionClosed N) (W : Achievement.Span State Goal Index)
    (stateAt : Index → State) (horizon : Index → Prop) (x : State)
    (norm : EachRequired A N W stateAt horizon x)
    (roots : List Goal) (nonempty : roots ≠ [])
    (complete : ∀ p, p ∈ roots ↔ Eligible A stateAt horizon p) :
    N.ought x (JointRealization A W stateAt horizon) := by
  have hn := finite_historical_roots_jointly_required A N closed W stateAt horizon x norm
    roots nonempty (fun p hp => (complete p).mp hp)
  apply (Normative.ought_equivalent N x _ _ ?_).mp hn
  intro y
  constructor
  · intro h p hp
    exact h p ((complete p).mpr hp)
  · intro h p hp
    exact h p ((complete p).mp hp)

end ATI.Reconstruction.HistoricalRoots
