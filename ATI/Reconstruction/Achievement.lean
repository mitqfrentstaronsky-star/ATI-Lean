import ATI.Reconstruction.D16

/-!
T19 step (2), with the author's clarification of 2026-09-27: the normative
content is achievement of the root target, not merely faithful pursuit.

Achievement uses a witnessed occurrence in the supplied actual target history.
Different goals may have different witnessing indices. A joint achievement
claim does not demand simultaneous target states. The window and progress
relations are explicit interfaces still to be connected to physical histories;
no numerical time, alternative-action domain, or successful closure is assumed.
-/
namespace ATI.Reconstruction.Achievement
universe u v i j

variable {State : Type u} {Goal : Type v} {Index : Type i} {Point : Type j}

structure Span (State : Type u) (Goal : Type v) (Index : Type i) where
  within : Goal → Index → Prop
  occurred : State → Index → Prop

def Realized (H : TargetHistory.Frame Index Point Goal)
    (W : Span State Goal Index) (p : Goal) : Normative.Claim State :=
  fun x => ∃ t, W.within p t ∧ W.occurred x t ∧ H.actual t = H.target p

theorem realized_implies_possible (H : TargetHistory.Frame Index Point Goal)
    (W : Span State Goal Index) (x : State) (p : Goal)
    (h : Realized H W p x) : TargetHistory.Possible H p := by
  obtain ⟨t, _, _, ht⟩ := h
  exact ⟨t, ht⟩

theorem realization_preserved_by_history_extension
    (H : TargetHistory.Frame Index Point Goal) (W : Span State Goal Index)
    (x y : State) (extension : ∀ t, W.occurred x t → W.occurred y t)
    (p : Goal) (h : Realized H W p x) : Realized H W p y := by
  obtain ⟨t, hw, hx, ht⟩ := h
  exact ⟨t, hw, extension t hx, ht⟩

/-- D7's root commitment, explicitly separate from its factual satisfaction.
This is an interpretation of the source premise, not a derivation from the
older purely factual Facts.Frame fields. -/
def RootAchievementNorm (A : Facts.Frame State Goal Index Point)
    (N : Normative.Layer State) (W : Span State Goal Index) (x : State) : Prop :=
  ∀ p, A.root x p → N.ought x (Realized A.history W p)

def JointRealization (H : TargetHistory.Frame Index Point Goal)
    (W : Span State Goal Index) (roots : List Goal) : Normative.Claim State :=
  fun x => ∀ p, p ∈ roots → Realized H W p x

theorem joint_realization_iff_separate_witnesses
    (H : TargetHistory.Frame Index Point Goal) (W : Span State Goal Index)
    (roots : List Goal) (x : State) :
    JointRealization H W roots x ↔
      ∀ p, p ∈ roots → ∃ t, W.within p t ∧ W.occurred x t ∧ H.actual t = H.target p :=
  Iff.rfl

theorem joint_realization_cons (H : TargetHistory.Frame Index Point Goal)
    (W : Span State Goal Index) (p : Goal) (roots : List Goal) (x : State) :
    JointRealization H W (p :: roots) x ↔
      Realized H W p x ∧ JointRealization H W roots x := by
  constructor
  · intro h
    exact ⟨h p List.mem_cons_self, fun q hq => h q (List.mem_cons_of_mem p hq)⟩
  · rintro ⟨hp, hs⟩ q hq
    rcases List.mem_cons.mp hq with eq | member
    · exact eq ▸ hp
    · exact hs q member

/-- Finite aggregation of achievement obligations, independent of whether the
purposes are already held. Nonemptiness avoids an additional O(True) rule. -/
theorem finite_joint_of_individual_obligations
    (H : TargetHistory.Frame Index Point Goal) (N : Normative.Layer State)
    (closed : Normative.ConjunctionClosed N) (W : Span State Goal Index)
    (x : State) (roots : List Goal) (nonempty : roots ≠ [])
    (required : ∀ p, p ∈ roots → N.ought x (Realized H W p)) :
    N.ought x (JointRealization H W roots) := by
  induction roots with
  | nil => exact False.elim (nonempty rfl)
  | cons p ps ih =>
    have hp := required p List.mem_cons_self
    cases ps with
    | nil =>
      apply (Normative.ought_equivalent N x (Realized H W p)
        (JointRealization H W [p]) ?_).mp hp
      intro y
      simp [JointRealization]
    | cons q qs =>
      have ht := ih (by intro h; cases h)
        (fun r hr => required r (List.mem_cons_of_mem p hr))
      have both := closed x _ _ hp ht
      exact (Normative.ought_equivalent N x _ _
        (fun y => (joint_realization_cons H W p (q :: qs) y).symm)).mp both

/-- Current roots are one special case; no factual achievement is inferred. -/
theorem roots_require_joint_realization
    (A : Facts.Frame State Goal Index Point) (N : Normative.Layer State)
    (closed : Normative.ConjunctionClosed N) (W : Span State Goal Index)
    (x : State) (norm : RootAchievementNorm A N W x)
    (roots : List Goal) (nonempty : roots ≠ [])
    (held : ∀ p, p ∈ roots → A.root x p) :
    N.ought x (JointRealization A.history W roots) :=
  finite_joint_of_individual_obligations A.history N closed W x roots nonempty
    (fun p hp => norm p (held p hp))

end ATI.Reconstruction.Achievement
