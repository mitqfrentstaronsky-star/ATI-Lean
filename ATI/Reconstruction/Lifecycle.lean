import ATI.Reconstruction.Achievement
import ATI.Reconstruction.WindowCoverage

/-!
Author clarification, 2026-09-27: once a purpose token's target is achieved,
it is a past purpose, even if its representation remains. Target recurrence
does not reactivate that same token; a new purpose requires its own generation.

The ordering of positions on the supplied actual history and the generation
map are explicit interfaces, not a derivation of global physical time. Successful
resolution is assumed ONLY for the successful-closure part of L-RGC. D16(iv)'s
ought is never used as a proof that every actual root succeeds.
-/
namespace ATI.Reconstruction.Lifecycle
universe u v i j

variable {State : Type u} {Goal : Type v} {Index : Type i} {Point : Type j}

structure Timeline (Index : Type i) where
  le : Index → Index → Prop
  refl : ∀ t, le t t
  trans : ∀ {a b c}, le a b → le b c → le a c
  total : ∀ a b, le a b ∨ le b a

def Past (H : TargetHistory.Frame Index Point Goal) (T : Timeline Index)
    (generated : Goal → Index) (p : Goal) (now : Index) : Prop :=
  ∃ t, T.le (generated p) t ∧ T.le t now ∧ H.actual t = H.target p

theorem past_persists (H : TargetHistory.Frame Index Point Goal) (T : Timeline Index)
    (generated : Goal → Index) (p : Goal) (x y : Index)
    (extension : T.le x y) (past : Past H T generated p x) :
    Past H T generated p y := by
  obtain ⟨t, hg, hx, ht⟩ := past
  exact ⟨t, hg, T.trans hx extension, ht⟩

/-- First achievement after this token's generation, not a target occurrence
before generation or an arbitrary later recurrence. Existence is not automatic. -/
structure Resolution (H : TargetHistory.Frame Index Point Goal)
    (T : Timeline Index) (generated : Goal → Index) (p : Goal) where
  endpoint : Index
  after_generation : T.le (generated p) endpoint
  target_at_end : H.actual endpoint = H.target p
  first : ∀ t, T.le (generated p) t → H.actual t = H.target p → T.le endpoint t

def Window {H : TargetHistory.Frame Index Point Goal} {T : Timeline Index}
    {generated : Goal → Index} {p : Goal} (R : Resolution H T generated p)
    (t : Index) : Prop := T.le (generated p) t ∧ T.le t R.endpoint

theorem past_iff_endpoint_reached (H : TargetHistory.Frame Index Point Goal)
    (T : Timeline Index) (generated : Goal → Index) (p : Goal)
    (R : Resolution H T generated p) (now : Index) :
    Past H T generated p now ↔ T.le R.endpoint now := by
  constructor
  · rintro ⟨t, hg, hn, ht⟩
    exact T.trans (R.first t hg ht) hn
  · intro hn
    exact ⟨R.endpoint, R.after_generation, hn, R.target_at_end⟩

/-- Source-backed lifecycle conditions, not fields silently added to Facts.Frame.
Representation is deliberately absent: a past token may still be remembered. -/
structure Laws (A : Facts.Frame State Goal Index Point) (T : Timeline Index)
    (stateAt : Index → State) (generated : Goal → Index) : Prop where
  operative_started : ∀ t p, A.operative (stateAt t) p → T.le (generated p) t
  achieved_is_past : ∀ t p, Past A.history T generated p t → ¬ A.operative (stateAt t) p

/-- A presently operative purpose token has not yet reached its target after
generation. Mere truth of a target at an unqualified position is not an
active realization. -/
theorem operative_target_unmet
    (A : Facts.Frame State Goal Index Point) (T : Timeline Index)
    (stateAt : Index → State) (generated : Goal → Index)
    (laws : Laws A T stateAt generated) (t : Index) (p : Goal)
    (active : A.operative (stateAt t) p) :
    A.history.actual t ≠ A.history.target p := by
  intro targetNow
  have past : Past A.history T generated p t :=
    ⟨t, laws.operative_started t p active, T.refl t, targetNow⟩
  exact laws.achieved_is_past t p past active

theorem operative_root_resolves_from_unmet_to_met
    (A : Facts.Frame State Goal Index Point) (T : Timeline Index)
    (stateAt : Index → State) (generated : Goal → Index)
    (laws : Laws A T stateAt generated) (t : Index) (p : Goal)
    (active : A.operative (stateAt t) p)
    (resolution : Resolution A.history T generated p) :
    A.history.actual t ≠ A.history.target p ∧
      A.history.actual resolution.endpoint = A.history.target p :=
  ⟨operative_target_unmet A T stateAt generated laws t p active,
    resolution.target_at_end⟩

theorem operative_within_resolution_window
    (A : Facts.Frame State Goal Index Point) (T : Timeline Index)
    (stateAt : Index → State) (generated : Goal → Index)
    (laws : Laws A T stateAt generated) (t : Index) (p : Goal)
    (active : A.operative (stateAt t) p) (R : Resolution A.history T generated p) :
    Window R t := by
  refine ⟨laws.operative_started t p active, ?_⟩
  cases T.total t R.endpoint with
  | inl before => exact before
  | inr after =>
    exact False.elim (laws.achieved_is_past t p
      ((past_iff_endpoint_reached A.history T generated p R t).mpr after) active)

theorem resolved_purpose_is_not_current_root
    (A : Facts.Frame State Goal Index Point) (T : Timeline Index)
    (stateAt : Index → State) (generated : Goal → Index)
    (laws : Laws A T stateAt generated) (t : Index) (p : Goal)
    (past : Past A.history T generated p t) : ¬ A.root (stateAt t) p := by
  intro root
  exact laws.achieved_is_past t p past (Facts.root_is_operative A _ _ root)

/-- D17c's finite root-backed calling support. `calls` denotes currently active
delegation, not a counterfactual policy space. No target-success test gates it. -/
inductive Rooted (A : Facts.Frame State Goal Index Point)
    (calls : State → Goal → Goal → Prop) (x : State) : Goal → Prop where
  | root {p} : A.root x p → Rooted A calls x p
  | delegated {p q} : A.operative x p → calls x p q →
      Rooted A calls x q → Rooted A calls x p

theorem rooted_has_current_root (A : Facts.Frame State Goal Index Point)
    (calls : State → Goal → Goal → Prop) (x : State) (p : Goal)
    (support : Rooted A calls x p) : ∃ r, A.root x r := by
  induction support with
  | root hr => exact ⟨_, hr⟩
  | delegated _ _ _ ih => exact ih

def RootsOn (A : Facts.Frame State Goal Index Point) (stateAt : Index → State)
    (span : Index → Prop) (p : Goal) : Prop := ∃ t, span t ∧ A.root (stateAt t) p

/-- L-RGC temporal coverage in its successful-closure case. Root existence is
derived from D16(i)/D17 support, and window membership from the lifecycle laws.
The roots may change over the span; no fixed set of initially held roots is used. -/
theorem successful_root_windows_cover
    (A : Facts.Frame State Goal Index Point) (T : Timeline Index)
    (stateAt : Index → State) (generated : Goal → Index)
    (laws : Laws A T stateAt generated) (span : Index → Prop)
    (calls : State → Goal → Goal → Prop)
    (purposeBearing : ∀ t, span t → Facts.PurposeBearing A (stateAt t))
    (supported : ∀ t, span t → ∀ p, A.operative (stateAt t) p →
      Rooted A calls (stateAt t) p)
    (resolved : ∀ p, RootsOn A stateAt span p → Resolution A.history T generated p) :
    ∀ t, span t → ∃ r : {p // RootsOn A stateAt span p}, Window (resolved r.val r.property) t := by
  intro t ht
  obtain ⟨p, hp⟩ := purposeBearing t ht
  obtain ⟨r, hr⟩ := rooted_has_current_root A calls _ p (supported t ht p hp)
  have membership : RootsOn A stateAt span r := ⟨t, ht, hr⟩
  exact ⟨⟨r, membership⟩, operative_within_resolution_window A T stateAt generated
    laws t r (Facts.root_is_operative A _ _ hr) (resolved r membership)⟩

/-- L-RGC's event-cover conclusion under the explicit source/lifecycle and
successful-resolution premises. Events anywhere in the universe are included. -/
theorem successful_roots_cover_universe_history {Event : Type k}
    (A : Facts.Frame State Goal Index Point) (T : Timeline Index)
    (stateAt : Index → State) (generated : Goal → Index)
    (laws : Laws A T stateAt generated) (span : Index → Prop)
    (calls : State → Goal → Goal → Prop)
    (purposeBearing : ∀ t, span t → Facts.PurposeBearing A (stateAt t))
    (supported : ∀ t, span t → ∀ p, A.operative (stateAt t) p →
      Rooted A calls (stateAt t) p)
    (resolved : ∀ p, RootsOn A stateAt span p → Resolution A.history T generated p)
    (occursAt : Index → Event → Prop) :
    PaperI.History.Same (WindowCoverage.During occursAt span)
      (WindowCoverage.RootCovered occursAt span
        (fun _ : {p // RootsOn A stateAt span p} => True)
        (fun r => Window (resolved r.val r.property))) := by
  apply WindowCoverage.root_windows_cover_universe_events
  intro t ht
  obtain ⟨r, hw⟩ := successful_root_windows_cover A T stateAt generated laws span
    calls purposeBearing supported resolved t ht
  exact ⟨r, True.intro, hw⟩

end ATI.Reconstruction.Lifecycle
