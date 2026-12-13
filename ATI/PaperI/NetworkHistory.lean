import ATI.PaperI.ManifestationChain

/-!
Finite event-history versions of the two-system and three-system boundary
claims. The event lists describe occurrences, not edge kinds. Each event is
counted once per endpoint and has one common weight. The theorems do not infer
physical event weights or purpose claims from topology alone.
-/
namespace ATI.PaperI.NetworkHistory

open ATI.Interaction ATI.Magnitude

variable {System Event Value : Type}

structure EndpointAccounting (System Event Value : Type) where
  frame : Frame System Event
  events : List Event
  nodup : events.Nodup
  carrier : Carrier Value
  weight : Event → Value

def endpointEntries (H : EndpointAccounting System Event Value) :
    List (System × Event) :=
  H.events.flatMap (fun e => [(H.frame.source e, e), (H.frame.target e, e)])

def endpointWeight (H : EndpointAccounting System Event Value) :
    System × Event → Value :=
  fun entry => H.weight entry.2

theorem T6_event_at_both_endpoints
    (H : EndpointAccounting System Event Value)
    (e : Event) (he : e ∈ H.events) :
    (H.frame.source e, e) ∈ endpointEntries H ∧
      (H.frame.target e, e) ∈ endpointEntries H := by
  constructor
  · exact List.mem_flatMap.mpr ⟨e, he, by simp⟩
  · exact List.mem_flatMap.mpr ⟨e, he, by simp⟩

theorem T6_same_event_weight_at_both_endpoints
    (H : EndpointAccounting System Event Value) (e : Event) :
    endpointWeight H (H.frame.source e, e) =
      endpointWeight H (H.frame.target e, e) := rfl

private theorem endpoint_total_twice
    (F : Frame System Event) (C : Carrier Value)
    (weight : Event → Value) (events : List Event) :
    total C (fun entry : System × Event => weight entry.2)
      (events.flatMap (fun e => [(F.source e, e), (F.target e, e)])) =
      C.add (total C weight events) (total C weight events) := by
  induction events with
  | nil =>
      change C.zero = C.add C.zero C.zero
      exact (C.zero_add C.zero).symm
  | cons e es ih =>
      change C.add (weight e)
        (C.add (weight e)
          (total C (fun entry : System × Event => weight entry.2)
            (es.flatMap (fun x => [(F.source x, x), (F.target x, x)])))) =
        C.add (C.add (weight e) (total C weight es))
          (C.add (weight e) (total C weight es))
      rw [ih]
      calc
        C.add (weight e)
            (C.add (weight e)
              (C.add (total C weight es) (total C weight es))) =
          C.add (weight e)
            (C.add (C.add (weight e) (total C weight es))
              (total C weight es)) := by
                rw [C.add_assoc]
        _ = C.add (weight e)
            (C.add (C.add (total C weight es) (weight e))
              (total C weight es)) := by
                rw [C.add_comm (weight e) (total C weight es)]
        _ = C.add (weight e)
            (C.add (total C weight es)
              (C.add (weight e) (total C weight es))) := by
                rw [C.add_assoc]
        _ = C.add (C.add (weight e) (total C weight es))
            (C.add (weight e) (total C weight es)) := by
                rw [C.add_assoc]

/-- T12's exact factor two is an endpoint accounting statement. Summing M
    over all composite systems can count an event in additional histories. -/
theorem T12_endpoint_total_twice
    (H : EndpointAccounting System Event Value) :
    total H.carrier (endpointWeight H) (endpointEntries H) =
      H.carrier.add (total H.carrier H.weight H.events)
        (total H.carrier H.weight H.events) :=
  endpoint_total_twice H.frame H.carrier H.weight H.events

structure TwoSystem (System Event Value : Type) where
  frame : Frame System Event
  first : System
  second : System
  events : List Event
  nodup : events.Nodup
  endpoints : ∀ e, e ∈ events →
    (frame.source e = first ∧ frame.target e = second) ∨
    (frame.source e = second ∧ frame.target e = first)
  carrier : Carrier Value
  weight : Event → Value
  positive : ∀ e, e ∈ events → carrier.lt carrier.zero (weight e)

noncomputable def firstBoundary [DecidableEq System]
    (H : TwoSystem System Event Value) : List Event :=
  H.events.filter (fun e => decide (H.frame.source e = H.first ∨
    H.frame.target e = H.first))

noncomputable def secondBoundary [DecidableEq System]
    (H : TwoSystem System Event Value) : List Event :=
  H.events.filter (fun e => decide (H.frame.source e = H.second ∨
    H.frame.target e = H.second))

theorem first_boundary_is_shared [DecidableEq System]
    (H : TwoSystem System Event Value) : firstBoundary H = H.events := by
  unfold firstBoundary
  apply List.filter_eq_self.mpr
  intro e he
  rcases H.endpoints e he with h | h
  · exact decide_eq_true (Or.inl h.1)
  · exact decide_eq_true (Or.inr h.2)

theorem second_boundary_is_shared [DecidableEq System]
    (H : TwoSystem System Event Value) : secondBoundary H = H.events := by
  unfold secondBoundary
  apply List.filter_eq_self.mpr
  intro e he
  rcases H.endpoints e he with h | h
  · exact decide_eq_true (Or.inr h.2)
  · exact decide_eq_true (Or.inl h.1)

noncomputable def firstM [DecidableEq System]
    (H : TwoSystem System Event Value) : Value :=
  total H.carrier H.weight (firstBoundary H)

noncomputable def secondM [DecidableEq System]
    (H : TwoSystem System Event Value) : Value :=
  total H.carrier H.weight (secondBoundary H)

/-- T20: each actual A--B occurrence contributes the same weight to both
    boundary histories. No atomicity assumption is needed at boundary level. -/
theorem T20_equal_boundary_M [DecidableEq System]
    (H : TwoSystem System Event Value) : firstM H = secondM H := by
  simp [firstM, secondM, first_boundary_is_shared,
    second_boundary_is_shared]

theorem T21_equal_prefix_M [DecidableEq System]
    (H : TwoSystem System Event Value) (n : Nat) :
    total H.carrier H.weight ((firstBoundary H).take n) =
      total H.carrier H.weight ((secondBoundary H).take n) := by
  rw [first_boundary_is_shared, second_boundary_is_shared]

theorem T21_same_derived_time_order [DecidableEq System]
    (H : TwoSystem System Event Value) (i j : Nat) :
    LE H.carrier
      (total H.carrier H.weight ((firstBoundary H).take i))
      (total H.carrier H.weight ((firstBoundary H).take j)) ↔
    LE H.carrier
      (total H.carrier H.weight ((secondBoundary H).take i))
      (total H.carrier H.weight ((secondBoundary H).take j)) := by
  rw [T21_equal_prefix_M H i, T21_equal_prefix_M H j]

theorem T22_simultaneous_boundary_freeze [DecidableEq System]
    (H : TwoSystem System Event Value) (later : Nat)
    (after_last_event : H.events.length ≤ later) :
    total H.carrier H.weight ((firstBoundary H).take later) = firstM H ∧
    total H.carrier H.weight ((secondBoundary H).take later) = secondM H := by
  simp [firstM, secondM, first_boundary_is_shared,
    second_boundary_is_shared, List.take_of_length_le after_last_event]

theorem T23_sum_of_both_boundaries [DecidableEq System]
    (H : TwoSystem System Event Value) :
    H.carrier.add (firstM H) (secondM H) =
      H.carrier.add (total H.carrier H.weight H.events)
        (total H.carrier H.weight H.events) := by
  rw [show firstM H = total H.carrier H.weight H.events by
    simp [firstM, first_boundary_is_shared]]
  rw [show secondM H = total H.carrier H.weight H.events by
    simp [secondM, second_boundary_is_shared]]

structure ThreeChain (System Event : Type) where
  frame : Frame System Event
  left : System
  bridge : System
  right : System
  abEvents : List Event
  bcEvents : List Event
  ab_nodup : abEvents.Nodup
  bc_nodup : bcEvents.Nodup
  disjoint : ∀ e, e ∈ abEvents → e ∉ bcEvents
  ab_endpoints : ∀ e, e ∈ abEvents →
    (frame.source e = left ∧ frame.target e = bridge) ∨
    (frame.source e = bridge ∧ frame.target e = left)
  bc_endpoints : ∀ e, e ∈ bcEvents →
    (frame.source e = bridge ∧ frame.target e = right) ∨
    (frame.source e = right ∧ frame.target e = bridge)
  full : ∀ e, e ∈ abEvents ∨ e ∈ bcEvents
  weight : Event → Nat
  positive : ∀ e, e ∈ abEvents ∨ e ∈ bcEvents → 0 < weight e

def leftBoundary (H : ThreeChain System Event) : Nat :=
  total ATI.Models.natCarrier H.weight H.abEvents

def rightBoundary (H : ThreeChain System Event) : Nat :=
  total ATI.Models.natCarrier H.weight H.bcEvents

def bridgeBoundary (H : ThreeChain System Event) : Nat :=
  total ATI.Models.natCarrier H.weight (H.abEvents ++ H.bcEvents)

theorem T25_bridge_dominates_endpoints (H : ThreeChain System Event) :
    leftBoundary H ≤ bridgeBoundary H ∧
    rightBoundary H ≤ bridgeBoundary H := by
  rw [leftBoundary, rightBoundary, bridgeBoundary, total_append]
  change total ATI.Models.natCarrier H.weight H.abEvents ≤
      total ATI.Models.natCarrier H.weight H.abEvents +
        total ATI.Models.natCarrier H.weight H.bcEvents ∧
    total ATI.Models.natCarrier H.weight H.bcEvents ≤
      total ATI.Models.natCarrier H.weight H.abEvents +
        total ATI.Models.natCarrier H.weight H.bcEvents
  exact ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

theorem bridge_eq_left_iff_right_link_absent (H : ThreeChain System Event) :
    bridgeBoundary H = leftBoundary H ↔ H.bcEvents = [] := by
  unfold bridgeBoundary leftBoundary
  rw [total_append]
  change total ATI.Models.natCarrier H.weight H.abEvents +
      total ATI.Models.natCarrier H.weight H.bcEvents =
      total ATI.Models.natCarrier H.weight H.abEvents ↔ H.bcEvents = []
  constructor
  · intro equal
    have zero : total ATI.Models.natCarrier H.weight H.bcEvents = 0 := by omega
    cases hbc : H.bcEvents with
    | nil => rfl
    | cons e es =>
        have hp : 0 < total ATI.Models.natCarrier H.weight (e :: es) :=
          FiniteMeasure.positive_total_of_nonempty ATI.Models.natCarrier H.weight
            (e :: es) (by
              intro x hx
              change 0 < H.weight x
              exact H.positive x (Or.inr (hbc ▸ hx))) (by simp)
        rw [hbc] at zero
        change 0 < total ATI.Models.natCarrier H.weight (e :: es) at hp
        omega
  · intro empty
    rw [empty]
    simp [total, ATI.Models.natCarrier]

end ATI.PaperI.NetworkHistory
