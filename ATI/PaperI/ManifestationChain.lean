import ATI.PaperI.SystemBoundary
import ATI.PaperI.FiniteMeasure
import ATI.PaperI.ReaderIntegrated
import ATI.PaperI.Causality

/-!
An event-level bridge for Paper I's dependency chain. A system's history
includes internal interactions among its proper subsystems as well as its
boundary interactions. The physical state-change law and completeness of the
internal/boundary classification are stated as premises, not derived from a
bare graph. Every manifestation is tied to an actual interaction occurrence.
-/
namespace ATI.PaperI.ManifestationChain

open ATI.Interaction ATI.Magnitude ATI.PaperI.SystemBoundary

variable {System Event State Value : Type}

structure PhysicalHistory (System Event State Value : Type)
    extends FiniteSystemHistory System Event Value where
  nodup : events.Nodup
  complete : ∀ e,
    InHistory frame system e → e ∈ events
  changes : Event → State → State → Prop
  change_recorded : ∀ e s t, changes e s t → e ∈ events
  recorded_changes_state : ∀ e, e ∈ events →
    ∃ s t, changes e s t ∧ s ≠ t
  positive : ∀ e, e ∈ events → carrier.lt carrier.zero (weight e)

/-- A manifestation is a physically differentiating state transition caused
    by a particular event occurrence. It is not an observation predicate. -/
def Manifestation (H : PhysicalHistory System Event State Value)
    (e : Event) : Prop :=
  ∃ s t, H.changes e s t ∧ s ≠ t

theorem manifestation_iff_recorded_interaction
    (H : PhysicalHistory System Event State Value) (e : Event) :
    Manifestation H e ↔ e ∈ H.events := by
  constructor
  · rintro ⟨s, t, change, _⟩
    exact H.change_recorded e s t change
  · exact H.recorded_changes_state e

theorem manifestation_has_interacting_endpoints
    (H : PhysicalHistory System Event State Value) (e : Event)
    (h : Manifestation H e) :
    Interacts H.frame (H.frame.source e) (H.frame.target e) := by
  have _recorded := (manifestation_iff_recorded_interaction H e).mp h
  exact ⟨e, Or.inl ⟨rfl, rfl⟩⟩

theorem manifestation_has_phi
    (H : PhysicalHistory System Event State Value) (e : Event)
    (h : Manifestation H e) :
    ReaderIntegrated.Phi H.frame (H.frame.source e) (H.frame.target e) = true :=
  (ReaderIntegrated.phi_true_iff_interacts H.frame _ _).mpr
    (manifestation_has_interacting_endpoints H e h)

theorem manifestation_is_internal_or_boundary
    (H : PhysicalHistory System Event State Value) (e : Event)
    (h : Manifestation H e) :
    Internal H.frame H.system e ∨ Boundary H.frame H.system e :=
  history_event_is_internal_or_boundary H.toFiniteSystemHistory e
    ((manifestation_iff_recorded_interaction H e).mp h)

theorem relevant_interaction_manifests_whole
    (H : PhysicalHistory System Event State Value) (e : Event)
    (relevant : Internal H.frame H.system e ∨ Boundary H.frame H.system e) :
    Manifestation H e :=
  (manifestation_iff_recorded_interaction H e).mpr
    (H.complete e (by
      rcases relevant with hi | hb
      · exact Or.inr hi
      · rcases hb with hs | ht
        · exact Or.inl (Or.inl hs.1)
        · exact Or.inl (Or.inr ht.1)))

theorem recorded_event_chain
    (H : PhysicalHistory System Event State Value) (e : Event)
    (he : e ∈ H.events) :
    Manifestation H e ∧
    Interacts H.frame (H.frame.source e) (H.frame.target e) ∧
    (Internal H.frame H.system e ∨ Boundary H.frame H.system e) ∧
    H.carrier.lt H.carrier.zero (H.weight e) := by
  have hm := (manifestation_iff_recorded_interaction H e).mpr he
  exact ⟨hm, manifestation_has_interacting_endpoints H e hm,
    history_event_is_internal_or_boundary H.toFiniteSystemHistory e he,
    H.positive e he⟩

def HasManifestation (H : PhysicalHistory System Event State Value) : Prop :=
  ∃ e, Manifestation H e

theorem whole_ExR_iff_manifestation
    (H : PhysicalHistory System Event State Value) :
    ExR H.frame H.system ↔ HasManifestation H := by
  constructor
  · rintro ⟨e, relevant⟩
    exact ⟨e, (manifestation_iff_recorded_interaction H e).mpr
      (H.complete e relevant)⟩
  · rintro ⟨e, manifest⟩
    rcases manifestation_is_internal_or_boundary H e manifest with hi | hb
    · exact ⟨e, Or.inr hi⟩
    · rcases hb with hs | ht
      · exact ⟨e, Or.inl (Or.inl hs.1)⟩
      · exact ⟨e, Or.inl (Or.inr ht.1)⟩

/-- This concerns the whole's own history, including internal events. -/
theorem whole_manifestation_iff_nonempty_history
    (H : PhysicalHistory System Event State Value) :
    HasManifestation H ↔ H.events ≠ [] := by
  constructor
  · rintro ⟨e, hm⟩ hempty
    have he := (manifestation_iff_recorded_interaction H e).mp hm
    simp [hempty] at he
  · intro nonempty
    cases hevents : H.events with
    | nil => exact False.elim (nonempty hevents)
    | cons e es =>
        refine ⟨e, (manifestation_iff_recorded_interaction H e).mpr ?_⟩
        exact hevents ▸ List.mem_cons_self

theorem empty_history_has_no_manifestation
    (H : PhysicalHistory System Event State Value)
    (empty : H.events = []) : ¬ HasManifestation H := by
  intro hm
  exact (whole_manifestation_iff_nonempty_history H).mp hm empty

theorem no_whole_ExR_iff_empty_history
    (H : PhysicalHistory System Event State Value) :
    ¬ ExR H.frame H.system ↔ H.events = [] := by
  constructor
  · intro noExR
    by_cases empty : H.events = []
    · exact empty
    · exact False.elim (noExR ((whole_ExR_iff_manifestation H).mpr
        ((whole_manifestation_iff_nonempty_history H).mpr empty)))
  · intro empty exr
    exact empty_history_has_no_manifestation H empty
      ((whole_ExR_iff_manifestation H).mp exr)

def M (H : PhysicalHistory System Event State Value) : Value :=
  magnitude H.toFiniteSystemHistory

theorem empty_history_has_zero_M
    (H : PhysicalHistory System Event State Value)
    (empty : H.events = []) : M H = H.carrier.zero := by
  simp [M, magnitude, empty, Magnitude.total]

theorem no_whole_ExR_has_zero_M
    (H : PhysicalHistory System Event State Value)
    (noExR : ¬ ExR H.frame H.system) : M H = H.carrier.zero :=
  empty_history_has_zero_M H ((no_whole_ExR_iff_empty_history H).mp noExR)

theorem manifested_history_has_positive_M
    (H : PhysicalHistory System Event State Value)
    (hm : HasManifestation H) :
    H.carrier.lt H.carrier.zero (M H) := by
  unfold M magnitude
  exact FiniteMeasure.positive_total_of_nonempty H.carrier H.weight H.events
    H.positive ((whole_manifestation_iff_nonempty_history H).mp hm)

theorem M_internal_plus_boundary
    (H : PhysicalHistory System Event State Value) :
    M H = H.carrier.add
      (internalMagnitude H.toFiniteSystemHistory)
      (boundaryMagnitude H.toFiniteSystemHistory) :=
  L_IBM H.toFiniteSystemHistory

theorem appending_positive_event_increases_M
    (H : PhysicalHistory System Event State Value) (e : Event)
    (_fresh : e ∉ H.events)
    (positive : H.carrier.lt H.carrier.zero (H.weight e)) :
    H.carrier.lt (M H)
      (total H.carrier H.weight (H.events ++ [e])) := by
  rw [M, magnitude, Magnitude.total_append]
  change H.carrier.lt (total H.carrier H.weight H.events)
    (H.carrier.add (total H.carrier H.weight H.events)
      (H.carrier.add (H.weight e) H.carrier.zero))
  rw [H.carrier.add_zero]
  exact Magnitude.grows_by_positive H.carrier _ _ positive

/-- A--B is a whole containing A and B as proper subsystems. Their event is
    internal to that whole; the existence of such a whole is explicit data. -/
structure PairSystem (System Event State Value : Type) where
  history : PhysicalHistory System Event State Value
  left : System
  right : System
  link : Event
  whole_is_composite : history.system = history.frame.composite link
  source_link : history.frame.source link = left
  target_link : history.frame.target link = right

theorem pair_link_is_internal (P : PairSystem System Event State Value) :
    Internal P.history.frame P.history.system P.link := by
  rw [P.whole_is_composite]
  exact ⟨P.history.frame.sourcePart P.link,
    P.history.frame.targetPart P.link⟩

theorem pair_is_manifesting_whole (P : PairSystem System Event State Value) :
    HasManifestation P.history ∧
      P.history.carrier.lt P.history.carrier.zero (M P.history) := by
  have hm : HasManifestation P.history :=
    ⟨P.link, relevant_interaction_manifests_whole P.history P.link
      (Or.inl (pair_link_is_internal P))⟩
  exact ⟨hm, manifested_history_has_positive_M P.history hm⟩

theorem pair_has_whole_ExR (P : PairSystem System Event State Value) :
    ExR P.history.frame P.history.system :=
  ⟨P.link, Or.inr (pair_link_is_internal P)⟩

/-! D6 for a supplied finite causal linearization of this SAME whole history.
    A list order is not by itself a causal order, so compatibility is explicit.
    The result derives an order, not a clock or spacetime metric. -/

structure OrderedPhysicalHistory (System Event State Value : Type) where
  history : PhysicalHistory System Event State Value
  length : Nat
  eventAt : Nat → Event
  enumerates : history.events = (List.range length).map eventAt
  causal : Causality.Order Event
  compatible : ∀ i j, i < j → j < length →
    ¬ causal.precedes (eventAt j) (eventAt i)

def prefixM (O : OrderedPhysicalHistory System Event State Value)
    (n : Nat) : Value :=
  cumulative O.history.carrier (fun i => O.history.weight (O.eventAt i)) n

theorem event_at_recorded
    (O : OrderedPhysicalHistory System Event State Value)
    {i : Nat} (hi : i < O.length) : O.eventAt i ∈ O.history.events := by
  rw [O.enumerates]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem ordered_event_is_manifestation
    (O : OrderedPhysicalHistory System Event State Value)
    {i : Nat} (hi : i < O.length) :
    Manifestation O.history (O.eventAt i) :=
  (manifestation_iff_recorded_interaction O.history (O.eventAt i)).mpr
    (event_at_recorded O hi)

theorem prefixM_eq_event_total
    (O : OrderedPhysicalHistory System Event State Value) (n : Nat) :
    prefixM O n = total O.history.carrier O.history.weight
      ((List.range n).map O.eventAt) := by
  unfold prefixM
  rw [cumulative_eq_history_total]
  exact (total_map O.history.carrier O.history.weight O.eventAt
    (List.range n)).symm

theorem full_M_eq_terminal_prefix
    (O : OrderedPhysicalHistory System Event State Value) :
    M O.history = prefixM O O.length := by
  rw [prefixM_eq_event_total, M, magnitude, O.enumerates]

theorem prefixM_strict
    (O : OrderedPhysicalHistory System Event State Value)
    {i j : Nat} (hij : i < j) (hj : j ≤ O.length) :
    O.history.carrier.lt (prefixM O i) (prefixM O j) := by
  unfold prefixM
  apply cumulative_strict_until O.history.carrier
    (fun n => O.history.weight (O.eventAt n)) O.length
  · intro n hn
    exact O.history.positive (O.eventAt n) (event_at_recorded O hn)
  · exact hij
  · exact hj

def DerivedTimeOrder
    (O : OrderedPhysicalHistory System Event State Value) (i j : Nat) : Prop :=
  LE O.history.carrier (prefixM O i) (prefixM O j)

theorem derived_time_order_iff_causal_linearization_prefix
    (O : OrderedPhysicalHistory System Event State Value)
    {i j : Nat} (hi : i ≤ O.length) (hj : j ≤ O.length) :
    DerivedTimeOrder O i j ↔ i ≤ j := by
  constructor
  · intro h
    by_cases hij : i ≤ j
    · exact hij
    · have hji : j < i := Nat.lt_of_not_ge hij
      have strict := prefixM_strict O hji hi
      change LE O.history.carrier (prefixM O i) (prefixM O j) at h
      rcases h with equal | reverseStrict
      · rw [equal] at strict
        exact False.elim (O.history.carrier.lt_irrefl _ strict)
      · exact False.elim (O.history.carrier.lt_irrefl _
          (O.history.carrier.lt_trans _ _ _ strict reverseStrict))
  · intro hij
    change LE O.history.carrier (prefixM O i) (prefixM O j)
    rcases Nat.eq_or_lt_of_le hij with equal | strict
    · subst j
      exact Or.inl rfl
    · exact Or.inr (prefixM_strict O strict hj)

theorem causal_precedence_respects_prefix_order
    (O : OrderedPhysicalHistory System Event State Value)
    {i j : Nat} (hi : i < O.length) (_hj : j < O.length)
    (precedes : O.causal.precedes (O.eventAt i) (O.eventAt j)) : i ≤ j := by
  by_cases hij : i ≤ j
  · exact hij
  · exact False.elim (O.compatible j i (Nat.lt_of_not_ge hij) hi precedes)

/-! A minimal A--B model checks that an internal interaction manifests the
    whole even when the whole has no external interaction endpoint. -/
namespace PairExample

inductive Node where
  | a | b | ab
  deriving DecidableEq

inductive Link where
  | ab
  deriving DecidableEq

def part : Node → Node → Prop
  | .a, .ab => True
  | .b, .ab => True
  | _, _ => False

def frame : Frame Node Link where
  source := fun _ => .a
  target := fun _ => .b
  properPart := part
  properPart_irrefl := by intro x; cases x <;> simp [part]
  composite := fun _ => .ab
  sourcePart := by intro e; cases e; exact True.intro
  targetPart := by intro e; cases e; exact True.intro
  distinct := by intro e; cases e; decide
  noForwardNesting := by intro e; cases e; simp [part]
  noBackwardNesting := by intro e; cases e; simp [part]
  noCommonPart := by
    intro e c
    cases e
    cases c <;> simp [part]

def history : PhysicalHistory Node Link Nat Nat where
  frame := frame
  system := .ab
  events := [.ab]
  nodup := by simp
  complete := by intro e _; cases e; simp
  carrier := ATI.Models.natCarrier
  weight := fun _ => 1
  relevant := by
    intro e _
    cases e
    exact Or.inr ⟨True.intro, True.intro⟩
  changes := fun _ s t => s = 0 ∧ t = 1
  change_recorded := by intro e s t _; cases e; simp
  recorded_changes_state := by
    intro e _
    cases e
    exact ⟨0, 1, ⟨rfl, rfl⟩, by decide⟩
  positive := by
    intro e _
    cases e
    change (0 : Nat) < 1
    decide

def pair : PairSystem Node Link Nat Nat where
  history := history
  left := .a
  right := .b
  link := .ab
  whole_is_composite := rfl
  source_link := rfl
  target_link := rfl

theorem whole_has_no_endpoint_interaction :
    ¬ HasEndpointInteraction frame .ab := by
  rintro ⟨other, e, he⟩
  cases e
  rcases he with he | he
  · cases he.1
  · cases he.2

theorem whole_ExR_without_boundary_endpoint_interaction :
    ExR frame .ab ∧ ¬ HasEndpointInteraction frame .ab :=
  ⟨pair_has_whole_ExR pair, whole_has_no_endpoint_interaction⟩

end PairExample

end ATI.PaperI.ManifestationChain
