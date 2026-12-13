import ATI.PaperI.FiniteMeasure
import ATI.Interaction
import ATI.Models

/-!
Reader-integrated formalization of the conditional claims in Paper I.

The paper states these results relative to supplied interaction histories,
positive event magnitudes, and (for network claims) explicit graph structure.
This file formalizes the structural consequences that follow from those
premises.  It does not turn physical realization or graph connectivity into
axioms hidden inside a theorem.
-/
namespace ATI.PaperI.ReaderIntegrated

open ATI.Magnitude
open ATI.PaperI.FiniteMeasure
open ATI.Interaction

/-! D1--D3 bridge. -/

noncomputable def Phi {System Event : Type} (F : Frame System Event)
    (a b : System) : Bool :=
  by
    classical
    exact if Interacts F a b then true else false

theorem phi_true_iff_interacts
    {System Event : Type} (F : Frame System Event) (a b : System) :
    Phi F a b = true ↔ Interacts F a b := by
  simp [Phi]

theorem A1_absence_of_interaction
    {System Event : Type} (F : Frame System Event) (a b : System) :
    ¬ Interacts F a b → Phi F a b = false := by
  intro h
  simp [Phi, h]

theorem A1_phi_zero_iff_no_interaction
    {System Event : Type} (F : Frame System Event) (a b : System) :
    Phi F a b = false ↔ ¬ Interacts F a b := by
  simp [Phi]

/-! The finite complete-history version of Theorem 0.2 is in
NullEquivalence. The earlier interface directly assumed its conclusion and
has been removed. The transition-level A2 predicate remains below. -/

structure A2TransitionLaw (System State : Type) where
  transition : System → State → State → Prop
  manifestation : System → State → State → Prop
  interactionDuring : System → State → State → System → Prop
  manifestation_is_transition : ∀ a s₁ s₂,
    manifestation a s₁ s₂ → transition a s₁ s₂
  interaction_during_transition : ∀ a s₁ s₂ b,
    interactionDuring a s₁ s₂ b → transition a s₁ s₂
  transition_manifestation_iff_interaction : ∀ a s₁ s₂,
    transition a s₁ s₂ →
      (manifestation a s₁ s₂ ↔ ∃ b, interactionDuring a s₁ s₂ b)

theorem A2_noninteracting_transition_is_not_manifestation
    {System State : Type} (A2 : A2TransitionLaw System State)
    (a : System) (s₁ s₂ : State)
    (no_interaction : ∀ b, ¬ A2.interactionDuring a s₁ s₂ b) :
    ¬ A2.manifestation a s₁ s₂ := by
  intro hm
  rcases (A2.transition_manifestation_iff_interaction a s₁ s₂
    (A2.manifestation_is_transition a s₁ s₂ hm)).mp hm with ⟨b, hb⟩
  exact no_interaction b hb

theorem A2_interaction_during_transition_manifests
    {System State : Type} (A2 : A2TransitionLaw System State)
    (a b : System) (s₁ s₂ : State)
    (interaction : A2.interactionDuring a s₁ s₂ b) :
    A2.manifestation a s₁ s₂ :=
  (A2.transition_manifestation_iff_interaction a s₁ s₂
    (A2.interaction_during_transition a s₁ s₂ b interaction)).mpr
    ⟨b, interaction⟩

/-! Maximal-history closure and counterfactual exclusion. -/

structure MaximalHistory (System Event : Type) where
  systemHistory : System → Event → Prop
  maximalFacts : Event → Prop
  history_in_maximal : ∀ s e, systemHistory s e → maximalFacts e

structure MaximalHistoryClosed (System Event : Type)
    extends MaximalHistory System Event where
  maximal_fact_realized : ∀ e, maximalFacts e → ∃ s, systemHistory s e

def SystemHistoryFacts {System Event : Type}
    (M : MaximalHistory System Event) : Event → Prop :=
  fun e => ∃ s, M.systemHistory s e

def HistoryFactEquiv {Event : Type}
    (left right : Event → Prop) : Prop :=
  ∀ e, left e ↔ right e

theorem maximal_history_closed_iff
    {System Event : Type} (M : MaximalHistoryClosed System Event) :
    HistoryFactEquiv (SystemHistoryFacts M.toMaximalHistory) M.maximalFacts := by
  intro e
  constructor
  · rintro ⟨s, hs⟩
    exact M.history_in_maximal s e hs
  · intro h
    exact M.maximal_fact_realized e h

theorem maximal_history_is_union_of_system_histories
    {System Event : Type} (M : MaximalHistoryClosed System Event) :
    ∀ e, M.maximalFacts e ↔ ∃ s, M.systemHistory s e := by
  intro e
  exact (maximal_history_closed_iff M e).symm

def MaximalHistoryClass {System Event : Type}
    (M : MaximalHistory System Event) : Type :=
  { h : Event → Prop // HistoryFactEquiv h M.maximalFacts }

theorem history_fact_equiv_refl
    {Event : Type} (h : Event → Prop) : HistoryFactEquiv h h :=
  fun _ => Iff.rfl

theorem history_fact_equiv_symm
    {Event : Type} {h k : Event → Prop}
    (equiv : HistoryFactEquiv h k) : HistoryFactEquiv k h :=
  fun e => (equiv e).symm

theorem history_fact_equiv_trans
    {Event : Type} {h k l : Event → Prop}
    (hk : HistoryFactEquiv h k) (kl : HistoryFactEquiv k l) :
    HistoryFactEquiv h l :=
  fun e => (hk e).trans (kl e)

theorem maximal_history_class_nonempty
    {System Event : Type} (M : MaximalHistory System Event) :
    Nonempty (MaximalHistoryClass M) := by
  exact ⟨⟨M.maximalFacts, fun _ => Iff.rfl⟩⟩

theorem maximal_history_contains_every_system_fact
    {System Event : Type} (M : MaximalHistory System Event)
    (s : System) (e : Event) (fact : M.systemHistory s e) :
    M.maximalFacts e :=
  M.history_in_maximal s e fact

def OutsideMaximalHistory {System Event : Type}
    (M : MaximalHistory System Event) (s : System) : Prop :=
  ∃ e, M.systemHistory s e ∧ ¬ M.maximalFacts e

theorem no_system_history_outside_maximal_history
    {System Event : Type} (M : MaximalHistory System Event) (s : System) :
    ¬ OutsideMaximalHistory M s := by
  intro h
  rcases h with ⟨e, hs, houtside⟩
  exact houtside (M.history_in_maximal s e hs)

def CounterfactualOutsideFact {Event : Type}
    (maximalFacts : Event → Prop) (candidate : Event → Prop) : Prop :=
  ∃ e, candidate e ∧ ¬ maximalFacts e

theorem no_equivalent_candidate_outside_maximal_history
    {Event : Type} (maximalFacts candidate : Event → Prop)
    (equiv : HistoryFactEquiv candidate maximalFacts) :
    ¬ CounterfactualOutsideFact maximalFacts candidate := by
  intro h
  rcases h with ⟨e, hc, houtside⟩
  exact houtside ((equiv e).mp hc)

theorem closed_history_has_no_external_counterfactual
    {System Event : Type} (M : MaximalHistoryClosed System Event)
    (candidate : Event → Prop)
    (equiv : HistoryFactEquiv candidate M.maximalFacts) :
    ¬ CounterfactualOutsideFact M.maximalFacts candidate :=
  no_equivalent_candidate_outside_maximal_history M.maximalFacts candidate equiv

theorem no_counterfactual_fact_outside_maximal_history
    {System Event : Type} (M : MaximalHistory System Event)
    (s : System) :
    ¬ CounterfactualOutsideFact M.maximalFacts (M.systemHistory s) :=
  no_system_history_outside_maximal_history M s

structure ConsistentActualHistory (Event : Type) where
  facts : Event → Prop
  conflict : Event → Event → Prop
  consistent : ∀ e f, facts e → facts f → ¬ conflict e f

def ActualPath {Event : Type}
    (H : ConsistentActualHistory Event) (path : List Event) : Prop :=
  ∀ e, e ∈ path → H.facts e

def MutuallyExclusivePaths {Event : Type}
    (H : ConsistentActualHistory Event)
    (leftPath rightPath : List Event) : Prop :=
  ∃ e f, e ∈ leftPath ∧ f ∈ rightPath ∧ H.conflict e f

theorem no_two_mutually_exclusive_paths_in_actual_history
    {Event : Type} (H : ConsistentActualHistory Event)
    (leftPath rightPath : List Event)
    (left_actual : ActualPath H leftPath)
    (right_actual : ActualPath H rightPath) :
    ¬ MutuallyExclusivePaths H leftPath rightPath := by
  intro h
  rcases h with ⟨e, f, e_left, f_right, conflict⟩
  exact H.consistent e f (left_actual e e_left) (right_actual f f_right) conflict

def interactionEventHistory {System Event : Type}
    (F : Frame System Event) (a : System) : ATI.PaperI.History.Record Event :=
  InHistory F a

theorem interaction_event_in_history
    {System Event : Type} (F : Frame System Event) (a : System) (e : Event)
    (h : interactionEventHistory F a e) :
    ExR F a := ⟨e, h⟩

theorem relational_existence_has_history_event
    {System Event : Type} (F : Frame System Event) (a : System)
    (h : ExR F a) : ∃ e, interactionEventHistory F a e := by
  exact h

theorem relational_existence_iff_history_nonempty
    {System Event : Type} (F : Frame System Event) (a : System) :
    ExR F a ↔ ∃ e, interactionEventHistory F a e := by
  constructor
  · exact relational_existence_has_history_event F a
  · intro h
    exact interaction_event_in_history F a h.choose h.choose_spec

def RelationalIdentity {System Event : Type}
    (F : Frame System Event) (a b : System) : Prop :=
  ATI.PaperI.History.Same (interactionEventHistory F a)
    (interactionEventHistory F b)

theorem equal_relational_histories_give_identity
    {System Event : Type} (F : Frame System Event) (a b : System)
    (same : ATI.PaperI.History.Same (interactionEventHistory F a)
      (interactionEventHistory F b)) :
    RelationalIdentity F a b :=
  same

theorem erasing_interaction_event_changes_relational_history
    {System Event : Type} (F : Frame System Event) (a : System) (e : Event)
    (occurred : interactionEventHistory F a e) :
    ¬ ATI.PaperI.History.Same (interactionEventHistory F a)
      (ATI.PaperI.History.erase (interactionEventHistory F a) e) := by
  exact ATI.PaperI.History.erasing_constituent_changes_record
    (interactionEventHistory F a) e occurred

structure MeasuredInteractionHistory (System Event Value : Type) where
  carrier : Carrier Value
  frame : Frame System Event
  system : System
  weight : Event → Value
  enumeration : ATI.PaperI.FiniteMeasure.Enumeration
    (interactionEventHistory frame system)
  positive : ∀ e, e ∈ enumeration.events → carrier.lt carrier.zero (weight e)

def MeasuredInteractionHistory.M {System Event Value : Type}
    (H : MeasuredInteractionHistory System Event Value) : Value :=
  ATI.PaperI.FiniteMeasure.amount H.carrier H.weight H.enumeration

theorem measured_history_nonempty_of_relational_existence
    {System Event Value : Type}
    (H : MeasuredInteractionHistory System Event Value)
    (h : ExR H.frame H.system) : H.enumeration.events ≠ [] := by
  intro hempty
  obtain ⟨e, he⟩ := relational_existence_has_history_event H.frame H.system h
  have hmem : e ∈ H.enumeration.events :=
    (H.enumeration.represents e).mpr he
  simpa [hempty] using hmem

theorem measured_history_M_positive_of_relational_existence
    {System Event Value : Type}
    (H : MeasuredInteractionHistory System Event Value)
    (h : ExR H.frame H.system) :
    H.carrier.lt H.carrier.zero H.M := by
  unfold MeasuredInteractionHistory.M
  exact ATI.PaperI.FiniteMeasure.positive_total_of_nonempty
    H.carrier H.weight H.enumeration.events H.positive
    (measured_history_nonempty_of_relational_existence H h)

theorem measured_history_fresh_event_increases_M
    {System Event Value : Type}
    (H : MeasuredInteractionHistory System Event Value)
    (e : Event) (fresh : ¬ interactionEventHistory H.frame H.system e)
    (positive : H.carrier.lt H.carrier.zero (H.weight e)) :
    H.carrier.lt H.M
      (ATI.PaperI.FiniteMeasure.amount H.carrier H.weight
        (ATI.PaperI.FiniteMeasure.insert H.enumeration e fresh)) := by
  unfold MeasuredInteractionHistory.M
  exact ATI.PaperI.FiniteMeasure.fresh_positive_event_increases_amount
    H.carrier H.weight H.enumeration e fresh positive

theorem measured_history_amount_independent_of_enumeration
    {System Event Value : Type}
    (H : MeasuredInteractionHistory System Event Value)
    {k : ATI.PaperI.History.Record Event}
    (other : ATI.PaperI.FiniteMeasure.Enumeration k)
    (same : ATI.PaperI.History.Same
      (interactionEventHistory H.frame H.system) k) :
    H.M = ATI.PaperI.FiniteMeasure.amount H.carrier H.weight other := by
  unfold MeasuredInteractionHistory.M
  exact ATI.PaperI.FiniteMeasure.same_history_same_amount
    H.carrier H.weight H.enumeration other same

structure HistoryPrefixExtension (Event Value : Type) where
  carrier : Carrier Value
  weight : Event → Value
  earlier : List Event
  added : List Event
  later : List Event
  later_is_extension : later = earlier ++ added
  positive_added : ∀ e, e ∈ added → carrier.lt carrier.zero (weight e)

def HistoryPrefixExtension.earlierM {Event Value : Type}
    (H : HistoryPrefixExtension Event Value) : Value :=
  total H.carrier H.weight H.earlier

def HistoryPrefixExtension.laterM {Event Value : Type}
    (H : HistoryPrefixExtension Event Value) : Value :=
  total H.carrier H.weight H.later

theorem history_prefix_M_monotone
    {Event Value : Type} (H : HistoryPrefixExtension Event Value) :
    LE H.carrier H.earlierM H.laterM := by
  cases hadded : H.added with
  | nil =>
      simp [HistoryPrefixExtension.earlierM,
        HistoryPrefixExtension.laterM, H.later_is_extension, hadded]
      exact Or.inl rfl
  | cons e es =>
      have hpos : H.carrier.lt H.carrier.zero
          (total H.carrier H.weight (e :: es)) := by
        have positive_cons : ∀ x, x ∈ e :: es →
            H.carrier.lt H.carrier.zero (H.weight x) := by
          intro x hx
          apply H.positive_added x
          simpa [hadded] using hx
        exact ATI.PaperI.FiniteMeasure.positive_total_of_nonempty
          H.carrier H.weight (e :: es) positive_cons (by simp)
      rw [HistoryPrefixExtension.laterM, H.later_is_extension, hadded,
        total_append]
      exact Or.inr (Magnitude.grows_by_positive H.carrier
        (total H.carrier H.weight H.earlier) _ hpos)

theorem history_prefix_M_strict
    {Event Value : Type} (H : HistoryPrefixExtension Event Value)
    (nonempty : H.added ≠ []) :
    H.carrier.lt H.earlierM H.laterM := by
  cases hadded : H.added with
  | nil => exact False.elim (nonempty hadded)
  | cons e es =>
      have hpos : H.carrier.lt H.carrier.zero
          (total H.carrier H.weight (e :: es)) := by
        have positive_cons : ∀ x, x ∈ e :: es →
            H.carrier.lt H.carrier.zero (H.weight x) := by
          intro x hx
          apply H.positive_added x
          simpa [hadded] using hx
        exact ATI.PaperI.FiniteMeasure.positive_total_of_nonempty
          H.carrier H.weight (e :: es) positive_cons (by simp)
      rw [HistoryPrefixExtension.laterM, H.later_is_extension, hadded,
        total_append]
      exact Magnitude.grows_by_positive H.carrier
        (total H.carrier H.weight H.earlier) _ hpos

def HistoryStateM {Value : Type} (C : Carrier Value)
    (increment : Nat → Value) (index : Nat) : Value :=
  cumulative C increment index

def DerivedTimeOrder {Value : Type} (C : Carrier Value)
    (increment : Nat → Value) (i j : Nat) : Prop :=
  LE C (HistoryStateM C increment i) (HistoryStateM C increment j)

theorem derived_time_order_iff_prefix_order
    {Value : Type} (C : Carrier Value) (increment : Nat → Value)
    (positive : ∀ n, C.lt C.zero (increment n)) (i j : Nat) :
    DerivedTimeOrder C increment i j ↔ i ≤ j := by
  exact cumulative_order_iff_index_order C increment positive i j

theorem derived_time_order_reflexive
    {Value : Type} (C : Carrier Value) (increment : Nat → Value) (i : Nat) :
    DerivedTimeOrder C increment i i := by
  exact le_refl C (HistoryStateM C increment i)

theorem history_freeze_when_no_new_events
    {Event Value : Type} (C : Carrier Value) (weight : Event → Value)
    (history : List Event) :
    total C weight (history ++ ([] : List Event)) = total C weight history := by
  simpa using (total_append C weight history ([] : List Event)).symm

theorem history_freeze_preserves_M
    {Event Value : Type} (C : Carrier Value) (weight : Event → Value)
    (history : List Event) (no_new : List Event) (no_new_eq : no_new = []) :
    total C weight history = total C weight (history ++ no_new) := by
  subst no_new
  exact (history_freeze_when_no_new_events C weight history).symm

/-! A pure formal referent has no independent relational manifestation.
    Its physical realization, if any, belongs to the realizing system's
    history rather than to the referent itself. -/

def PureFormalReferent {System Event : Type}
    (F : Frame System Event) (a : System) : Prop :=
  ¬ ExR F a

theorem pure_formal_has_no_relational_existence
    {System Event : Type} (F : Frame System Event) (a : System)
    (h : PureFormalReferent F a) : ¬ ExR F a := h

/-- Every recorded occurrence belongs to the system, internally or at its
    boundary. Completeness of this history is a separate modeling obligation. -/
structure InteractionHistory (System Event : Type) where
  frame : Frame System Event
  events : System → List Event
  relevant : ∀ a e, e ∈ events a → InHistory frame a e

theorem recorded_event_implies_relational_existence
    {System Event : Type} (H : InteractionHistory System Event)
    (a : System) (e : Event) (he : e ∈ H.events a) : ExR H.frame a := by
  exact ⟨e, H.relevant a e he⟩

theorem pure_formal_history_is_empty
    {System Event : Type} (H : InteractionHistory System Event)
    (a : System) (h : PureFormalReferent H.frame a) :
    H.events a = [] := by
  cases hevents : H.events a with
  | nil => rfl
  | cons e es =>
      have he : e ∈ H.events a := hevents ▸ List.mem_cons_self
      exact False.elim (h (recorded_event_implies_relational_existence H a e he))

def pureFormalMagnitude {System Event Value : Type}
    (C : Carrier Value) (weight : Event → Value)
    (H : InteractionHistory System Event) (a : System) : Value :=
  total C weight (H.events a)

theorem pure_formal_magnitude_zero
    {System Event Value : Type} (C : Carrier Value)
    (weight : Event → Value) (H : InteractionHistory System Event)
    (a : System) (h : PureFormalReferent H.frame a) :
    pureFormalMagnitude C weight H a = C.zero := by
  unfold pureFormalMagnitude
  rw [pure_formal_history_is_empty H a h]
  rfl

theorem D3_self_manifestation_is_false
    {System Event : Type} (F : Frame System Event) (a : System) :
    Phi F a a = false := by
  simp [Phi, no_self_interaction F a]

/-! L-IBM now uses actual system parts and event endpoints in SystemBoundary. -/

/-! T6 and endpoint counting now use actual event endpoints in NetworkHistory.
T7 and T8 follow from total_append and history_freeze_when_no_new_events. -/

theorem T9_history_extension_is_irreversible
    {Event Value : Type} (H : HistoryPrefixExtension Event Value)
    (nonempty : H.added ≠ []) :
    H.carrier.lt H.earlierM H.laterM :=
  history_prefix_M_strict H nonempty

theorem T9_history_extension_cannot_decrease
    {Event Value : Type} (H : HistoryPrefixExtension Event Value) :
    LE H.carrier H.earlierM H.laterM :=
  history_prefix_M_monotone H

/-! T9: cumulative M is monotone, and strictly grows across a nonempty
positive interval. -/

theorem irreversibility_of_cumulative_M
    (C : Carrier Nat) (increment : Nat → Nat)
    (positive : ∀ n, C.lt C.zero (increment n)) {i j : Nat} (hij : i ≤ j) :
    LE C (cumulative C increment i) (cumulative C increment j) :=
  cumulative_monotone C increment positive hij

theorem strict_irreversibility_of_cumulative_M
    (C : Carrier Nat) (increment : Nat → Nat)
    (positive : ∀ n, C.lt C.zero (increment n)) {i j : Nat} (hij : i < j) :
    C.lt (cumulative C increment i) (cumulative C increment j) :=
  cumulative_strict C increment positive hij

/-! T10: a supplied interaction chain gives relational existence at each
node; absence of the A-C edge remains an explicit fact. -/

theorem interaction_chain_has_three_relationally_existing_systems
    {System Event : Type} (F : Frame System Event)
    (a b c : System) (ab : Interacts F a b) (bc : Interacts F b c)
    (no_ac : ¬ Interacts F a c) :
    ExR F a ∧ ExR F b ∧ ExR F c ∧ ¬ Interacts F a c := by
  refine ⟨endpoint_interaction_implies_ExR F a ⟨b, ab⟩, ?_,
    endpoint_interaction_implies_ExR F c ⟨b, interacts_symmetric F b c bc⟩, no_ac⟩
  exact endpoint_interaction_implies_ExR F b
    ⟨a, interacts_symmetric F a b ab⟩

/-! T11: a relationally existing whole has an interacting pair somewhere in
its full history; that pair need not have the whole as an endpoint. -/

theorem relational_existence_has_pair_witness
    {System Event : Type} (F : Frame System Event) (a : System)
    (ha : ExR F a) :
    ∃ e, InHistory F a e ∧
      Interacts F (F.source e) (F.target e) := by
  rcases ha with ⟨e, he⟩
  exact ⟨e, he, ⟨e, Or.inl ⟨rfl, rfl⟩⟩⟩

structure MinimumExistencePair (System Event : Type) where
  frame : Frame System Event
  left : System
  right : System
  event : Event
  occurs : (frame.source event = left ∧ frame.target event = right) ∨
    (frame.source event = right ∧ frame.target event = left)
  distinct : left ≠ right

theorem relational_existence_has_minimum_pair
    {System Event : Type} (F : Frame System Event) (a : System)
    (ha : ExR F a) :
    ∃ pair : MinimumExistencePair System Event,
      InHistory F a pair.event := by
  rcases ha with ⟨e, he⟩
  refine ⟨{
    frame := F
    left := F.source e
    right := F.target e
    event := e
    occurs := Or.inl ⟨rfl, rfl⟩
    distinct := F.distinct e }, he⟩

/-! T12a: a maximal system cannot be an internal self-edge when its
interaction frame enforces distinct endpoints. -/

theorem no_omniscient_self_interaction
    {System Event : Type} (F : Frame System Event) (whole : System) :
    ¬ Interacts F whole whole :=
  no_self_interaction F whole

/-! Two- and three-system event histories are formalized in NetworkHistory.
The old self-equalities and bare competition predicates have been removed. -/

/-! T-DEG: a finite round with at most `bound` magnitude per active edge
has growth bounded by degree times that bound. -/

theorem finite_round_growth_bound
    (weights : List Nat) (bound : Nat)
    (each_bound : ∀ w, w ∈ weights → w ≤ bound) :
    Magnitude.total ATI.Models.natCarrier id weights ≤ weights.length * bound := by
  induction weights with
  | nil => simp [Magnitude.total, ATI.Models.natCarrier]
  | cons w ws ih =>
      have hw : w ≤ bound := each_bound w List.mem_cons_self
      have hws : ∀ z, z ∈ ws → z ≤ bound := by
        intro z hz
        exact each_bound z (List.mem_cons_of_mem w hz)
      have ih' := ih hws
      change w + Magnitude.total ATI.Models.natCarrier id ws ≤
        (ws.length + 1) * bound
      rw [Nat.add_mul]
      omega

theorem total_le_total_append_nat
    (left right : List Nat) :
    Magnitude.total ATI.Models.natCarrier id left ≤
      Magnitude.total ATI.Models.natCarrier id (left ++ right) := by
  rw [Magnitude.total_append]
  change Magnitude.total ATI.Models.natCarrier id left ≤
    Magnitude.total ATI.Models.natCarrier id left +
      Magnitude.total ATI.Models.natCarrier id right
  exact Nat.le_add_right _ _

theorem bridge_boundary_dominates_endpoint_histories
    (ab bc : List Nat) :
    Magnitude.total ATI.Models.natCarrier id ab ≤
        Magnitude.total ATI.Models.natCarrier id (ab ++ bc) ∧
      Magnitude.total ATI.Models.natCarrier id bc ≤
        Magnitude.total ATI.Models.natCarrier id (ab ++ bc) := by
  constructor
  · exact total_le_total_append_nat ab bc
  · rw [Magnitude.total_append]
    change Magnitude.total ATI.Models.natCarrier id bc ≤
      Magnitude.total ATI.Models.natCarrier id ab +
        Magnitude.total ATI.Models.natCarrier id bc
    exact Nat.le_add_left _ _

/-! A finite undirected graph interface for T-ART/T-CON.  Finiteness is
represented by an explicit vertex list; graph laws remain separate premises.
-/

structure FiniteGraph (Vertex : Type) where
  vertices : List Vertex
  neighbors : Vertex → List Vertex
  neighbor_mem : ∀ v, ∀ w, w ∈ neighbors v → w ∈ vertices
  symmetric : ∀ v w, w ∈ neighbors v ↔ v ∈ neighbors w
  loopless : ∀ v, v ∉ neighbors v

def frozenNeighbors {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen : Vertex) (v : Vertex) : List Vertex :=
  if v = frozen then [] else G.neighbors v |>.filter (· ≠ frozen)

theorem frozen_vertex_has_no_neighbors
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen : Vertex) :
    frozenNeighbors G frozen frozen = [] := by
  simp [frozenNeighbors]

theorem frozen_neighbors_avoid_frozen
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen v w : Vertex)
    (hw : w ∈ frozenNeighbors G frozen v) : w ≠ frozen := by
  by_cases hv : v = frozen
  · simp [frozenNeighbors, hv] at hw
  · simp [frozenNeighbors, hv] at hw
    exact hw.2

theorem frozen_neighbors_symmetric
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen v w : Vertex) :
    w ∈ frozenNeighbors G frozen v ↔
      v ∈ frozenNeighbors G frozen w := by
  by_cases hv : v = frozen
  · subst v
    simp [frozenNeighbors]
  · by_cases hw : w = frozen
    · subst w
      simp [frozenNeighbors]
    · simp [frozenNeighbors, hv, hw, G.symmetric v w]

def Incident {Vertex : Type} (G : FiniteGraph Vertex) (v w : Vertex) : Prop :=
  w ∈ G.neighbors v

def FrozenIncident {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen v w : Vertex) : Prop :=
  w ∈ frozenNeighbors G frozen v

theorem freeze_removes_incident_edges
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen w : Vertex) :
    ¬ FrozenIncident G frozen frozen w := by
  intro h
  change w ∈ frozenNeighbors G frozen frozen at h
  rw [frozen_vertex_has_no_neighbors G frozen] at h
  simpa using h

/-! Paths and the local articulation consequence. -/

inductive Walk {Vertex : Type} (G : FiniteGraph Vertex)
    (start : Vertex) : Vertex → Prop
  | refl : Walk G start start
  | step {middle endpoint : Vertex} :
      Walk G start middle → endpoint ∈ G.neighbors middle →
        Walk G start endpoint

inductive FrozenWalk {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen : Vertex) (start : Vertex) : Vertex → Prop
  | refl (start_ne : start ≠ frozen) : FrozenWalk G frozen start start
  | step {middle endpoint : Vertex} :
      FrozenWalk G frozen start middle →
      endpoint ∈ frozenNeighbors G frozen middle →
        FrozenWalk G frozen start endpoint

theorem frozen_walk_endpoint_avoids
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen start endpoint : Vertex)
    (path : FrozenWalk G frozen start endpoint) :
    endpoint ≠ frozen := by
  induction path with
  | refl h => exact h
  | @step middle endpoint path edge ih =>
      exact frozen_neighbors_avoid_frozen G frozen middle endpoint edge

theorem frozen_walk_is_original_walk
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen start endpoint : Vertex)
    (path : FrozenWalk G frozen start endpoint) :
    Walk G start endpoint := by
  induction path with
  | refl _ => exact Walk.refl
  | @step middle endpoint path edge ih =>
      by_cases hm : middle = frozen
      · simp [frozenNeighbors, hm] at edge
      · apply Walk.step ih
        have edge' : endpoint ∈ G.neighbors middle ∧ endpoint ≠ frozen := by
          simpa [frozenNeighbors, hm] using edge
        exact edge'.1

theorem frozen_walk_append
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen start middle endpoint : Vertex)
    (leftPath : FrozenWalk G frozen start middle)
    (rightPath : FrozenWalk G frozen middle endpoint) :
    FrozenWalk G frozen start endpoint := by
  induction rightPath with
  | refl h => exact leftPath
  | @step next endpoint path edge ih =>
      exact FrozenWalk.step ih edge

theorem frozen_walk_symm
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen start endpoint : Vertex)
    (path : FrozenWalk G frozen start endpoint) :
    FrozenWalk G frozen endpoint start := by
  induction path with
  | refl h => exact FrozenWalk.refl h
  | @step middle endpoint path edge ih =>
      have endpoint_ne : endpoint ≠ frozen :=
        frozen_neighbors_avoid_frozen G frozen middle endpoint edge
      have edgeBack : FrozenWalk G frozen endpoint middle :=
        FrozenWalk.step (middle := endpoint) (FrozenWalk.refl endpoint_ne)
          ((frozen_neighbors_symmetric G frozen middle endpoint).mp edge)
      exact frozen_walk_append G frozen endpoint middle start edgeBack ih

def SeparatesAfterFreeze
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen left right : Vertex) : Prop :=
  ¬ FrozenWalk G frozen left right

theorem articulation_freeze_separates
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen left right : Vertex)
    (articulation : SeparatesAfterFreeze G frozen left right) :
    ¬ FrozenWalk G frozen left right :=
  articulation

def FrozenReachable
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen left right : Vertex) : Prop :=
  left ≠ frozen ∧ right ≠ frozen ∧ Nonempty (FrozenWalk G frozen left right)

theorem frozen_reachable_refl
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen v : Vertex) (hv : v ≠ frozen) :
    FrozenReachable G frozen v v := by
  exact ⟨hv, hv, ⟨FrozenWalk.refl hv⟩⟩

theorem frozen_reachable_symm
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen v w : Vertex)
    (h : FrozenReachable G frozen v w) :
    FrozenReachable G frozen w v := by
  rcases h with ⟨hv, hw, ⟨path⟩⟩
  exact ⟨hw, hv, ⟨frozen_walk_symm G frozen v w path⟩⟩

theorem frozen_reachable_trans
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen u v w : Vertex)
    (h₁ : FrozenReachable G frozen u v)
    (h₂ : FrozenReachable G frozen v w) :
    FrozenReachable G frozen u w := by
  rcases h₁ with ⟨hu, hv, ⟨leftPath⟩⟩
  rcases h₂ with ⟨_, hw, ⟨rightPath⟩⟩
  exact ⟨hu, hw, ⟨frozen_walk_append G frozen u v w leftPath rightPath⟩⟩

def FrozenComponent
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen representative : Vertex) : Vertex → Prop :=
  fun v => FrozenReachable G frozen representative v

theorem frozen_component_refl
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen representative : Vertex)
    (h : representative ≠ frozen) :
    FrozenComponent G frozen representative representative :=
  frozen_reachable_refl G frozen representative h

theorem frozen_component_equiv
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (frozen representative v w : Vertex)
    (hv : FrozenComponent G frozen representative v)
    (hw : FrozenComponent G frozen representative w) :
    FrozenReachable G frozen v w := by
  exact frozen_reachable_trans G frozen v representative w
    (frozen_reachable_symm G frozen representative v hv) hw

def ArticulationPoint
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (cut : Vertex) : Prop :=
  ∃ left right : Vertex,
    left ≠ cut ∧ right ≠ cut ∧
    Walk G left right ∧ SeparatesAfterFreeze G cut left right

theorem articulation_point_separates_frozen_components
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (cut : Vertex)
    (h : ArticulationPoint G cut) :
    ∃ left right : Vertex,
      left ≠ cut ∧ right ≠ cut ∧
      Walk G left right ∧
      ¬ FrozenReachable G cut left right := by
  rcases h with ⟨left, right, hleft, hright, hpath, hsep⟩
  exact ⟨left, right, hleft, hright, hpath,
    fun hconn => by
      rcases hconn.2.2 with ⟨path⟩
      exact hsep path⟩

theorem articulation_point_has_disconnected_witness
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (cut : Vertex)
    (h : ArticulationPoint G cut) :
    ∃ left right : Vertex,
      left ≠ cut ∧ right ≠ cut ∧ Walk G left right ∧
        ¬ FrozenWalk G cut left right := h

/-- The two witnesses represent different reachability components in the
    remaining graph. This is stronger than merely naming an unreachable pair. -/
theorem articulation_point_has_two_frozen_components
    {Vertex : Type} [DecidableEq Vertex]
    (G : FiniteGraph Vertex) (cut : Vertex)
    (h : ArticulationPoint G cut) :
    ∃ left right : Vertex,
      left ≠ cut ∧ right ≠ cut ∧
      FrozenComponent G cut left ≠ FrozenComponent G cut right := by
  rcases h with ⟨left, right, hleft, hright, _, hseparate⟩
  refine ⟨left, right, hleft, hright, ?_⟩
  intro same
  have right_reaches_right : FrozenComponent G cut right right :=
    frozen_component_refl G cut right hright
  have left_reaches_right : FrozenComponent G cut left right := by
    rw [same]
    exact right_reaches_right
  rcases left_reaches_right.2.2 with ⟨path⟩
  exact hseparate path

inductive ChainVertex where
  | left | middle | right
  deriving DecidableEq

def chainGraph : FiniteGraph ChainVertex where
  vertices := [.left, .middle, .right]
  neighbors
    | .left => [.middle]
    | .middle => [.left, .right]
    | .right => [.middle]
  neighbor_mem := by
    intro v w hw
    cases v <;> cases w <;> simp_all
  symmetric := by
    intro v w
    cases v <;> cases w <;> decide
  loopless := by
    intro v
    cases v <;> decide

theorem chainGraph_left_to_right : Walk chainGraph .left .right := by
  apply Walk.step (middle := .middle)
  · apply Walk.step (middle := .left)
    · exact Walk.refl
    · decide
  · decide

theorem chainGraph_middle_is_articulation :
    ArticulationPoint chainGraph .middle := by
  refine ⟨.left, .right, by decide, by decide, chainGraph_left_to_right, ?_⟩
  intro path
  cases path with
  | @step middle endpoint path edge =>
      cases middle <;> simp [frozenNeighbors, chainGraph] at edge

theorem T26_chain_bridge_freeze_collapses_path :
    ArticulationPoint chainGraph .middle :=
  chainGraph_middle_is_articulation

/-! Connectivity and connected components. -/

def Reachable {Vertex : Type} (G : FiniteGraph Vertex)
    (left right : Vertex) : Prop := Nonempty (Walk G left right)

theorem reachable_refl {Vertex : Type} (G : FiniteGraph Vertex) (v : Vertex) :
    Reachable G v v :=
  ⟨Walk.refl⟩

theorem walk_trans {Vertex : Type} (G : FiniteGraph Vertex)
    {a b c : Vertex} (leftPath : Walk G a b) (rightPath : Walk G b c) :
    Walk G a c := by
  induction rightPath generalizing a with
  | refl => exact leftPath
  | @step middle endpoint path edge ih =>
      exact Walk.step (ih leftPath) edge

theorem walk_symm {Vertex : Type} (G : FiniteGraph Vertex)
    {left right : Vertex} (path : Walk G left right) : Walk G right left := by
  induction path with
  | refl => exact Walk.refl
  | @step middle endpoint path edge ih =>
      apply walk_trans G
        (Walk.step (G := G) (start := endpoint) (middle := endpoint)
          (endpoint := middle) Walk.refl ((G.symmetric middle endpoint).mp edge))
        ih

theorem reachable_symm {Vertex : Type} (G : FiniteGraph Vertex)
    {left right : Vertex} (h : Reachable G left right) :
    Reachable G right left := by
  rcases h with ⟨path⟩
  exact ⟨walk_symm G path⟩

theorem reachable_trans {Vertex : Type} (G : FiniteGraph Vertex)
    {a b c : Vertex} (hab : Reachable G a b) (hbc : Reachable G b c) :
    Reachable G a c := by
  rcases hab with ⟨leftPath⟩
  rcases hbc with ⟨rightPath⟩
  exact ⟨walk_trans G leftPath rightPath⟩

def ConnectedComponent {Vertex : Type} (G : FiniteGraph Vertex)
    (representative : Vertex) : Vertex → Prop :=
  fun v => Reachable G representative v

theorem connected_component_refl {Vertex : Type} (G : FiniteGraph Vertex)
    (representative : Vertex) : ConnectedComponent G representative representative :=
  reachable_refl G representative

theorem connected_component_symmetric {Vertex : Type} (G : FiniteGraph Vertex)
    (representative v : Vertex)
    (h : ConnectedComponent G representative v) :
    Reachable G v representative :=
  reachable_symm G h

theorem connected_component_transitive {Vertex : Type} (G : FiniteGraph Vertex)
    (representative v w : Vertex)
    (hv : ConnectedComponent G representative v)
    (hw : Reachable G v w) :
    ConnectedComponent G representative w :=
  reachable_trans G hv hw

theorem connected_component_membership_iff {Vertex : Type}
    (G : FiniteGraph Vertex) (representative v w : Vertex)
    (hv : ConnectedComponent G representative v) :
    ConnectedComponent G representative w ↔ Reachable G v w := by
  constructor
  · intro hw
    exact reachable_trans G (reachable_symm G hv) hw
  · intro hvw
    exact connected_component_transitive G representative v w hv hvw

theorem connected_components_overlap {Vertex : Type}
    (G : FiniteGraph Vertex) (r s v : Vertex)
    (h : ConnectedComponent G r s) :
    ConnectedComponent G r v ↔ ConnectedComponent G s v := by
  constructor
  · intro hr
    exact connected_component_transitive G s r v
      (reachable_symm G h) (reachable_trans G hr (reachable_refl G v))
  · intro hs
    exact connected_component_transitive G r s v h hs

theorem no_interaction_no_cumulative_growth
    {Value : Type} (C : Carrier Value) (rounds : Nat) :
    cumulative C (fun _ => C.zero) rounds = C.zero := by
  induction rounds with
  | zero => rfl
  | succ n ih =>
      change C.add (cumulative C (fun _ => C.zero) n) C.zero = C.zero
      rw [ih, C.zero_add]

end ATI.PaperI.ReaderIntegrated
