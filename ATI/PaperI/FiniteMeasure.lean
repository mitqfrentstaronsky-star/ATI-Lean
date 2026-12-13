import ATI.PaperI.History
import ATI.Magnitude

/-!
Finite bridge from event-occurrence records to D5's additive accounting.
An enumeration lists every occurrence exactly once; its order is presentation
order, not a total causal order. Existence of a finite enumeration is explicit.
Neither arbitrary/infinite histories nor a physical realization of the supplied
event weights are established here. This module adds no normative inference.
-/
namespace ATI.PaperI.FiniteMeasure
universe u v

variable {Event : Type u} {V : Type v}

structure Enumeration (history : History.Record Event) where
  events : List Event
  nodup : events.Nodup
  represents : ∀ e, e ∈ events ↔ history e

/-- Equal membership determines a permutation only for duplicate-free lists. -/
theorem perm_of_same_occurrences (xs ys : List Event)
    (hx : xs.Nodup) (hy : ys.Nodup)
    (same : ∀ e, e ∈ xs ↔ e ∈ ys) : xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons y ys =>
      have bad := (same y).mpr List.mem_cons_self
      cases bad
  | cons x xs ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp hx
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨(same x).mp List.mem_cons_self, ih _ tail (hy.erase x) ?_⟩
    intro e
    rw [hy.mem_erase_iff]
    constructor
    · intro he
      refine ⟨?_, (same e).mp (List.mem_cons_of_mem x he)⟩
      intro eq
      exact absent (eq ▸ he)
    · intro he
      have hm := (same e).mpr he.2
      rcases List.mem_cons.mp hm with eq | ht
      · exact False.elim (he.1 eq)
      · exact ht

theorem enumerations_perm {h k : History.Record Event}
    (a : Enumeration h) (b : Enumeration k) (same : History.Same h k) :
    a.events.Perm b.events :=
  perm_of_same_occurrences a.events b.events a.nodup b.nodup
    (fun e => (a.represents e).trans ((same e).trans (b.represents e).symm))

def amount (C : Magnitude.Carrier V) (weight : Event → V)
    {h : History.Record Event} (a : Enumeration h) : V :=
  Magnitude.total C weight a.events

theorem same_history_same_amount (C : Magnitude.Carrier V) (weight : Event → V)
    {h k : History.Record Event} (a : Enumeration h) (b : Enumeration k)
    (same : History.Same h k) : amount C weight a = amount C weight b :=
  Magnitude.total_perm C weight (enumerations_perm a b same)

theorem amount_independent_of_enumeration (C : Magnitude.Carrier V)
    (weight : Event → V) {h : History.Record Event} (a b : Enumeration h) :
    amount C weight a = amount C weight b :=
  same_history_same_amount C weight a b (History.same_refl h)

/-- Adding a fresh occurrence changes the record without duplicating an event. -/
def insert {h : History.Record Event} (a : Enumeration h) (e : Event)
    (fresh : ¬ h e) : Enumeration (fun x => x = e ∨ h x) where
  events := e :: a.events
  nodup := List.nodup_cons.mpr ⟨fun he => fresh ((a.represents e).mp he), a.nodup⟩
  represents := by
    intro x
    simp only [List.mem_cons, a.represents]

theorem amount_insert (C : Magnitude.Carrier V) (weight : Event → V)
    {h : History.Record Event} (a : Enumeration h) (e : Event) (fresh : ¬ h e) :
    amount C weight (insert a e fresh) = C.add (weight e) (amount C weight a) := rfl

theorem fresh_positive_event_increases_amount (C : Magnitude.Carrier V)
    (weight : Event → V) {h : History.Record Event} (a : Enumeration h)
    (e : Event) (fresh : ¬ h e) (positive : C.lt C.zero (weight e)) :
    C.lt (amount C weight a) (amount C weight (insert a e fresh)) := by
  rw [amount_insert, C.add_comm]
  exact Magnitude.grows_by_positive C _ _ positive

/-- The growth result is independent of where the new event is listed. -/
theorem fresh_extension_increases_amount (C : Magnitude.Carrier V)
    (weight : Event → V) {h k : History.Record Event}
    (a : Enumeration h) (b : Enumeration k) (e : Event)
    (fresh : ¬ h e) (positive : C.lt C.zero (weight e))
    (extension : History.Same (fun x => x = e ∨ h x) k) :
    C.lt (amount C weight a) (amount C weight b) := by
  rw [← same_history_same_amount C weight (insert a e fresh) b extension]
  exact fresh_positive_event_increases_amount C weight a e fresh positive

/-- Regression boundary: equal support alone does not prevent double counting. -/
theorem duplicate_occurrence_overcounts (C : Magnitude.Carrier V)
    (weight : Event → V) (e : Event) (positive : C.lt C.zero (weight e)) :
    (∀ x, x ∈ [e] ↔ x ∈ [e, e]) ∧
    C.lt (Magnitude.total C weight [e]) (Magnitude.total C weight [e, e]) := by
  constructor
  · intro x
    simp
  · simp only [Magnitude.total, C.add_zero]
    exact Magnitude.grows_by_positive C _ _ positive

theorem positive_total_of_nonempty (C : Magnitude.Carrier V) (weight : Event → V)
    (events : List Event) (positive : ∀ e, e ∈ events → C.lt C.zero (weight e))
    (nonempty : events ≠ []) : C.lt C.zero (Magnitude.total C weight events) := by
  induction events with
  | nil => exact False.elim (nonempty rfl)
  | cons e es ih =>
    have headPositive := positive e List.mem_cons_self
    cases es with
    | nil => simpa [Magnitude.total, C.add_zero] using headPositive
    | cons f fs =>
      have tailPositive := ih (fun a ha => positive a (List.mem_cons_of_mem e ha))
        (by intro h; cases h)
      have growth := Magnitude.grows_by_positive C
        (Magnitude.total C weight (f :: fs)) (weight e) headPositive
      rw [C.add_comm] at growth
      exact C.lt_trans _ _ _ tailPositive growth

/-- Omitting any positive occurrence strictly lowers a finite total. No numeric
embedding, subtraction, or total order on the magnitude carrier is needed. -/
theorem omitted_event_strictly_lowers_total (C : Magnitude.Carrier V)
    (weight : Event → V) (events : List Event) (keep : Event → Bool)
    (positive : ∀ e, e ∈ events → C.lt C.zero (weight e))
    (missing : ∃ e, e ∈ events ∧ keep e = false) :
    C.lt (Magnitude.total C weight (events.filter keep)) (Magnitude.total C weight events) := by
  have partition : C.add (Magnitude.total C weight (events.filter keep))
      (Magnitude.total C weight (events.filter (fun e => !keep e))) =
      Magnitude.total C weight events :=
    (Magnitude.total_append C weight _ _).symm.trans
      (Magnitude.total_perm C weight (List.filter_append_perm keep events))
  have rejectedPositive := positive_total_of_nonempty C weight
    (events.filter (fun e => !keep e))
    (fun e he => positive e (List.mem_filter.mp he).1) (by
      obtain ⟨e, he, hk⟩ := missing
      intro empty
      have member : e ∈ events.filter (fun a => !keep a) := by simp [List.mem_filter, he, hk]
      rw [empty] at member
      cases member)
  rw [← partition]
  exact Magnitude.grows_by_positive C _ _ rejectedPositive

theorem filtered_total_eq_iff_all_events_present (C : Magnitude.Carrier V)
    (weight : Event → V) (events : List Event) (keep : Event → Bool)
    (positive : ∀ e, e ∈ events → C.lt C.zero (weight e)) :
    Magnitude.total C weight (events.filter keep) = Magnitude.total C weight events ↔
      ∀ e, e ∈ events → keep e = true := by
  constructor
  · intro same e he
    cases hk : keep e with
    | true => rfl
    | false =>
      have strict := omitted_event_strictly_lowers_total C weight events keep positive ⟨e, he, hk⟩
      rw [same] at strict
      exact False.elim (C.lt_irrefl _ strict)
  · intro all
    rw [List.filter_eq_self.mpr all]

end ATI.PaperI.FiniteMeasure
