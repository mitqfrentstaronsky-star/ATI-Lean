import ATI.PaperI.History

/-!
Paper I D4: causal necessity is supplied as a partial order on ACTUAL event
occurrences. There is no clock and no total ordering of independent events.
The forward cone is its reflexive upward closure, not an alternative-world
or policy domain. Supplying this order does not yet realize A2 physically.

A cut is causally closed RELATIVE TO the given system history: it does not
silently add every remote causal ancestor to that system's own history.
-/
namespace ATI.PaperI.Causality
universe u

structure Order (Event : Type u) where
  precedes : Event → Event → Prop
  refl : ∀ e, precedes e e
  trans : ∀ {a b c}, precedes a b → precedes b c → precedes a c
  antisymm : ∀ {a b}, precedes a b → precedes b a → a = b

variable {Event : Type u}

def ForwardCone (C : Order Event) (seeds : History.Record Event) :
    History.Record Event := fun e => ∃ seed, seeds seed ∧ C.precedes seed e

theorem seed_in_cone (C : Order Event) (seeds : History.Record Event)
    (e : Event) (hs : seeds e) : ForwardCone C seeds e :=
  ⟨e, hs, C.refl e⟩

theorem cone_closed_forward (C : Order Event) (seeds : History.Record Event)
    {a b : Event} (ha : ForwardCone C seeds a) (hab : C.precedes a b) :
    ForwardCone C seeds b := by
  obtain ⟨seed, hs, hsa⟩ := ha
  exact ⟨seed, hs, C.trans hsa hab⟩

theorem cone_monotone (C : Order Event) {h k : History.Record Event}
    (hk : History.Extends h k) :
    History.Extends (ForwardCone C h) (ForwardCone C k) := by
  intro e he
  obtain ⟨seed, hs, hse⟩ := he
  exact ⟨seed, hk seed hs, hse⟩

theorem cone_idempotent (C : Order Event) (seeds : History.Record Event) :
    History.Same (ForwardCone C (ForwardCone C seeds)) (ForwardCone C seeds) := by
  intro e
  constructor
  · intro he
    obtain ⟨middle, hm, hme⟩ := he
    exact cone_closed_forward C seeds hm hme
  · exact seed_in_cone C (ForwardCone C seeds) e

theorem empty_cone (C : Order Event) :
    History.Same (ForwardCone C (fun _ => False)) (fun _ => False) := by
  intro e
  constructor
  · intro h
    exact h.elim (fun _ hs => hs.1)
  · intro h
    exact h.elim

/-- A union of actual event records; no finiteness or alternative-history domain. -/
def historyUnion {Index : Type v} (family : Index → History.Record Event) :
    History.Record Event := fun e => ∃ i, family i e

theorem cone_union {Index : Type v} (C : Order Event)
    (family : Index → History.Record Event) :
    History.Same (ForwardCone C (historyUnion family))
      (historyUnion (fun i => ForwardCone C (family i))) := by
  intro e
  constructor
  · rintro ⟨seed, ⟨i, hs⟩, hse⟩
    exact ⟨i, seed, hs, hse⟩
  · rintro ⟨i, seed, hs, hse⟩
    exact ⟨seed, ⟨i, hs⟩, hse⟩

/-- Coverage propagates through the supplied causal order. Seed coverage itself
and identification of a cone with a purpose realization remain separate duties. -/
theorem cone_cover {Index : Type v} (C : Order Event)
    (seeds : History.Record Event) (family : Index → History.Record Event)
    (cover : History.Extends seeds (historyUnion family)) :
    History.Extends (ForwardCone C seeds)
      (historyUnion (fun i => ForwardCone C (family i))) := by
  intro e he
  exact (cone_union C family e).mp (cone_monotone C cover e he)

structure Cut (C : Order Event) (full : History.Record Event) where
  occurred : History.Record Event
  in_history : ∀ e, occurred e → full e
  past_closed : ∀ {a b}, full a → C.precedes a b → occurred b → occurred a

def emptyCut (C : Order Event) (full : History.Record Event) : Cut C full where
  occurred := fun _ => False
  in_history := fun _ h => h.elim
  past_closed := fun _ _ h => h.elim

def fullCut (C : Order Event) (full : History.Record Event) : Cut C full where
  occurred := full
  in_history := fun _ h => h
  past_closed := fun ha _ _ => ha

/-- The relevant causal past of an actual endpoint; not a numerical time bound. -/
def pastCut (C : Order Event) (full : History.Record Event) (endpoint : Event) :
    Cut C full where
  occurred := fun e => full e ∧ C.precedes e endpoint
  in_history := fun _ h => h.1
  past_closed := fun ha hab hb => ⟨ha, C.trans hab hb.2⟩

theorem causally_ordered_endpoints_give_nested_pasts (C : Order Event)
    (full : History.Record Event) {a b : Event} (hab : C.precedes a b) :
    History.Extends (pastCut C full a).occurred (pastCut C full b).occurred :=
  fun _ he => ⟨he.1, C.trans he.2 hab⟩

theorem strict_causal_successor_is_new (C : Order Event)
    (full : History.Record Event) {a b : Event} (hb : full b)
    (hab : C.precedes a b) (different : a ≠ b) :
    (pastCut C full b).occurred b ∧ ¬ (pastCut C full a).occurred b := by
  constructor
  · exact ⟨hb, C.refl b⟩
  · intro h
    exact different (C.antisymm hab h.2)

end ATI.PaperI.Causality
