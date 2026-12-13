import ATI.Calling
import ATI.Coverage

/-!
Decomposition of L-RGC's root-governed coverage argument.
The event-governance and inheritance hypotheses are EXPLICIT obligations; they
are not inferred from mere graph connectedness or from having any purpose.
Governed activity is distinct from the child's own successful Q-history, so an
impossible IDP may still transmit governed activity to a successful caller.
-/
namespace ATI.RootCoverage
universe u v w z

variable {State : Type u} {Goal : Type v} {Event : Type w} {V : Type z}

theorem governed_event_reaches_root (F : Calling.Frame State Goal) (x : State)
    (governs : Goal → Event → Prop)
    (inherits : ∀ child parent e, Calling.Active F x child parent →
      governs child e → governs parent e)
    (p : Goal) (supported : Calling.Supported F x p) (e : Event) (he : governs p e) :
    ∃ root, F.root x root ∧ governs root e := by
  induction supported with
  | root hr => exact ⟨_, hr, he⟩
  | delegated ha _ ih => exact ih (inherits _ _ e ha he)

/-- L-RGC at the level of explicit governance-to-realization bridge hypotheses. -/
theorem successful_roots_cover (F : Calling.Frame State Goal) (x : State)
    (span : List Event) (governs realized : Goal → Event → Prop)
    (successful : Goal → Prop)
    (localGovernance : ∀ e, e ∈ span → ∃ p, Calling.Supported F x p ∧ governs p e)
    (inherits : ∀ child parent e, Calling.Active F x child parent →
      governs child e → governs parent e)
    (rootSuccess : ∀ root, F.root x root → successful root)
    (realizationIncludes : ∀ root e, F.root x root → successful root →
      governs root e → realized root e) :
    ∀ e, e ∈ span → ∃ root, F.root x root ∧ successful root ∧ realized root e := by
  intro e he
  obtain ⟨p, hp, hpe⟩ := localGovernance e he
  obtain ⟨r, hr, hre⟩ := governed_event_reaches_root F x governs inherits p hp e hpe
  have hs := rootSuccess r hr
  exact ⟨r, hr, hs, realizationIncludes r e hr hs hre⟩

/-- A finite root enumeration converts relational coverage to the Boolean filter. -/
theorem root_cover_preserves_total (C : Magnitude.Carrier V) (weight : Event → V)
    (span : List Event) (roots : List Goal) (root : Goal → Prop)
    (realized : Goal → Event → Prop) (belongs : Goal → Event → Bool)
    (cover : ∀ e, e ∈ span → ∃ r, root r ∧ realized r e)
    (listed : ∀ r, root r → r ∈ roots)
    (marked : ∀ r e, realized r e → belongs r e = true) :
    Magnitude.total C weight (Coverage.coveredHistory span roots belongs) =
      Magnitude.total C weight span := by
  apply Coverage.complete_cover_preserves_total
  intro e he
  obtain ⟨r, hr, hre⟩ := cover e he
  exact List.any_eq_true.mpr ⟨r, listed r hr, marked r e hre⟩

end ATI.RootCoverage
