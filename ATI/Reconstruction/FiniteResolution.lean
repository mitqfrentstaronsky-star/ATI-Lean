import ATI.Reconstruction.HistoricalRoots

/-! First achievement is constructed from finite successful candidate positions.
This does not infer post-generation success from unrestricted historical possibility,
nor infer finite time positions merely from a finite number of universe events. -/
namespace ATI.Reconstruction.FiniteResolution
universe i j v
variable {Index : Type i} {Point : Type j} {Goal : Type v}

/-- A finite nonempty predicate has a least witness in a total preorder. -/
theorem least_of_candidates (T : Lifecycle.Timeline Index) (P : Index → Prop)
    (candidates : List Index) (existsIn : ∃ t, t ∈ candidates ∧ P t) :
    ∃ t, t ∈ candidates ∧ P t ∧ ∀ s, s ∈ candidates → P s → T.le t s := by
  classical
  induction candidates with
  | nil => simp at existsIn
  | cons a rest ih =>
    by_cases tailExists : ∃ t, t ∈ rest ∧ P t
    · obtain ⟨b, hb, pb, least⟩ := ih tailExists
      by_cases pa : P a
      · cases T.total a b with
        | inl hab =>
          refine ⟨a, by simp, pa, ?_⟩
          intro s hs ps
          rcases List.mem_cons.mp hs with same | member
          · subst s; exact T.refl a
          · exact T.trans hab (least s member ps)
        | inr hba =>
          refine ⟨b, by simp [hb], pb, ?_⟩
          intro s hs ps
          rcases List.mem_cons.mp hs with same | member
          · subst s; exact hba
          · exact least s member ps
      · refine ⟨b, by simp [hb], pb, ?_⟩
        intro s hs ps
        rcases List.mem_cons.mp hs with same | member
        · subst s; exact False.elim (pa ps)
        · exact least s member ps
    · obtain ⟨t, ht, pt⟩ := existsIn
      have same : t = a := by
        rcases List.mem_cons.mp ht with same | member
        · exact same
        · exact False.elim (tailExists ⟨t, member, pt⟩)
      subst t
      refine ⟨a, by simp, pt, ?_⟩
      intro s hs ps
      rcases List.mem_cons.mp hs with same | member
      · subst s; exact T.refl a
      · exact False.elim (tailExists ⟨s, member, ps⟩)

def PossibleAfter (H : TargetHistory.Frame Index Point Goal) (T : Lifecycle.Timeline Index)
    (generated : Goal → Index) (p : Goal) : Prop :=
  ∃ t, T.le (generated p) t ∧ H.actual t = H.target p

theorem possible_after_is_possible (H : TargetHistory.Frame Index Point Goal)
    (T : Lifecycle.Timeline Index) (generated : Goal → Index) (p : Goal)
    (possible : PossibleAfter H T generated p) : TargetHistory.Possible H p := by
  obtain ⟨t, _, target⟩ := possible
  exact ⟨t, target⟩

/-- Only successful positions need finite coverage; the entire timeline need not
be finite. This evidence is explicit and is not equated with event finiteness. -/
noncomputable def resolve (H : TargetHistory.Frame Index Point Goal)
    (T : Lifecycle.Timeline Index) (generated : Goal → Index) (p : Goal)
    (possible : PossibleAfter H T generated p) (candidates : List Index)
    (complete : ∀ t, T.le (generated p) t → H.actual t = H.target p → t ∈ candidates) :
    Lifecycle.Resolution H T generated p := by
  have existsIn : ∃ t, t ∈ candidates ∧
      (T.le (generated p) t ∧ H.actual t = H.target p) := by
    obtain ⟨t, started, target⟩ := possible
    exact ⟨t, complete t started target, started, target⟩
  let h := least_of_candidates T
    (fun t => T.le (generated p) t ∧ H.actual t = H.target p) candidates existsIn
  exact {
    endpoint := Classical.choose h
    after_generation := (Classical.choose_spec h).2.1.1
    target_at_end := (Classical.choose_spec h).2.1.2
    first := fun t started target =>
      (Classical.choose_spec h).2.2 t (complete t started target) ⟨started, target⟩
  }

theorem resolution_iff_possible_after (H : TargetHistory.Frame Index Point Goal)
    (T : Lifecycle.Timeline Index) (generated : Goal → Index) (p : Goal)
    (candidates : List Index)
    (complete : ∀ t, T.le (generated p) t → H.actual t = H.target p → t ∈ candidates) :
    Nonempty (Lifecycle.Resolution H T generated p) ↔ PossibleAfter H T generated p := by
  constructor
  · rintro ⟨r⟩
    exact ⟨r.endpoint, r.after_generation, r.target_at_end⟩
  · intro possible
    exact ⟨resolve H T generated p possible candidates complete⟩

/-- Eligibility now supplies post-birth existence; firstness follows from finite
successful-position coverage rather than being a separate assumed witness. -/
theorem eligible_has_resolution {State : Type u}
    (A : Facts.Frame State Goal Index Point) (stateAt : Index → State)
    (horizon : Index → Prop) (T : Lifecycle.Timeline Index) (generated : Goal → Index)
    (birth_scope : ∀ p t, A.afterGeneration p t ↔ T.le (generated p) t)
    (p : Goal) (eligible : HistoricalRoots.Eligible A stateAt horizon p)
    (candidates : List Index)
    (complete : ∀ t, T.le (generated p) t →
      A.history.actual t = A.history.target p → t ∈ candidates) :
    Nonempty (Lifecycle.Resolution A.history T generated p) := by
  apply (resolution_iff_possible_after A.history T generated p candidates complete).mpr
  obtain ⟨t, born, target⟩ := eligible.2
  exact ⟨t, (birth_scope p t).mp born, target⟩

end ATI.Reconstruction.FiniteResolution
