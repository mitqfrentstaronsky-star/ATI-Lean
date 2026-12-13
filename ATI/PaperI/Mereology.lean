import Init

/-!
Paper I, section 1.2 / L-SEN, at the internal-graph level actually used in
its proof. Vertices are proper subsystems; the whole is not such a vertex.

This does not turn the local graph result into a theorem that arbitrary
graphs have no loops. Nor does it manufacture the paper's external anchor
or derive a restriction on every possible interaction from this local fact.
-/
namespace ATI.PaperI.Mereology
universe u v

structure Frame (System : Type u) where
  properPart : System → System → Prop
  proper_irrefl : ∀ a, ¬ properPart a a

variable {System : Type u} {Edge : Type v}

abbrev Vertex (F : Frame System) (whole : System) :=
  {a : System // F.properPart a whole}

structure InternalGraph (F : Frame System) (whole : System) (Edge : Type v) where
  source : Edge → Vertex F whole
  target : Edge → Vertex F whole

theorem vertex_ne_whole (F : Frame System) (whole : System)
    (vertex : Vertex F whole) : vertex.val ≠ whole := by
  intro h
  have hp := vertex.property
  rw [h] at hp
  exact F.proper_irrefl whole hp

theorem internal_source_ne_whole (F : Frame System) (whole : System)
    (G : InternalGraph F whole Edge) (e : Edge) : (G.source e).val ≠ whole :=
  vertex_ne_whole F whole (G.source e)

theorem internal_target_ne_whole (F : Frame System) (whole : System)
    (G : InternalGraph F whole Edge) (e : Edge) : (G.target e).val ≠ whole :=
  vertex_ne_whole F whole (G.target e)

theorem no_internal_whole_self_edge (F : Frame System) (whole : System)
    (G : InternalGraph F whole Edge) :
    ¬ ∃ e, (G.source e).val = whole ∧ (G.target e).val = whole := by
  intro h
  obtain ⟨e, hs, _⟩ := h
  exact internal_source_ne_whole F whole G e hs

/-- Local form of Corollary 1.0.1, inside the whole's own graph. -/
theorem no_internal_part_whole_edge (F : Frame System) (whole part : System)
    (G : InternalGraph F whole Edge) :
    ¬ ∃ e, ((G.source e).val = part ∧ (G.target e).val = whole) ∨
      ((G.source e).val = whole ∧ (G.target e).val = part) := by
  intro h
  obtain ⟨e, h⟩ := h
  cases h with
  | inl h => exact internal_target_ne_whole F whole G e h.2
  | inr h => exact internal_source_ne_whole F whole G e h.1

end ATI.PaperI.Mereology
