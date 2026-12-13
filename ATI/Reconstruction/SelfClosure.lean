import ATI.Reconstruction.Normative

/-!
Audit of the author's singleton self-reference proposal. Index ranges ONLY over
positions at or after this purpose token's birth. It must be inhabited.

This is a semantic fixed-point calculation, not yet a physical purpose model or
an inference from an obligation to its factual satisfaction. The fixed-point
premise says the goal's achievement content is EXACTLY achievement of all possible
members of a singleton family containing that very goal.
-/
namespace ATI.Reconstruction.SelfClosure
universe i
variable {Index : Type i}

def Possible (g : Index → Prop) : Prop := ∃ t, g t

def Expand (g : Index → Prop) : Index → Prop :=
  fun t => Possible g → g t

def Fixed (g : Index → Prop) : Prop := Normative.Equivalent g (Expand g)

/-- If the only candidate is impossible, filtering leaves an empty conjunction. -/
theorem impossible_expands_to_true (g : Index → Prop) (impossible : ¬ Possible g) :
    Normative.Equivalent (Expand g) (fun _ => True) := by
  intro t
  exact ⟨fun _ => True.intro, fun _ possible => False.elim (impossible possible)⟩

/-- Under EXACT self-content identity, impossibility contradicts the empty
conjunction's truth. Mere obligation or self-mention does not supply this identity. -/
theorem fixed_iff_possible [Nonempty Index] (g : Index → Prop) :
    Fixed g ↔ Possible g := by
  classical
  constructor
  · intro fixed
    apply Classical.byContradiction
    intro impossible
    let t : Index := Classical.choice inferInstance
    have expanded : Expand g t := fun possible => False.elim (impossible possible)
    exact impossible ⟨t, (fixed t).mpr expanded⟩
  · intro possible t
    exact ⟨fun achieved _ => achieved, fun required => required possible⟩

/-- This particular expansion stabilizes after one application; it does not
require an infinite limiting construction. -/
theorem expansion_is_possible [Nonempty Index] (g : Index → Prop) : Possible (Expand g) := by
  classical
  by_cases possible : Possible g
  · obtain ⟨t, achieved⟩ := possible
    exact ⟨t, fun _ => achieved⟩
  · exact ⟨Classical.choice inferInstance, fun h => False.elim (possible h)⟩

theorem expansion_idempotent [Nonempty Index] (g : Index → Prop) :
    Normative.Equivalent (Expand (Expand g)) (Expand g) := by
  intro t
  exact ((fixed_iff_possible (Expand g)).mpr (expansion_is_possible g) t).symm

/-- The fixed-point equation does not pick a unique content. -/
theorem distinct_fixed_points :
    Fixed (fun t : Bool => t = true) ∧ Fixed (fun _ : Bool => True) ∧
    ¬ Normative.Equivalent (fun t : Bool => t = true) (fun _ : Bool => True) := by
  refine ⟨(fixed_iff_possible _).mpr ⟨true, rfl⟩,
    (fixed_iff_possible _).mpr ⟨true, True.intro⟩, ?_⟩
  intro same
  have bad := (same false).mpr True.intro
  cases bad

/-- Possibility of the self-referential target does not assert achievement now. -/
theorem fixed_does_not_mean_already_achieved :
    Fixed (fun t : Bool => t = true) ∧ ¬ ((fun t : Bool => t = true) false) := by
  exact ⟨(fixed_iff_possible _).mpr ⟨true, rfl⟩, Bool.noConfusion⟩

end ATI.Reconstruction.SelfClosure
