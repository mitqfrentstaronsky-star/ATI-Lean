import ATI.Reconstruction.MetaReflectionBounds

/-! Evaluation models encode epistemic possibilities for one common window. -/
namespace ATI.Reconstruction.EpistemicFormation

variable {Knowledge Model Means : Type*}

/-- Two compatible models that reverse the comparison defeat any Boolean
decision based on the same knowledge input. The Boolean answers whether
continuing is strictly better than acting immediately. -/
theorem no_identification_of_reversal
    (compatible : Knowledge → Model → Prop) (value : Model → Means → ℚ)
    (k : Knowledge) (act learn : Means) (first second : Model)
    (hfirst : compatible k first) (hsecond : compatible k second)
    (hstop : value first learn < value first act)
    (hcontinue : value second act < value second learn) :
    ¬ ∃ solve : Knowledge → Bool, ∀ p, compatible k p →
      (solve k = true ↔ value p act < value p learn) := by
  rintro ⟨solve, sound⟩
  exact (not_lt_of_ge hstop.le) ((sound first hfirst).mp ((sound second hsecond).mpr hcontinue))

/-- The values 10/5 and 10/20 give a concrete indistinguishability instance. -/
theorem ten_five_twenty :
    ¬ ∃ solve : Unit → Bool, ∀ p : Bool,
      (solve () = true ↔ (10 : ℚ) < (if p then 20 else 5)) := by
  intro h
  let value : Bool → Bool → ℚ :=
    fun p learn => if learn then (if p then 20 else 5) else 10
  exact no_identification_of_reversal (fun _ _ => True) value () false true
    false true trivial trivial (by norm_num [value]) (by norm_num [value]) (by simpa [value] using h)

/-- A uniform positive lower bound for the gap certifies its sign in every
compatible model. Neither candidate's exact value is needed. -/
theorem robust_strict_order (compatible : Knowledge → Model → Prop)
    (value : Model → Means → ℚ) (k : Knowledge) (a b : Means) (margin : ℚ)
    (hmargin : 0 < margin)
    (bound : ∀ p, compatible k p → margin ≤ value p a - value p b) :
    ∀ p, compatible k p → value p b < value p a := by
  intro p hp
  linarith [bound p hp]

/-- Refinement retains every interval already valid for all old models. -/
theorem bounds_of_refinement (compatible : Knowledge → Model → Prop)
    (readout : Model → ℚ) (old refined : Knowledge) (lower upper : ℚ)
    (refines : ∀ p, compatible refined p → compatible old p)
    (valid : ∀ p, compatible old p → lower ≤ readout p ∧ readout p ≤ upper) :
    ∀ p, compatible refined p → lower ≤ readout p ∧ readout p ≤ upper :=
  fun p hp => valid p (refines p hp)

/-- For attained tight bounds, refinement raises the lower endpoint and
lowers the upper endpoint. The witnesses can be supplied by finite search. -/
theorem tight_bounds_of_refinement (compatible : Knowledge → Model → Prop)
    (readout : Model → ℚ) (old refined : Knowledge)
    (lower upper refinedLower refinedUpper : ℚ)
    (refines : ∀ p, compatible refined p → compatible old p)
    (valid : ∀ p, compatible old p → lower ≤ readout p ∧ readout p ≤ upper)
    (attainsLower : ∃ p, compatible refined p ∧ readout p = refinedLower)
    (attainsUpper : ∃ p, compatible refined p ∧ readout p = refinedUpper) :
    lower ≤ refinedLower ∧ refinedUpper ≤ upper := by
  obtain ⟨p, hp, rfl⟩ := attainsLower
  obtain ⟨q, hq, rfl⟩ := attainsUpper
  exact ⟨(valid p (refines p hp)).1, (valid q (refines q hq)).2⟩

/-- Matching all strict comparisons on the feasible set preserves its
maximizers, including every tie. -/
theorem maximal_iff_of_preserved_order (feasible : Means → Prop)
    (original compressed : Means → ℚ)
    (preserves : ∀ a b, feasible a → feasible b →
      (original a < original b ↔ compressed a < compressed b))
    (m : Means) :
    (feasible m ∧ ∀ a, feasible a → original a ≤ original m) ↔
    (feasible m ∧ ∀ a, feasible a → compressed a ≤ compressed m) := by
  constructor
  · rintro ⟨hm, max⟩
    exact ⟨hm, fun a ha => le_of_not_gt
      (fun h => (not_lt_of_ge (max a ha)) ((preserves m a hm ha).mpr h))⟩
  · rintro ⟨hm, max⟩
    exact ⟨hm, fun a ha => le_of_not_gt
      (fun h => (not_lt_of_ge (max a ha)) ((preserves m a hm ha).mp h))⟩

end ATI.Reconstruction.EpistemicFormation
