import ATI.Magnitude

/-!
The finite accounting portion downstream of a supplied root-history cover.
This does NOT prove L-RGC's physical/cone coverage premise or T19 normativity.
Coverage marks each event once; overlapping roots are not blindly added.
-/
namespace ATI.Coverage
universe u v w

variable {V : Type u} {Event : Type v} {Root : Type w}

def covered (roots : List Root) (belongs : Root → Event → Bool) (e : Event) : Bool :=
  roots.any (fun r => belongs r e)

def coveredHistory (history : List Event) (roots : List Root)
    (belongs : Root → Event → Bool) : List Event :=
  history.filter (covered roots belongs)

/-- The premise is exactly the cover still owed by the L-RGC development. -/
theorem complete_cover_preserves_history (history : List Event) (roots : List Root)
    (belongs : Root → Event → Bool)
    (cover : ∀ e, e ∈ history → covered roots belongs e = true) :
    coveredHistory history roots belongs = history := by
  induction history with
  | nil => rfl
  | cons e es ih =>
    have he := cover e (List.mem_cons_self)
    have ht : ∀ a, a ∈ es → covered roots belongs a = true := by
      intro a ha
      exact cover a (List.mem_cons_of_mem e ha)
    change (e :: es).filter (covered roots belongs) = e :: es
    rw [List.filter_cons, he]
    exact congrArg (List.cons e) (ih ht)

theorem complete_cover_preserves_total (C : ATI.Magnitude.Carrier V)
    (weight : Event → V) (history : List Event) (roots : List Root)
    (belongs : Root → Event → Bool)
    (cover : ∀ e, e ∈ history → covered roots belongs e = true) :
    ATI.Magnitude.total C weight (coveredHistory history roots belongs) =
      ATI.Magnitude.total C weight history := by
  rw [complete_cover_preserves_history history roots belongs cover]

end ATI.Coverage
