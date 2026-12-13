import ATI.Reconstruction.WeakDominanceRegression

/-! D7-NV: non-vacuous dominance.

Paper clause (to be added to D7): a purpose's dominance cannot be satisfied
by every selection. There is some representable decision context in which
the purpose excludes at least one represented means.

Status. D7-NV is an explicit clarification of what D7 dominance means. It is
NOT derived from the existing interface: `old_interface_allows_globally_inert_purpose`
shows that `PurposeStructure.Purpose` together with `Governs` admits a purpose
that excludes nothing in any state. Accordingly D7-NV appears below as a field
of `D7NV`, never as a hidden assumption inside another structure.

Scope. D7-NV quantifies over contexts (`∃ c`). It does not require every
decision to exclude something: ties, incomparability and single-means
contexts remain admissible (see `WeakDominanceRegression`).

Exclusion is measured by `ExcludesSome`, i.e. on the WHOLE admissibility
relation (prerequisite plus strict comparison). A restriction to strict
comparison among prerequisite-admissible means would wrongly classify the
station purpose as vacuous: it excludes the missed route only through its
prerequisite, and it ties the short and long routes.

What is proved here: D7-NV excludes the pure weak reading of P*. What is NOT
proved here: that D7-NV yields maximization. The threshold purpose satisfies
D7-NV and still admits both 6 and 9.
-/
namespace ATI.Reconstruction.NonVacuity
open WeakDominanceFoundation PreChoiceMechanism

universe u v w

/-- A purpose's data across a family of representable decision contexts. -/
structure Family (Ctx : Type u) (Action : Type v) (Outcome : Type w) where
  context : Ctx → PreChoice Action Outcome
  goal : Ctx → D7Action.Goal Outcome
  advances : Ctx → Action → Action → Prop

/-- D7-NV: in at least one context some represented means is excluded. -/
def NonVacuous {Ctx : Type u} {Action : Type v} {Outcome : Type w}
    (F : Family Ctx Action Outcome) : Prop :=
  ∃ c, ExcludesSome (F.goal c) (F.context c) (F.advances c)

/-- The pure weak reading holds in every context of the family. -/
def WeakEverywhere {Ctx : Type u} {Action : Type v} {Outcome : Type w}
    (F : Family Ctx Action Outcome) : Prop :=
  ∀ c, PureWeakTarget (F.goal c) (F.context c) ∧
    CompletionOnly (F.goal c) (F.context c) (F.advances c)

theorem weak_not_nonvacuous {Ctx : Type u} {Action : Type v} {Outcome : Type w}
    (F : Family Ctx Action Outcome) (weak : WeakEverywhere F) :
    ¬ NonVacuous F := by
  rintro ⟨c, hc⟩
  exact weak_never_excludes _ _ _ (weak c).1 (weak c).2 hc

theorem nonvacuous_excludes_weak {Ctx : Type u} {Action : Type v} {Outcome : Type w}
    (F : Family Ctx Action Outcome) (nv : NonVacuous F) :
    ¬ WeakEverywhere F :=
  fun weak => weak_not_nonvacuous F weak nv

/-- Equal pre-choice data must give the same evaluation standard. Temporal
provenance of that data is a separate obligation. -/
def PreChoiceStandard {Ctx : Type u} {Action : Type v} {Outcome : Type w}
    (F : Family Ctx Action Outcome) : Prop :=
  ∃ (g : PreChoice Action Outcome → D7Action.Goal Outcome)
    (a : PreChoice Action Outcome → Action → Action → Prop),
    ∀ c, F.goal c = g (F.context c) ∧ F.advances c = a (F.context c)

theorem standard_agrees_on_equal_context {Ctx : Type u} {Action : Type v}
    {Outcome : Type w} {F : Family Ctx Action Outcome}
    (h : PreChoiceStandard F) {x y : Ctx} (same : F.context x = F.context y) :
    F.goal x = F.goal y ∧ F.advances x = F.advances y := by
  obtain ⟨g, a, h⟩ := h
  exact ⟨(h x).1.trans ((congrArg g same).trans (h y).1.symm),
    (h x).2.trans ((congrArg a same).trans (h y).2.symm)⟩

/-- A D7 purpose in the clarified sense carries D7-NV as an explicit field. -/
structure D7NV (Ctx : Type u) (Action : Type v) (Outcome : Type w) where
  family : Family Ctx Action Outcome
  nonvacuous : NonVacuous family
  preChoice : PreChoiceStandard family

/-! ## The weak reading of P*

A terminal description records only the accumulated amount. The amount the
realized history "itself" reaches is, by construction, that accumulated
amount: nothing outside the one actual history supplies a second value.
This is why the weak target holds of EVERY terminal description, and is
therefore proved below rather than assumed. -/

structure Terminal where
  accumulated : Nat

/-- The realized history's own full amount: no further data is available. -/
def ownFull (d : Terminal) : Nat := d.accumulated

/-- Weak P*: reach the realized history's own full amount. -/
def WeakPStarTarget (d : Terminal) : Prop := d.accumulated = ownFull d

theorem weak_pstar_target_always (d : Terminal) : WeakPStarTarget d := rfl

/-- Branch B of the dilemma: under any contexts and any goals whose target
is the weak P* target, and any strict comparison that reads only completion
status, the purpose fails D7-NV. No numerical preference is used. -/
theorem weak_pstar_fails_nonvacuity {Ctx : Type u} {Action : Type v}
    (F : Family Ctx Action Terminal)
    (target_is_weak : ∀ c d, (F.goal c).target d ↔ WeakPStarTarget d)
    (only : ∀ c, CompletionOnly (F.goal c) (F.context c) (F.advances c)) :
    ¬ NonVacuous F := by
  apply weak_not_nonvacuous F
  intro c
  refine ⟨?_, only c⟩
  intro m _
  exact (target_is_weak c _).mpr (weak_pstar_target_always _)

/-- Therefore no D7-NV purpose has the weak P* reading. -/
theorem no_d7nv_weak_pstar {Ctx : Type u} {Action : Type v}
    (P : D7NV Ctx Action Terminal)
    (target_is_weak : ∀ c d, (P.family.goal c).target d ↔ WeakPStarTarget d)
    (only : ∀ c, CompletionOnly (P.family.goal c) (P.family.context c)
      (P.family.advances c)) : False :=
  weak_pstar_fails_nonvacuity P.family target_is_weak only P.nonvacuous

/-! ## Regression: D7-NV separates the earlier test cases -/

/-- The old globally inert purpose, viewed as a family over its states. -/
def inertFamily : Family Unit Bool Bool where
  context := fun x => contextAt inertModel x
  goal := fun x => goalAt inertPurpose x
  advances := fun _ => noAdvance

theorem inert_purpose_not_nonvacuous : ¬ NonVacuous inertFamily := by
  rintro ⟨x, hx⟩
  exact old_interface_allows_globally_inert_purpose.2 x hx

open WeakDominanceRegression in
def stationFamily : Family Unit Route Arrival where
  context := fun _ => routes
  goal := fun _ => station
  advances := fun _ => arrivalAdvance

open WeakDominanceRegression in
/-- An ordinary purpose passes D7-NV through its prerequisite alone. -/
theorem station_nonvacuous : NonVacuous stationFamily :=
  ⟨(), .missed, trivial, station_rejects_missed⟩

open WeakDominanceRegression in
def stationD7NV : D7NV Unit Route Arrival := ⟨stationFamily, station_nonvacuous, ⟨fun _ => station, fun _ => arrivalAdvance, fun _ => ⟨rfl, rfl⟩⟩⟩

open WeakDominanceRegression in
/-- D7-NV alone, with an arrival-only advance relation, admits both routes.
The ranking comes from the root (P*, joint total of M), not from D7-NV. -/
theorem station_d7nv_admits_both_routes :
    Admits station routes arrivalAdvance .short ∧
    Admits station routes arrivalAdvance .long :=
  station_does_not_force_detour

def thresholdFamily : Family Unit Nat Nat where
  context := fun _ => thresholdContext
  goal := fun _ => thresholdGoal
  advances := fun _ => thresholdAdvances

theorem threshold_nonvacuous : NonVacuous thresholdFamily :=
  ⟨(), WeakDominanceRegression.nonempty_constraint_does_not_force_maximum.1⟩

def thresholdD7NV : D7NV Unit Nat Nat := ⟨thresholdFamily, threshold_nonvacuous, ⟨fun _ => thresholdGoal, fun _ => thresholdAdvances, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- Boundary: D7-NV alone does not yield maximization. -/
theorem d7nv_does_not_force_maximum :
    NonVacuous thresholdFamily ∧
    Admits thresholdGoal thresholdContext thresholdAdvances 6 ∧
    Admits thresholdGoal thresholdContext thresholdAdvances 9 ∧ 6 < (9 : Nat) :=
  ⟨threshold_nonvacuous, threshold_accepts_six, threshold_accepts_nine, by decide⟩

/-- The index records the actual selection, while candidate data is identical. -/
def actualAmountFamily : Family Bool Nat Nat where
  context := fun _ => thresholdContext
  goal := fun choseNine =>
    let ok := fun n : Nat => (if choseNine then 9 else 6) ≤ n
    ⟨ok, ok, fun _ h => h⟩
  advances := fun _ => noAdvance

theorem actual_amount_passes_nonvacuity : NonVacuous actualAmountFamily := by
  refine ⟨true, 6, True.intro, ?_⟩
  intro h
  exact (by decide : ¬ (9 ≤ (6 : Nat))) h.2.1

theorem actual_amount_accepts_actual_selection (choseNine : Bool) :
    Admits (actualAmountFamily.goal choseNine) (actualAmountFamily.context choseNine)
      (actualAmountFamily.advances choseNine) (if choseNine then 9 else 6) := by
  exact ⟨True.intro, Nat.le_refl _, fun _ _ h => h⟩

theorem actual_amount_fails_prechoice : ¬ PreChoiceStandard actualAmountFamily := by
  intro h
  have same := (standard_agrees_on_equal_context h
    (x := false) (y := true) rfl).1
  have yes : (actualAmountFamily.goal false).target 6 := Nat.le_refl 6
  have no : ¬ (actualAmountFamily.goal true).target 6 := by
    change ¬ (9 ≤ (6 : Nat))
    decide
  exact no (same ▸ yes)

end ATI.Reconstruction.NonVacuity
