/-! Numeric closure target allowing different event realizations.

The closure fixes a validity condition and a terminal amount.  It does not fix
event names: two valid realizations with the same maximum amount satisfy the
same target. -/
namespace ATI.Reconstruction.NumericClosure

universe o
variable {Outcome : Type o}

structure Closure where
  valid : Outcome → Prop
  amount : Outcome → Nat
  maximum : Nat
  maximum_valid : ∃ outcome, valid outcome ∧ amount outcome = maximum
  bounded : ∀ outcome, valid outcome → amount outcome ≤ maximum

def Target (C : Closure (Outcome := Outcome)) (outcome : Outcome) : Prop :=
  C.valid outcome ∧ C.amount outcome = C.maximum

def Argmax (C : Closure (Outcome := Outcome)) (outcome : Outcome) : Prop :=
  C.valid outcome ∧ ∀ other, C.valid other → C.amount other ≤ C.amount outcome

theorem target_iff_argmax (C : Closure (Outcome := Outcome)) (outcome : Outcome) :
    Target C outcome ↔ Argmax C outcome := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro other valid
    simpa [h.2] using C.bounded other valid
  · intro h
    refine ⟨h.1, ?_⟩
    obtain ⟨maximumOutcome, validMaximum, amountMaximum⟩ := C.maximum_valid
    have atLeast := h.2 maximumOutcome validMaximum
    have atMost := C.bounded outcome h.1
    have equal : C.amount outcome = C.maximum := by
      omega
    exact equal

theorem different_valid_realizations_can_share_target
    (C : Closure) (left right : Outcome)
    (leftValid : C.valid left) (rightValid : C.valid right)
    (leftMax : C.amount left = C.maximum)
    (rightMax : C.amount right = C.maximum) :
    Target C left ∧ Target C right :=
  ⟨⟨leftValid, leftMax⟩, ⟨rightValid, rightMax⟩⟩

theorem lower_valid_realization_is_incomplete
    (C : Closure) (outcome : Outcome)
    (lower : C.amount outcome < C.maximum) :
    ¬ Target C outcome := by
  intro target
  rcases target with ⟨_, equal⟩
  omega

end ATI.Reconstruction.NumericClosure
