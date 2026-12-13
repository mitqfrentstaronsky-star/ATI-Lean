/-! Information refinement and SE-prob convergence.
The limit notion used here is eventual equality, which is the exact discrete
form needed for finite fact quantities and does not assume a topology.
`InformationSufficient` here stipulates accuracy for EVERY indexed action.
This is a conditional numerical result, not a proof of L-CEV for unchosen
actions, not knowledge of one's future choice, and not itself a choice rule.
Neither eventual arrival at sufficient information nor L-NCP is proved here. -/
namespace ATI.Reconstruction.InformationConvergence

def distance (x y : Nat) : Nat := if x ≤ y then y - x else x - y

structure InformationModel (Action : Type) where
  factAmount : Action → Nat
  prediction : Nat → Action → Nat
  error_nonincreasing : ∀ n a,
    distance (prediction (n + 1) a) (factAmount a) ≤
      distance (prediction n a) (factAmount a)

def InformationSufficient {Action : Type}
    (M : InformationModel Action) (n : Nat) : Prop :=
  ∀ a, M.prediction n a = M.factAmount a

def EventuallyEqual {α : Type} (f g : Nat → α) : Prop :=
  ∃ N, ∀ n, N ≤ n → f n = g n

theorem distance_eq_zero_iff {x y : Nat} :
    distance x y = 0 ↔ x = y := by
  unfold distance
  by_cases h : x ≤ y <;> simp [h]
  · omega
  · omega

theorem sufficient_implies_exact
    {Action : Type} (M : InformationModel Action) {n : Nat}
    (h : InformationSufficient M n) :
    ∀ a, M.prediction n a = M.factAmount a := h

theorem sufficient_persists
    {Action : Type} (M : InformationModel Action) {n : Nat}
    (h : InformationSufficient M n) :
    ∀ k, n ≤ k → InformationSufficient M k := by
  intro k
  induction k with
  | zero =>
    intro hn
    have eq : n = 0 := by omega
    subst n
    exact h
  | succ k ih =>
    intro hn
    by_cases eq : n = k + 1
    · subst n
      exact h
    · have prev := ih (by omega)
      intro a
      apply distance_eq_zero_iff.mp
      have bound := M.error_nonincreasing k a
      have zero := distance_eq_zero_iff.mpr (prev a)
      rw [zero] at bound
      omega

theorem exact_at_sufficient_implies_eventual
    {Action : Type} (M : InformationModel Action) {n : Nat}
    (h : InformationSufficient M n) :
    EventuallyEqual (fun k a => M.prediction k a)
      (fun _ a => M.factAmount a) := by
  refine ⟨n, ?_⟩
  intro k hnk
  funext a
  exact sufficient_persists M h k hnk a

theorem information_error_is_zero_at_sufficient
    {Action : Type} (M : InformationModel Action) {n : Nat}
    (h : InformationSufficient M n) :
    ∀ a, distance (M.prediction n a) (M.factAmount a) = 0 := by
  intro a
  rw [distance_eq_zero_iff]
  exact h a

structure SubjectivePurposeAmount (Action : Type) where
  factPurposeAmount : Action → Nat
  prediction : Nat → Action → Nat
  error_nonincreasing : ∀ n a,
    distance (prediction (n + 1) a) (factPurposeAmount a) ≤
      distance (prediction n a) (factPurposeAmount a)

def PurposeInformationSufficient {Action : Type}
    (M : SubjectivePurposeAmount Action) (n : Nat) : Prop :=
  ∀ a, M.prediction n a = M.factPurposeAmount a

theorem seprob_equals_fact_at_sufficient
    {Action : Type} (M : SubjectivePurposeAmount Action) {n : Nat}
    (h : PurposeInformationSufficient M n) :
    ∀ a, M.prediction n a = M.factPurposeAmount a := h

theorem purpose_error_nonincreasing
    {Action : Type} (M : SubjectivePurposeAmount Action) :
    ∀ n a,
      distance (M.prediction (n + 1) a) (M.factPurposeAmount a) ≤
        distance (M.prediction n a) (M.factPurposeAmount a) :=
  M.error_nonincreasing

end ATI.Reconstruction.InformationConvergence
