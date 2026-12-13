import ATI.Magnitude

/-!
D9/D10's retrospective 0/1 accounting, T14's algebraic branch, and the
successful-history part of T15. A resolved outcome is supplied as data here;
the physical semantics of target reachability is not inferred from that flag.
No multiplication or numerical embedding of the carrier is needed.
-/
namespace ATI.Quantity
universe u v
open ATI.Magnitude

inductive Outcome where
  | failed
  | succeeded
  deriving DecidableEq

variable {V : Type u} {Event : Type v}

def attributed (C : Carrier V) (outcome : Outcome) (amount : V) : V :=
  match outcome with
  | .failed => C.zero
  | .succeeded => amount

def Q (C : Carrier V) (weight : Event → V) (outcome : Outcome)
    (history : List Event) : V := attributed C outcome (total C weight history)

theorem failure_zero (C : Carrier V) (weight : Event → V) (history : List Event) :
    Q C weight .failed history = C.zero := rfl

theorem success_full_history (C : Carrier V) (weight : Event → V) (history : List Event) :
    Q C weight .succeeded history = total C weight history := rfl

/-- Uniqueness of the two-branch accounting function, not of physical measurement. -/
theorem accounting_unique (C : Carrier V) (amount : V) (f : Outcome → V)
    (hf : f .failed = C.zero) (hs : f .succeeded = amount) (o : Outcome) :
    f o = attributed C o amount := by
  cases o with
  | failed => exact hf
  | succeeded => exact hs

/-- Failure does not erase a supplied positive physical history. -/
theorem failed_with_positive_history (C : Carrier V) (weight : Event → V)
    (history : List Event) (hm : C.lt C.zero (total C weight history)) :
    Q C weight .failed history = C.zero ∧ C.lt C.zero (total C weight history) :=
  ⟨rfl, hm⟩

def prefixQ (C : Carrier V) (increment : Nat → V) (outcome : Outcome) (n : Nat) : V :=
  attributed C outcome (cumulative C increment n)

/-- The same resolved successful outcome is used for all retrospective prefixes. -/
theorem successful_prefix_strict (C : Carrier V) (increment : Nat → V)
    (positive : ∀ n, C.lt C.zero (increment n)) {i j : Nat} (h : i < j) :
    C.lt (prefixQ C increment .succeeded i) (prefixQ C increment .succeeded j) :=
  cumulative_strict C increment positive h

theorem failed_prefix_always_zero (C : Carrier V) (increment : Nat → V) (n : Nat) :
    prefixQ C increment .failed n = C.zero := rfl

theorem successful_finite_window_strict (C : Carrier V) (increment : Nat → V)
    (terminal : Nat) (positive : ∀ n, n < terminal → C.lt C.zero (increment n))
    {i j : Nat} (h : i < j) (hj : j ≤ terminal) :
    C.lt (prefixQ C increment .succeeded i) (prefixQ C increment .succeeded j) :=
  cumulative_strict_until C increment terminal positive h hj

theorem successful_accounting_partition (C : Carrier V) (weight : Event → V)
    (a b : List Event) :
    Q C weight .succeeded (a ++ b) =
      C.add (Q C weight .succeeded a) (Q C weight .succeeded b) :=
  total_append C weight a b

end ATI.Quantity
