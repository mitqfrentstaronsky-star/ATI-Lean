import Init

/-!
Paper I primitive (iv), D5, the finite/discrete-history core of L-NSS and T2.
No global total order, real-valued embedding, subtraction, or utility is assumed.
The zero-adjoined carrier is explicit; infinite sums are outside this module.
-/
namespace ATI.Magnitude
universe u v

structure Carrier (V : Type u) where
  zero : V
  add : V → V → V
  lt : V → V → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  add_lt_add_right : ∀ a b c, lt a b → lt (add a c) (add b c)

variable {V : Type u} {Event : Type v}

def LE (C : Carrier V) (a b : V) : Prop := a = b ∨ C.lt a b

theorem le_refl (C : Carrier V) (a : V) : LE C a a := Or.inl rfl

theorem le_trans (C : Carrier V) {a b c : V}
    (hab : LE C a b) (hbc : LE C b c) : LE C a c := by
  cases hab with
  | inl h => subst b; exact hbc
  | inr h =>
    cases hbc with
    | inl he => subst c; exact Or.inr h
    | inr h' => exact Or.inr (C.lt_trans a b c h h')

theorem le_antisymm (C : Carrier V) {a b : V}
    (hab : LE C a b) (hba : LE C b a) : a = b := by
  cases hab with
  | inl h => exact h
  | inr h =>
    cases hba with
    | inl he => exact he.symm
    | inr h' => exact False.elim (C.lt_irrefl a (C.lt_trans a b a h h'))

theorem grows_by_positive (C : Carrier V) (a d : V)
    (hd : C.lt C.zero d) : C.lt a (C.add a d) := by
  have h := C.add_lt_add_right C.zero d a hd
  rw [C.zero_add, C.add_comm d a] at h
  exact h

def total (C : Carrier V) (weight : Event → V) : List Event → V
  | [] => C.zero
  | e :: es => C.add (weight e) (total C weight es)

theorem total_append (C : Carrier V) (weight : Event → V) (a b : List Event) :
    total C weight (a ++ b) = C.add (total C weight a) (total C weight b) := by
  induction a with
  | nil => exact (C.zero_add _).symm
  | cons e es ih =>
    change C.add (weight e) (total C weight (es ++ b)) =
      C.add (C.add (weight e) (total C weight es)) (total C weight b)
    rw [ih, C.add_assoc]

/-- Partition invariance for a supplied finite list of blocks. -/
theorem total_flatten (C : Carrier V) (weight : Event → V) (blocks : List (List Event)) :
    total C weight blocks.flatten = total C (total C weight) blocks := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    change total C weight (b ++ bs.flatten) =
      C.add (total C weight b) (total C (total C weight) bs)
    rw [total_append, ih]

/-- Aggregation ignores presentation order, not causal history identity. -/
theorem total_perm (C : Carrier V) (weight : Event → V)
    {a b : List Event} (h : List.Perm a b) : total C weight a = total C weight b := by
  induction h with
  | nil => rfl
  | cons e _ ih => exact congrArg (C.add (weight e)) ih
  | swap a b tail =>
    change C.add (weight b) (C.add (weight a) (total C weight tail)) =
      C.add (weight a) (C.add (weight b) (total C weight tail))
    rw [← C.add_assoc, C.add_comm (weight b) (weight a), C.add_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem total_map {Other : Type} (C : Carrier V) (weight : Event → V)
    (events : Other → Event) (indices : List Other) :
    total C weight (indices.map events) = total C (fun i => weight (events i)) indices := by
  induction indices with
  | nil => rfl
  | cons i is ih => exact congrArg (C.add (weight (events i))) ih

/-- n counts interaction additions; it is not a primitive physical time coordinate. -/
def cumulative (C : Carrier V) (increment : Nat → V) : Nat → V
  | 0 => C.zero
  | n + 1 => C.add (cumulative C increment n) (increment n)

theorem cumulative_eq_history_total (C : Carrier V) (increment : Nat → V) (n : Nat) :
    cumulative C increment n = total C increment (List.range n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, total_append]
    change C.add (cumulative C increment n) (increment n) =
      C.add (total C increment (List.range n)) (C.add (increment n) C.zero)
    rw [ih, C.add_zero]

theorem cumulative_step (C : Carrier V) (increment : Nat → V)
    (positive : ∀ n, C.lt C.zero (increment n)) (n : Nat) :
    C.lt (cumulative C increment n) (cumulative C increment (n + 1)) :=
  grows_by_positive C _ _ (positive n)

theorem cumulative_strict (C : Carrier V) (increment : Nat → V)
    (positive : ∀ n, C.lt C.zero (increment n)) {i j : Nat} (h : i < j) :
    C.lt (cumulative C increment i) (cumulative C increment j) := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero i h)
  | succ j ih =>
    have hij : i ≤ j := Nat.le_of_lt_succ h
    cases Nat.eq_or_lt_of_le hij with
    | inl he => subst i; exact cumulative_step C increment positive j
    | inr hl => exact C.lt_trans _ _ _ (ih hl) (cumulative_step C increment positive j)

theorem cumulative_monotone (C : Carrier V) (increment : Nat → V)
    (positive : ∀ n, C.lt C.zero (increment n)) {i j : Nat} (h : i ≤ j) :
    LE C (cumulative C increment i) (cumulative C increment j) := by
  cases Nat.eq_or_lt_of_le h with
  | inl he => exact Or.inl (congrArg (cumulative C increment) he)
  | inr hl => exact Or.inr (cumulative_strict C increment positive hl)

/-- L-NSS's history-wise totality, not totality of V. -/
theorem history_values_comparable (C : Carrier V) (increment : Nat → V)
    (positive : ∀ n, C.lt C.zero (increment n)) (i j : Nat) :
    LE C (cumulative C increment i) (cumulative C increment j) ∨
    LE C (cumulative C increment j) (cumulative C increment i) := by
  cases Nat.le_total i j with
  | inl h => exact Or.inl (cumulative_monotone C increment positive h)
  | inr h => exact Or.inr (cumulative_monotone C increment positive h)

theorem cumulative_injective (C : Carrier V) (increment : Nat → V)
    (positive : ∀ n, C.lt C.zero (increment n)) {i j : Nat}
    (h : cumulative C increment i = cumulative C increment j) : i = j := by
  cases Nat.lt_trichotomy i j with
  | inl hl =>
    have bad := cumulative_strict C increment positive hl
    rw [h] at bad
    exact False.elim (C.lt_irrefl _ bad)
  | inr hr =>
    cases hr with
    | inl he => exact he
    | inr hl =>
      have bad := cumulative_strict C increment positive hl
      rw [h] at bad
      exact False.elim (C.lt_irrefl _ bad)

/-- Only increments within a fixed finite window need be positive. -/
theorem cumulative_strict_until (C : Carrier V) (increment : Nat → V) (bound : Nat)
    (positive : ∀ n, n < bound → C.lt C.zero (increment n))
    {i j : Nat} (h : i < j) (hj : j ≤ bound) :
    C.lt (cumulative C increment i) (cumulative C increment j) := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero i h)
  | succ j ih =>
    have hstep : C.lt (cumulative C increment j) (cumulative C increment (j + 1)) :=
      grows_by_positive C _ _ (positive j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj))
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl he => subst i; exact hstep
    | inr hl =>
      exact C.lt_trans _ _ _ (ih hl (Nat.le_trans (Nat.le_succ j) hj)) hstep

theorem finite_terminal_dominates (C : Carrier V) (increment : Nat → V) (terminal : Nat)
    (positive : ∀ n, n < terminal → C.lt C.zero (increment n))
    (k : Nat) (hk : k ≤ terminal) :
    LE C (cumulative C increment k) (cumulative C increment terminal) := by
  cases Nat.eq_or_lt_of_le hk with
  | inl he => exact Or.inl (congrArg (cumulative C increment) he)
  | inr hl => exact Or.inr (cumulative_strict_until C increment terminal positive hl (Nat.le_refl _))

/-- D6 at indexed-history level: cumulative order recovers the prefix order. -/
theorem cumulative_order_iff_index_order (C : Carrier V) (increment : Nat → V)
    (positive : ∀ n, C.lt C.zero (increment n)) (i j : Nat) :
    LE C (cumulative C increment i) (cumulative C increment j) ↔ i ≤ j := by
  constructor
  · intro h
    cases Nat.le_total i j with
    | inl hij => exact hij
    | inr hji =>
      have eqValues := le_antisymm C h (cumulative_monotone C increment positive hji)
      have eqIndices := cumulative_injective C increment positive eqValues
      exact Nat.le_of_eq eqIndices
  · exact cumulative_monotone C increment positive

/-- On one fixed realized finite span, completion dominates all its prefixes. -/
theorem terminal_dominates_prefix (C : Carrier V) (increment : Nat → V)
    (positive : ∀ n, C.lt C.zero (increment n)) (terminal k : Nat) (hk : k ≤ terminal) :
    LE C (cumulative C increment k) (cumulative C increment terminal) :=
  cumulative_monotone C increment positive hk

end ATI.Magnitude
