import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! # The common value frontier H* is finite (positive proof)

One decision at time `t`. An evaluation object (`Block`) is a finite
stretch of time with an end `endT b : ℕ`: its end is a time label, so a
stretch with no end, such as the whole tail after some time, is not an
object (a purpose's object is completed at a time label, D7). An object need
not be a unit block: a closed-form expression that yields the complete
expected meaning of a long finite window in one computation forms one
evaluation with that window as its object. What is required is a determinate
object, not term-by-term expansion. The partition into objects is fixed and
does not move with a trial endpoint.

The comparison uses the evaluation objects whose expected meanings A has
formed and still holds for the means it currently represents (`inv`). While
A holds P*, every prediction it forms is formed under P* (T-ROOT; forming a
prediction is itself a means P* evaluates), so none of these may be left out;
a prediction not used in one particular comparison still belongs to P*'s
evaluation. Forgotten predictions and predictions about means no longer
represented carry no difference among the present means. H* is the latest end among the invoked blocks
on which two represented means differ (the zero-mean principle). Blocks not
invoked carry no formed expected difference: no prediction about them has
been formed, so they enter the comparison with difference zero, the same for
every pair of means (a common zero). This is not a claim that an expected
difference there equals zero; none exists. An expectation exists only as a
formed representation (D24), and what happens in those blocks is settled
afterwards by the actual history.

The invoked set is a general `Set`; its finiteness is proved, not assumed:

* each invoked block's prediction is carried by its own record
  (D24a(ii)-(iii)): `rec_injOn`;
* each record is formed by an event of the computation the decision rests on
  (Paper I, A.9: forming a record, copying included, is an actual event):
  `formed_mem`;
* that computation has finitely many events (L-NIR): `events_finite`;
* at finite resolution an event forms finitely many distinguishable records:
  `fiber_finite`.

No lower bound on the cost of a record is used; counting events suffices.

Results:
* `inv_finite`: the invoked set is finite.
* `support_finite`: the blocks with a nonzero formed difference are finite.
* `end_le_Hstar`, `zero_beyond`: every nonzero invoked difference lies within
  H*, and beyond H* every invoked difference is exactly zero.
* `minimal`: any shorter window (at least `t`) misses a nonzero invoked
  difference.
* `windowDiff_const`: extending the window past H* changes no comparison. -/

namespace ATI.Reconstruction.FiniteFrontier

/-- The evaluation records of one decision. The fields after `inv` are the
premises listed in the module header. -/
structure Records (Block Rec Ev : Type*) where
  /-- Objects whose expected meanings are formed and still held for the means
  currently represented (all formed under P*). -/
  inv : Set Block
  /-- The record carrying the formed prediction of a block. -/
  record : Block → Rec
  /-- Distinct invoked blocks are carried by distinct records (D24a(iii)). -/
  rec_injOn : Set.InjOn record inv
  /-- The event that formed a record (Paper I, A.9). -/
  formedBy : Rec → Ev
  /-- The events of the computation the decision rests on, including retained
  records formed earlier. -/
  events : Set Ev
  /-- L-NIR: the decision rests on finitely many events. -/
  events_finite : events.Finite
  /-- Every invoked record was formed by one of these events. -/
  formed_mem : ∀ b ∈ inv, formedBy (record b) ∈ events
  /-- Finite resolution: one event forms finitely many distinguishable records. -/
  fiber_finite : ∀ e, {r | formedBy r = e}.Finite

variable {Block Rec Ev Means : Type*}

/-- The records of the invoked blocks are finitely many. -/
theorem records_finite (R : Records Block Rec Ev) : (R.record '' R.inv).Finite := by
  refine (R.events_finite.biUnion fun e _ => R.fiber_finite e).subset ?_
  rintro r ⟨b, hb, rfl⟩
  exact Set.mem_biUnion (R.formed_mem b hb) (by simp)

/-- The invoked blocks are finitely many. -/
theorem inv_finite (R : Records Block Rec Ev) : R.inv.Finite :=
  Set.Finite.of_finite_image (records_finite R) R.rec_injOn

/-- S_t: invoked blocks on which two represented means differ. -/
def support (R : Records Block Rec Ev) (D : Means → Means → Block → ℚ) : Set Block :=
  {b | b ∈ R.inv ∧ ∃ m n, D m n b ≠ 0}

theorem support_finite (R : Records Block Rec Ev) (D : Means → Means → Block → ℚ) :
    (support R D).Finite :=
  (inv_finite R).subset fun _ hb => hb.1

/-- H* = max({t} ∪ ends of S_t). -/
noncomputable def Hstar (R : Records Block Rec Ev) (D : Means → Means → Block → ℚ)
    (endT : Block → ℕ) (t : ℕ) : ℕ :=
  max t ((support_finite R D).toFinset.sup endT)

section
variable (R : Records Block Rec Ev) (D : Means → Means → Block → ℚ) (endT : Block → ℕ) (t : ℕ)

theorem le_Hstar : t ≤ Hstar R D endT t :=
  le_max_left _ _

/-- Every nonzero invoked difference ends within H*. -/
theorem end_le_Hstar {b : Block} (hb : b ∈ support R D) : endT b ≤ Hstar R D endT t :=
  le_max_of_le_right (Finset.le_sup ((Set.Finite.mem_toFinset _).2 hb))

/-- Beyond H*, every invoked difference is exactly zero (strict zero, no
threshold). -/
theorem zero_beyond {b : Block} (hb : b ∈ R.inv) (hlt : Hstar R D endT t < endT b)
    (m n : Means) : D m n b = 0 := by
  by_contra h
  exact absurd (end_le_Hstar R D endT t ⟨hb, m, n, h⟩) (not_le.2 hlt)

/-- Minimality: a window ending before H* (and not before `t`) leaves out a
nonzero invoked difference, so it is not complete. -/
theorem minimal {H : ℕ} (htH : t ≤ H) (hH : H < Hstar R D endT t) :
    ∃ b ∈ support R D, H < endT b := by
  have h' : H < (support_finite R D).toFinset.sup endT := by
    rcases lt_max_iff.1 hH with h | h
    · exact absurd htH (not_le.2 h)
    · exact h
  obtain ⟨b, hb, hlt⟩ := Finset.lt_sup_iff.1 h'
  exact ⟨b, (Set.Finite.mem_toFinset _).1 hb, hlt⟩

/-- The difference between two means on the invoked objects ending by `H`.
Meaningful as a window difference when the invoked objects do not overlap
(a partition), as the zero-mean construction assumes. -/
noncomputable def windowDiff (m n : Means) (H : ℕ) : ℚ :=
  ∑ b ∈ (inv_finite R).toFinset.filter (fun b => endT b ≤ H), D m n b

/-- Extending the window past H* adds nothing to any comparison. -/
theorem windowDiff_const (m n : Means) {H : ℕ} (hH : Hstar R D endT t ≤ H) :
    windowDiff R D endT m n H = windowDiff R D endT m n (Hstar R D endT t) := by
  unfold windowDiff
  symm
  apply Finset.sum_subset
  · intro b hb
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, hb.2.trans hH⟩
  · intro b hb hnot
    simp only [Finset.mem_filter, not_and, not_le] at hb hnot
    exact zero_beyond R D endT t ((Set.Finite.mem_toFinset _).1 hb.1) (hnot hb.1) m n

end

end ATI.Reconstruction.FiniteFrontier
