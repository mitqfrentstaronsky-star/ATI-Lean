import V3.NormativeAxis
namespace ATI.Reconstruction.FactualMeans
open NormativeDirection NoTruncation NormativeAxis
noncomputable section
variable {S G I T E : Type}

/-- Unfold a fixed evolution on full history states. All outside inputs,
including any realized disturbances, must be included in the evolution. -/
def evolve (step : Nat → S → S) (i : Nat) (x : S) : Nat → S
  | 0 => x
  | n+1 => evolve step (i+1) (step i x) n

/-- The law-to-record identification is explicit, not inferred from monotonicity. -/
theorem tracked (step : Nat → S → S) (h : Nat → S)
    (law : ∀ i, step i (h i) = h (i+1)) (i n : Nat) :
    evolve step i (h i) n = h (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [evolve,law,ih,show i+1+n = i+(n+1) by omega]

variable (C : Chain E)
/-- Backward computation with the actual increments in chronological order. -/
def due (i : Nat) : Nat → Rat
  | 0 => 0
  | n+1 => added C i (i+1) + due (i+1) n

theorem suffix (i n : Nat) :
    due C i n = U C i - U C (i+n) := by
  induction n generalizing i with
  | zero => rw [due,Nat.add_zero]; grind only
  | succ n ih =>
    rw [due,local_account C (Nat.le_succ i),ih,show i+1+n = i+(n+1) by omega]
    grind only

theorem progress (i n : Nat) :
    due C i n = Q C (i+n) - Q C i := by
  rw [suffix,(factual_direction C (Nat.le_add_right i n)).1]

theorem completion_iff (i n : Nat) :
    U C (i+n) = 0 ↔ due C i n = U C i := by
  rw [suffix]; grind only

/-- A local split at ANY intervening time, including zero-gain intervals. -/
theorem split_iff (i n m : Nat) :
    U C (i+n+m) = 0 ↔ due C i n + due C (i+n) m = U C i := by
  rw [suffix,suffix]; grind only

/-- Removing any strictly positive realized block breaks the SAME accounting
identity. This says nothing about substituting a different future. -/
theorem cannot_omit (i n m : Nat) (done : U C (i+n+m) = 0)
    (pos : 0 < due C i n) : due C (i+n) m < U C i := by
  have h := (split_iff C i n m).mp done
  grind only

variable (R : RootReadout S G I T E)

/-- Both sides are computed on the one record. The endpoint argument y
belongs to the original normative layer. -/
theorem endpoint_iff (i n : Nat) (y : S) :
    rootRemaining R y = 0 ↔
      due (rootChain R) i n + (rootAccumulated R y - Q (rootChain R) (i+n)) =
        U (rootChain R) i := by
  have h : rootAccumulated R y - Q (rootChain R) (i+n) =
      U (rootChain R) (i+n) - rootRemaining R y :=
    partition_balance R.weight
      (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) (R.stage (i+n)))
      (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) y) R.events.events
  rw [suffix,h]; grind only

/-- All intermediate cuts express ONE obligation by RE. -/
theorem all_cuts_ought :
    R.N.ought R.x (fun y => ∀ i n,
      due (rootChain R) i n + (rootAccumulated R y - Q (rootChain R) (i+n)) =
        U (rootChain R) i) := by
  apply (Normative.ought_equivalent _ _ _ _ _).mp (root_norm R)
  intro y
  exact ⟨fun h i n => (endpoint_iff R i n y).mp h,
    fun h => (endpoint_iff R 0 0 y).mpr (h 0 0)⟩

theorem history_time_iff (step : Nat → S → S)
    (law : ∀ i, step i (R.stage i) = R.stage (i+1)) (i n : Nat) :
    rootRemaining R (evolve step i (R.stage i) n) = 0 ↔
    due (rootChain R) i n = U (rootChain R) i := by
  rw [tracked step R.stage law,root_stage,completion_iff]

/-- A second check: stop at the first zero, not at an arbitrary later stage. -/
theorem first_iff (i n : Nat) :
    (U C (i+n) = 0 ∧ ∀ k < n, U C (i+k) ≠ 0) ↔
    (due C i n = U C i ∧ ∀ k < n, due C i k < U C i) := by
  rw [completion_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  have nn : 0 ≤ U C (i+k) := remaining_nonneg _ _ _
    (fun e he => by have := C.positive e he; grind only)
  rw [suffix]
  grind only

def enters (k : Nat) (e : E) :=
  C.present k e = false ∧ C.present (k+1) e = true

theorem reconstruct (i n : Nat) (e : E) (he : e ∈ C.events) :
    C.present (i+n) e = true ↔
      C.present i e = true ∨ ∃ k, i ≤ k ∧ k < i+n ∧ enters C k e := by
  constructor
  · induction n with
    | zero => exact fun h => Or.inl h
    | succ n ih =>
      intro h
      cases hp : C.present (i+n) e with
      | false => exact Or.inr ⟨i+n,by omega,by omega,hp,h⟩
      | true =>
        rcases ih hp with hi|⟨k,hk,hl,hnew⟩
        · exact Or.inl hi
        · exact Or.inr ⟨k,hk,by omega,hnew⟩
  · rintro (hi|⟨k,_,hk,_,hn⟩)
    · exact C.advance i (i+n) (by omega) e he hi
    · exact C.advance (k+1) (i+n) hk e he hn

theorem unique_entry (e : E) (he : e ∈ C.events) {i j : Nat}
    (hi : enters C i e) (hj : enters C j e) : i = j := by
  have aux (a b : Nat) (ha : enters C a e) (hb : enters C b e) : b ≤ a := by
    apply Classical.byContradiction; intro h
    have h1 := C.advance (a+1) b (by omega) e he ha.2
    rw [hb.1] at h1
    contradiction
  exact Nat.le_antisymm (aux j i hj hi) (aux i j hi hj)

theorem event_iff (i n : Nat) :
    U C (i+n) = 0 ↔ ∀ e ∈ C.events, C.present i e = false →
      ∃ k, i ≤ k ∧ k < i+n ∧ enters C k e := by
  unfold U
  rw [remaining_zero_iff _ _ _ C.positive]
  constructor
  · intro h e he hp
    exact ((reconstruct C i n e he).mp (h e he)).resolve_left (by simp [hp])
  · intro h e he
    apply (reconstruct C i n e he).mpr
    cases hp : C.present i e with
    | false => exact .inr (h e he hp)
    | true => exact .inl rfl

theorem events_and_amount (i n : Nat) :
    (∀ e ∈ C.events, C.present i e = false →
      ∃ k, i ≤ k ∧ k < i+n ∧ enters C k e) ↔ due C i n = U C i :=
  (event_iff C i n).symm.trans (completion_iff C i n)

/-- Do not project a later stage backwards onto y. Quantify only over
intervals actually ending at y. -/
theorem source_events :
    R.N.ought R.x (fun y => rootRemaining R y = 0 ∧
      ∀ i n, R.stage (i+n) = y →
        ∀ e ∈ (rootChain R).events, (rootChain R).present i e = false →
          ∃ k, i ≤ k ∧ k < i+n ∧ enters (rootChain R) k e) := by
  apply (Normative.ought_equivalent _ _ _ _ _).mp (root_norm R)
  intro y
  refine ⟨fun hy => ⟨hy,?_⟩,fun h => h.1⟩
  intro i n h
  apply (event_iff (rootChain R) i n).mp
  rw [← root_stage,h]
  exact hy
end
end ATI.Reconstruction.FactualMeans

namespace ATI.Reconstruction.FactualMeans
open NormativeDirection NormativeAxis Coupling T19Closure
noncomputable section
variable {E : Type}

/-- A law on model records, with its own occurrence list in each row.
The endpoint need not be the finish of any row. -/
theorem estimate_due (V : Meter) (d : Law (Chain E)) (i n : Nat) :
    V.v (eventRows d i (i+n)) = mean d (fun C => due C i n) := by
  rw [meter_reads_gain V d (Nat.le_add_right i n)]
  unfold mean Coupling.E
  rw [← avg_sub]
  apply congrArg (avg d.rows Prod.snd)
  funext z
  exact (progress z.1 i n).symm

theorem two_forecasts (d e : Law (Chain E)) (i n : Nat)
    (origin : mean d (fun C => Q C i) = mean e (fun C => Q C i)) :
    mean d (fun C => due C i n) - mean e (fun C => due C i n) =
      mean d (fun C => Q C (i+n)) - mean e (fun C => Q C (i+n)) := by
  have gain (l : Law (Chain E)) :
      mean l (fun C => due C i n) =
      mean l (fun C => Q C (i+n)) - mean l (fun C => Q C i) := by
    unfold mean Coupling.E
    rw [← avg_sub]
    apply congrArg (avg l.rows Prod.snd)
    funext z
    exact progress z.1 i n
  rw [gain d,gain e,origin]
  grind only
end
end ATI.Reconstruction.FactualMeans
#print axioms ATI.Reconstruction.FactualMeans.tracked
#print axioms ATI.Reconstruction.FactualMeans.suffix
#print axioms ATI.Reconstruction.FactualMeans.progress
#print axioms ATI.Reconstruction.FactualMeans.completion_iff
#print axioms ATI.Reconstruction.FactualMeans.split_iff
#print axioms ATI.Reconstruction.FactualMeans.cannot_omit
#print axioms ATI.Reconstruction.FactualMeans.endpoint_iff
#print axioms ATI.Reconstruction.FactualMeans.all_cuts_ought
#print axioms ATI.Reconstruction.FactualMeans.history_time_iff
#print axioms ATI.Reconstruction.FactualMeans.first_iff
#print axioms ATI.Reconstruction.FactualMeans.reconstruct
#print axioms ATI.Reconstruction.FactualMeans.unique_entry
#print axioms ATI.Reconstruction.FactualMeans.event_iff
#print axioms ATI.Reconstruction.FactualMeans.events_and_amount
#print axioms ATI.Reconstruction.FactualMeans.source_events
#print axioms ATI.Reconstruction.FactualMeans.estimate_due
#print axioms ATI.Reconstruction.FactualMeans.two_forecasts
