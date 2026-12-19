import V3.ExampleRecord
import ATI.Reconstruction.ATIGeneralChoice

namespace ATI.Reconstruction.NormativeAxis
open NormativeDirection NoTruncation T19Closure Coupling GeneralChoice
noncomputable section

section History
variable {E : Type} (C : Chain E)

/-- Event criterion on one fixed record. No comparison of numbers in this definition. -/
def moves (i j : Nat) : Prop :=
  ∃ e ∈ C.events, C.present i e = false ∧ C.present j e = true

theorem new_event_positive (w : E → Rat) (p q : E → Bool) (xs : List E)
    (pos : ∀ e ∈ xs, 0 < w e) :
    (∃ e ∈ xs, p e = false ∧ q e = true) ↔ 0 < increment w p q xs := by
  induction xs with
  | nil => simp [increment]
  | cons e xs ih =>
    have he := pos e List.mem_cons_self
    have ht := ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    have nn : 0 ≤ increment w p q xs := by
      have aux (ys : List E) (h : ∀ x ∈ ys, 0 < w x) : 0 ≤ increment w p q ys := by
        induction ys with
        | nil => change (0:Rat) ≤ 0; decide
        | cons y ys im =>
          have hh := h y List.mem_cons_self
          have t := im (fun a ha => h a (List.mem_cons_of_mem _ ha))
          unfold increment
          split <;> grind only
      exact aux xs (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    have step : (∃ a ∈ e::xs, p a = false ∧ q a = true) ↔
        (p e = false ∧ q e = true) ∨ (∃ a ∈ xs, p a = false ∧ q a = true) := by
      simp only [List.mem_cons]; grind
    rw [step,ht,increment]
    split <;> grind only

theorem moves_iff (i j : Nat) : moves C i j ↔ U C j < U C i := by
  by_cases h : i ≤ j
  · have ht := actual_transition C.weight (C.present i) (C.present j) C.events
      (C.advance i j h) (fun e he => by have := C.positive e he; grind only)
    unfold moves U
    rw [new_event_positive _ _ _ _ C.positive]
    grind only
  · have hj : j ≤ i := by omega
    have rev := factual_direction C hj
    constructor
    · rintro ⟨e,he,hn,hp⟩
      have := C.advance j i hj e he hp
      grind only
    · intro lt
      grind only

theorem moves_iff_Q (i j : Nat) : moves C i j ↔ Q C i < Q C j := by
  rw [moves_iff]
  rcases Nat.le_total i j with h|h
  · have := factual_direction C h; grind only
  · have := factual_direction C h; grind only

theorem no_more_iff_zero (i : Nat) : (¬ ∃ j, moves C i j) ↔ U C i = 0 := by
  have nn (k : Nat) : 0 ≤ U C k := remaining_nonneg _ _ _
    (fun e he => by have := C.positive e he; grind only)
  constructor
  · intro h
    have hn := nn i
    have fin := factual_terminal C
    apply Classical.byContradiction; intro ne
    exact h ⟨C.finish,(moves_iff C i C.finish).mpr (by grind only)⟩
  · rintro hz ⟨j,hj⟩
    have := (moves_iff C i j).mp hj
    have h := nn j
    grind only
end History

section Source
variable {S G I P E : Type} (R : RootReadout S G I P E)

def outstanding (y : S) : Prop :=
  ∃ e ∈ R.events.events, FiniteClosureContent.present
    (HistoricalClosure.closureFrame R.context) y e = false

theorem exhaustion : R.N.ought R.x (fun y => ¬ outstanding R y) := by
  have eq : Normative.Equivalent (fun y => rootRemaining R y = 0) (fun y => ¬ outstanding R y) := by
    intro y
    dsimp only [rootRemaining, outstanding]
    rw [remaining_zero_iff _ _ _ R.numericalPositive]
    grind
  exact (Normative.ought_equivalent _ _ _ _ eq).mp (root_norm R)

theorem outstanding_iff (k : Nat) :
    outstanding R (R.stage k) ↔ ∃ j, moves (rootChain R) k j := by
  constructor
  · rintro ⟨e,he,h⟩
    exact ⟨R.finish,e,he,h,(rootChain R).doneAt e he⟩
  · rintro ⟨j,e,he,h,_⟩
    exact ⟨e,he,h⟩
end Source

section Forecast
variable {E A : Type}
/-- Each represented record has its own events. The two stages are cuts on that record. -/
def added (C : Chain E) (i j : Nat) :=
  increment C.weight (C.present i) (C.present j) C.events

def eventRows (d : Law (Chain E)) (i j : Nat) : T19Closure.Rows :=
  d.rows.map fun r => (r.2,added r.1 i j)

theorem local_account (C : Chain E) {i j : Nat} (h : i ≤ j) :
    added C i j = U C i - U C j :=
  (actual_transition C.weight _ _ C.events (C.advance i j h)
    (fun e he => by have := C.positive e he; grind only)).2.1.symm

theorem meter_reads_drop (V : Meter) (d : Law (Chain E)) {i j : Nat} (h : i ≤ j) :
    V.v (eventRows d i j) = mean d (fun C => U C i) - mean d (fun C => U C j) := by
  rw [lmc]
  unfold mean Coupling.E
  rw [← avg_sub]
  simp only [eventRows,avg,local_account _ h]

theorem meter_reads_gain (V : Meter) (d : Law (Chain E)) {i j : Nat} (h : i ≤ j) :
    V.v (eventRows d i j) = mean d (fun C => Q C j) - mean d (fun C => Q C i) := by
  rw [meter_reads_drop _ _ h,fixed_expected_direction d h]

/-- Unconditional contrast, including the origin correction for different records. -/
theorem contrast (V : Meter) (d e : Law (Chain E)) {i j : Nat} (h : i ≤ j) :
    V.v (eventRows e i j) - V.v (eventRows d i j) =
      (mean e (fun C => Q C j) - mean d (fun C => Q C j)) -
      (mean e (fun C => Q C i) - mean d (fun C => Q C i)) := by
  rw [meter_reads_gain _ _ h,meter_reads_gain _ _ h]
  grind only

/- Forecasts share their background distribution. The endpoint and all events
can depend on the command. A shared prefix amount is only a metering condition. -/
variable {B X : Type} (d : Law B) (k : B → A → Law X) (hist : A → B → X → Chain E)
def laws (m : A) := mix d (fun b => push (k b m) (hist m b))

theorem initial_mean (b0 : B → Rat) (i : Nat)
    (init : ∀ m b x, Q (hist m b x) i = b0 b) (m : A) :
    mean (laws d k hist m) (fun C => Q C i) = mean d b0 := by
  unfold laws
  rw [tower]
  simp only [pushE,init,fixed]

theorem same_start (V : Meter) (b0 : B → Rat) {i j : Nat} (h : i ≤ j)
    (init : ∀ m b x, Q (hist m b x) i = b0 b) (m n : A) :
    V.v (eventRows (laws d k hist m) i j) - V.v (eventRows (laws d k hist n) i j) =
    mean (laws d k hist m) (fun C => Q C j) - mean (laws d k hist n) (fun C => Q C j) := by
  rw [contrast _ _ _ h,initial_mean d k hist b0 i init m,initial_mean d k hist b0 i init n]
  grind only
end Forecast

section Shared
variable {E : Type} (V : Meter) (d e : Law (Chain E)) {i j : Nat}

/-- Fixed readings on both ends leave no room for different drops. -/
theorem equal_ends (h : i ≤ j)
    (left : mean d (fun C => U C i) = mean e (fun C => U C i))
    (right : mean d (fun C => U C j) = mean e (fun C => U C j)) :
    V.v (eventRows d i j) = V.v (eventRows e i j) := by
  rw [meter_reads_drop V d h,meter_reads_drop V e h,left,right]

/-- Compare two increments against ONE factual reference, without interpreting
either subtraction as a nonnegative physical remainder. -/
theorem one_reference (h : i ≤ j) (actual : Law (Chain E))
    (common : mean d (fun C => Q C i) = mean e (fun C => Q C i)) :
    (mean actual (fun C => U C i) - V.v (eventRows d i j)) -
    (mean actual (fun C => U C i) - V.v (eventRows e i j)) =
    mean e (fun C => Q C j) - mean d (fun C => Q C j) := by
  have hd := contrast V d e h
  rw [common] at hd
  grind only
end Shared

/- 给定事件评分时的 D7 推论。这里不证明选择程序必须使用该评分。 -/
section Comparison
variable {A E : Type} (L : A → Law (Chain E)) (i j : Nat)

/-- A diagnostic for D7 on the metered event table only. -/
theorem event_D7 (V : Meter) (Γ : A → Prop) (a : A) (h : i ≤ j) :
    Governed Γ (fun m => V.v (eventRows (L m) i j)) a ↔
      Top Γ (fun m => mean (L m) (fun C => U C i) - mean (L m) (fun C => U C j)) a := by
  simp only [meter_reads_drop _ _ h,governed_iff_top]

theorem excludes_by_gain (V : Meter) (Γ : A → Prop) (a b : A) (h : i ≤ j)
    (hb : Γ b) (common : mean (L a) (fun C => Q C i) = mean (L b) (fun C => Q C i))
    (better : mean (L a) (fun C => Q C j) < mean (L b) (fun C => Q C j)) :
    ¬ Governed Γ (fun m => V.v (eventRows (L m) i j)) a := by
  intro g
  apply g.2
  refine ⟨b,hb,?_⟩
  have hd := contrast V (L a) (L b) h
  grind only
end Comparison

section Example
open NoTruncationTrace
def record (m : Bool) := rootChain (readout m)
def completeScore (m : Bool) (i : Nat) : Rat := if U (record m) i = 0 then 1 else 0

theorem finished (m : Bool) (i : Nat) (hi : 1 ≤ i) : U (record m) i = 0 := by
  apply (remaining_zero_iff _ _ _ (record m).positive).mpr
  intro e he
  exact (record m).advance 1 i hi e he ((record m).doneAt e he)

theorem initial_left (m : Bool) : U (record m) 0 = weight ((),m) := by
  have hu := backward_from_terminal (record m) (Nat.zero_le _)
  change U (record m) 0 = Q (rootChain (readout m)) 1 - Q (rootChain (readout m)) 0 at hu
  rw [hu,initial_q,terminal_q]
  grind only

theorem score_start (m : Bool) : completeScore m 0 = 0 := by
  unfold completeScore
  rw [initial_left]
  have := weight_positive ((),m)
  split <;> grind only

theorem score_after (m : Bool) (i : Nat) (hi : 1 ≤ i) : completeScore m i = 1 := by
  unfold completeScore
  rw [finished m i hi]
  simp

/-- Every pair of stages, both records. No disagreement even on strict
direction within either record. -/
theorem local_exact (m : Bool) (i j : Nat) :
    moves (record m) i j ↔ completeScore m i < completeScore m j := by
  rw [moves_iff]
  have hp := weight_positive ((),m)
  cases i <;> cases j <;>
    simp only [score_start,initial_left,score_after m _ (Nat.succ_pos _),
      finished m _ (Nat.succ_pos _)] <;> grind only

theorem event_value (V : Meter) (m : Bool) :
    V.v (eventRows (point (record m)) 0 1) = weight ((),m) := by
  rw [meter_reads_drop V _ (by decide),pointE,pointE,initial_left,finished m 1 (by decide)]
  grind only

theorem six_nine (V : Meter) :
    (∀ m i j, moves (record m) i j ↔ completeScore m i < completeScore m j) ∧
    (∀ m, (readout m).N.ought (readout m).x (fun y => ¬ outstanding (readout m) y)) ∧
    Governed (fun _ => True) (fun m => completeScore m 1) false ∧
    V.v (eventRows (point (record true)) 0 1) - V.v (eventRows (point (record false)) 0 1) = 3 ∧
    ¬ Governed (fun _ => True) (fun m => V.v (eventRows (point (record m)) 0 1)) false := by
  refine ⟨local_exact,fun m => exhaustion _,⟨trivial,?_⟩,?_,?_⟩
  · rintro ⟨m,_,h⟩
    simp only [score_after _ 1 (by decide)] at h
    grind only
  · rw [event_value,event_value]
    decide +kernel
  · intro g
    apply g.2
    refine ⟨true,trivial,?_⟩
    dsimp only
    rw [event_value,event_value]
    decide +kernel
end Example

#print axioms new_event_positive
#print axioms moves_iff
#print axioms moves_iff_Q
#print axioms no_more_iff_zero
#print axioms exhaustion
#print axioms outstanding_iff
#print axioms local_account
#print axioms meter_reads_drop
#print axioms meter_reads_gain
#print axioms contrast
#print axioms initial_mean
#print axioms same_start
#print axioms equal_ends
#print axioms one_reference
#print axioms event_D7
#print axioms excludes_by_gain
#print axioms finished
#print axioms initial_left
#print axioms score_start
#print axioms score_after
#print axioms local_exact
#print axioms event_value
#print axioms six_nine
end
end ATI.Reconstruction.NormativeAxis
