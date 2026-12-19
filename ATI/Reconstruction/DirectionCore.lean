import ATI.Reconstruction.LawCore
import ATI.Reconstruction.T19
namespace ATI.Reconstruction.NormativeDirection
open T19Closure
noncomputable section

section Actual
variable {E : Type}

/-- Three readings of the same finite occurrence list, never a trial history. -/
def accumulated (w : E → Rat) (p : E → Bool) : List E → Rat
  | [] => 0
  | e :: es => (if p e = true then w e else 0) + accumulated w p es

def remaining (w : E → Rat) (p : E → Bool) : List E → Rat
  | [] => 0
  | e :: es => (if p e = true then 0 else w e) + remaining w p es

def increment (w : E → Rat) (p q : E → Bool) : List E → Rat
  | [] => 0
  | e :: es => (if p e = false ∧ q e = true then w e else 0) + increment w p q es

theorem remaining_nonneg (w : E → Rat) (p : E → Bool) (es : List E)
    (pos : ∀ e ∈ es, 0 ≤ w e) : 0 ≤ remaining w p es := by
  induction es with
  | nil => simp [remaining]
  | cons e es ih =>
    have h := ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    have he := pos e List.mem_cons_self
    cases hp : p e <;> simp [remaining,hp] <;> grind

theorem remaining_zero_iff (w : E → Rat) (p : E → Bool) (es : List E)
    (pos : ∀ e ∈ es, 0 < w e) :
    remaining w p es = 0 ↔ ∀ e ∈ es, p e = true := by
  induction es with
  | nil => simp [remaining]
  | cons e es ih =>
    have hp := pos e List.mem_cons_self
    have ht : ∀ x ∈ es, 0 < w x := fun x hx => pos x (List.mem_cons_of_mem e hx)
    have hn := remaining_nonneg w p es (fun x hx => by have h := ht x hx; grind only)
    have he := ih ht
    constructor
    · intro hz
      have hpe : p e = true := by
        cases h : p e with
        | false => simp [remaining,h] at hz <;> grind
        | true => rfl
      have htail : remaining w p es = 0 := by
        simp [remaining,hpe] at hz
        grind only
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hpe
      · exact he.mp htail x hx
    · intro h
      have hpe := h e List.mem_cons_self
      have htail := he.mpr (fun x hx => h x (List.mem_cons_of_mem e hx))
      simp [remaining,hpe,htail] <;> grind only

/-- Both directions of the very same factual transition. No full-amount scalar. -/
theorem actual_transition (w : E → Rat) (p q : E → Bool) (es : List E)
    (mono : ∀ e ∈ es, p e = true → q e = true)
    (pos : ∀ e ∈ es, 0 ≤ w e) :
    accumulated w q es - accumulated w p es = increment w p q es ∧
    remaining w p es - remaining w q es = increment w p q es ∧
    0 ≤ increment w p q es := by
  induction es with
  | nil => simp [accumulated,remaining,increment] <;> grind only
  | cons e es ih =>
    obtain ⟨hf,hb,hn⟩ := ih
      (fun x hx => mono x (List.mem_cons_of_mem e hx))
      (fun x hx => pos x (List.mem_cons_of_mem e hx))
    have hw := pos e List.mem_cons_self
    have hm := mono e List.mem_cons_self
    cases hp : p e <;> cases hq : q e
    · simp [accumulated,remaining,increment,hp,hq] <;> grind
    · simp [accumulated,remaining,increment,hp,hq] <;> grind
    · have bad := hm hp
      rw [hq] at bad
      contradiction
    · simp [accumulated,remaining,increment,hp,hq] <;> grind

/-- A fixed actual sequence. The trial index occurs nowhere in this structure. -/
structure Chain (E : Type) where
  events : List E
  nodup : events.Nodup
  weight : E → Rat
  present : Nat → E → Bool
  finish : Nat
  positive : ∀ e ∈ events, 0 < weight e
  advance : ∀ i j, i ≤ j → ∀ e ∈ events, present i e = true → present j e = true
  doneAt : ∀ e ∈ events, present finish e = true

def Q (C : Chain E) (k : Nat) := accumulated C.weight (C.present k) C.events
def U (C : Chain E) (k : Nat) := remaining C.weight (C.present k) C.events

theorem factual_direction (C : Chain E) {i j : Nat} (h : i ≤ j) :
    Q C j - Q C i = U C i - U C j ∧ 0 ≤ Q C j - Q C i := by
  obtain ⟨hf,hb,hn⟩ := actual_transition C.weight (C.present i) (C.present j) C.events
    (C.advance i j h) (fun e he => by have h := C.positive e he; grind only)
  unfold Q U
  exact ⟨hf.trans hb.symm,by rw [hf]; exact hn⟩

theorem factual_terminal (C : Chain E) : U C C.finish = 0 :=
  (remaining_zero_iff C.weight (C.present C.finish) C.events C.positive).mpr C.doneAt

/-- Forward and backward reading agree on every suffix, including shifted windows. -/
theorem backward_from_terminal (C : Chain E) {i : Nat} (h : i ≤ C.finish) :
    U C i = Q C C.finish - Q C i := by
  have hd := (factual_direction C h).1
  rw [factual_terminal C] at hd
  grind only

theorem suffix_invariance (C : Chain E) {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) :
    Q C k - Q C i = (Q C j - Q C i) + (U C j - U C k) := by
  have firstLeg := (factual_direction C hij).1
  have bothLegs := (factual_direction C (Nat.le_trans hij hjk)).1
  grind only

end Actual

section Source
open HistoricalClosure
variable {State Goal Index Point Event : Type}

/-- Original T19's derived conjunction is re-expressed as zero *remaining*
actual occurrences; no new normative premise and no numerical F readout. -/
theorem source_remaining_zero
    (A : Facts.Frame State Goal Index Point) (N : Normative.Layer State)
    (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (rules : T19.SourceRules A N (HistoricalClosure.achievementSpan K) stateAt horizon)
    (x : State) (highest : D16.RootPossibilityNorm A N x)
    (roots : List (HistoricalClosure.Selected A stateAt horizon))
    (nonempty : roots ≠ []) (complete : ∀ r, r ∈ roots)
    (C : Magnitude.Carrier Rat) (weight : Event → Rat)
    (events : PaperI.FiniteMeasure.Enumeration
      (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)))
    (positive : ∀ e, FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) e →
      C.lt C.zero (weight e))
    (numericalPositive : ∀ e ∈ events.events, 0 < weight e) :
    N.ought x (fun y => remaining weight
      (FiniteClosureContent.present (HistoricalClosure.closureFrame K) y) events.events = 0) := by
  let frame := HistoricalClosure.closureFrame K
  have source := T19.derive_universe_closure A stateAt horizon K x roots nonempty complete
    C weight events positive
  have eq : Normative.Equivalent (FiniteClosureContent.FullAmountReached frame C weight events)
      (fun y => remaining weight (FiniteClosureContent.present frame y) events.events = 0) := by
    intro y
    change _ ↔ remaining weight (FiniteClosureContent.present frame y) events.events = 0
    rw [← FiniteClosureContent.all_achieved_iff_full_amount frame C weight events positive y,
      FiniteClosureContent.all_achieved_iff_window_present frame y,
      remaining_zero_iff weight (FiniteClosureContent.present frame y) events.events numericalPositive]
    constructor
    · intro h e he
      exact h e ((events.represents e).mp he)
    · intro h e he
      exact h e ((events.represents e).mpr he)
  exact T19.derivation_sound A N _ stateAt horizon rules x highest _
    (T19.Derives.equivalent source eq)
/-- Instantiate the fixed sequence with the actual root-window enumeration, not
with an unrelated list. The stages are observations of a single advancing history.
The completed endpoint is the factual D8 witness, not inferred from O. -/
def fromFrame {Root : Type} (W : FiniteClosureContent.Frame State Root Index Point Event)
    (events : PaperI.FiniteMeasure.Enumeration (FiniteClosureContent.UniverseWindow W))
    (weight : Event → Rat) (stage : Nat → State) (finish : Nat)
    (positive : ∀ e ∈ events.events, 0 < weight e)
    (advance : ∀ i j, i ≤ j → W.timeline.le (W.position (stage i)) (W.position (stage j)))
    (completed : FiniteClosureContent.AllAchieved W (stage finish)) : Chain Event where
  events := events.events
  nodup := events.nodup
  weight := weight
  present := fun i => FiniteClosureContent.present W (stage i)
  finish := finish
  positive := positive
  advance := by
    intro i j hij e _ he
    exact (FiniteClosureContent.present_iff W (stage j) e).mpr
      (W.timeline.trans ((FiniteClosureContent.present_iff W (stage i) e).mp he) (advance i j hij))
  doneAt := by
    intro e he
    exact (FiniteClosureContent.all_achieved_iff_window_present W (stage finish)).mp completed
      e ((events.represents e).mp he)

/-- The actual sequence and the derived normative content share the very same
remaining-event reader. This is the link to the original T19, not a new norm. -/
theorem frame_readout {Root : Type} (W : FiniteClosureContent.Frame State Root Index Point Event)
    (events : PaperI.FiniteMeasure.Enumeration (FiniteClosureContent.UniverseWindow W))
    (weight : Event → Rat) (stage : Nat → State) (finish : Nat)
    (positive : ∀ e ∈ events.events, 0 < weight e)
    (advance : ∀ i j, i ≤ j → W.timeline.le (W.position (stage i)) (W.position (stage j)))
    (completed : FiniteClosureContent.AllAchieved W (stage finish)) (i : Nat) :
    U (fromFrame W events weight stage finish positive advance completed) i =
      remaining weight (FiniteClosureContent.present W (stage i)) events.events := rfl

end Source
section ActualEstimate
open Coupling
variable {E : Type}

/-- Expectation of the entire fixed actual sequence under one information law.
Every trial reads the same functions; it does not replace any stage. -/
theorem fixed_expected_direction (d : Law (Chain E)) {i j : Nat} (h : i ≤ j) :
    mean d (fun C => Q C j) - mean d (fun C => Q C i) =
    mean d (fun C => U C i) - mean d (fun C => U C j) := by
  unfold Coupling.mean Coupling.E
  rw [← avg_sub,← avg_sub]
  apply congrArg (avg d.rows Prod.snd)
  funext r
  exact (factual_direction r.1 h).1
end ActualEstimate
end
end ATI.Reconstruction.NormativeDirection
