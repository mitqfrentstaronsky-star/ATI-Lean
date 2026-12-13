import ATI.Reconstruction.EndogenousInformationChoice
import ATI.Reconstruction.ATIT19Bridge

namespace ATI.Reconstruction.LocalWindowFixity

open CommonFullAmount RespectsReality

/-- Append a common tail to every score. -/
theorem same_maximizers {M : Type*} (feasible : M → Prop) (q : M → ℚ)
    (tail : ℚ) (c : M) :
    (feasible c ∧ ∀ m, feasible m → q m ≤ q c) ↔
      (feasible c ∧ ∀ m, feasible m → q m + tail ≤ q c + tail) := by
  simp

/-- With a common tail, attaining the local maximum attains the full
maximum, and their values differ by exactly that tail. -/
theorem maximum_shift {M : Type*} (q : M → ℚ) (tail : ℚ) (c : M) :
    (q c + tail) - q c = tail := by ring

/-- A selector generated from a maximal feasible local score gives a solution
of the existing L-FIX equation. Its output is invariant under trial estimates
because this evaluation reads the fixed local scores. -/
theorem solve_from_local_max {M Ω Path : Type*} [Fintype M] [Fintype Ω]
    (W : WorldModel M Ω Path) (c : M)
    (selects : W.G (expectedQ W) = c)
    (maximal : ∀ m, W.D.feasible m → expectedQ W m ≤ expectedQ W c) :
    let V : (M → ℚ) → M → ℚ := fun _ => expectedQ W
    let Fm : M → ℚ := fun _ => expectedQ W c
    W.IsEstimateOfF V Fm ∧ D10Remainder W V Fm := by
  dsimp only
  have fixed (m : M) :
      expectedF W (fun _ => expectedQ W) (fun _ => expectedQ W c) m =
        expectedQ W c := by
    calc
      _ = expectedF W (fun _ => expectedQ W) (fun _ => expectedQ W c)
          (W.G (expectedQ W)) := expectedF_common W _ _ m
      _ = expectedQ W (W.G (expectedQ W)) := (expectedQ_pick W _ _).symm
      _ = _ := congrArg (expectedQ W) selects
  refine ⟨fun m => (fixed m).symm, ?_⟩
  intro m hm
  change 0 ≤ expectedF W (fun _ => expectedQ W) (fun _ => expectedQ W c) m -
    expectedQ W m
  rw [fixed]
  exact sub_nonneg.mpr (maximal m hm)

/-- Identical local information can admit two different common tails.
The order survives in both completions, but the full maximum differs. -/
theorem full_value_not_identified (localMaximum tail₁ tail₂ : ℚ)
    (different : tail₁ ≠ tail₂) : localMaximum + tail₁ ≠ localMaximum + tail₂ := by
  intro h
  exact different (by linarith)

theorem full_denominator_positive (localMaximum tail : ℚ) :
    0 < localMaximum + tail ↔ -localMaximum < tail := by
  constructor <;> intro h <;> linarith

theorem shifted_ratio_order (x y tail f : ℚ) (positive : 0 < f + tail) :
    (x + tail) / (f + tail) < (y + tail) / (f + tail) ↔ x < y := by
  rw [div_lt_div_iff_of_pos_right positive, add_lt_add_iff_right]

/-- An unformed block can be consistent with two contrary point-mass
readouts. Missing information does not entail a zero expectation. -/
theorem unformed_not_zero :
    ∃ gap₁ gap₂ : ℚ, (none : Option ℚ) = none ∧ gap₁ < 0 ∧ 0 < gap₂ :=
  ⟨-1, 1, rfl, by norm_num, by norm_num⟩

inductive Plan where
  | act (label : ℕ)
  | compute (label : ℕ) (next : Plan)
  | observe (label : ℕ) (no yes : Plan)
  deriving Repr

/-- At each state the model lists the enabled physical primitives and their
successors. One unit of irreversible resource is used at every internal node. -/
structure Primitives (S : Type*) where
  actions : S → List ℕ
  computations : S → List (ℕ × S)
  observations : S → List (ℕ × S × S)

def enumerate {S : Type*} (P : Primitives S) : ℕ → S → List Plan
  | 0, s => (P.actions s).map Plan.act
  | fuel + 1, s =>
    (P.actions s).map Plan.act ++
      (P.computations s).flatMap (fun (label, next) =>
        (enumerate P fuel next).map (Plan.compute label)) ++
      (P.observations s).flatMap (fun (label, no, yes) =>
        (enumerate P fuel no).flatMap (fun n =>
          (enumerate P fuel yes).map (Plan.observe label n)))

inductive Legal {S : Type*} (P : Primitives S) : ℕ → S → Plan → Prop where
  | act {fuel s label} : label ∈ P.actions s → Legal P fuel s (.act label)
  | compute {fuel s label next p} : (label, next) ∈ P.computations s →
      Legal P fuel next p → Legal P (fuel + 1) s (.compute label p)
  | observe {fuel s label no yes p q} : (label, no, yes) ∈ P.observations s →
      Legal P fuel no p → Legal P fuel yes q → Legal P (fuel + 1) s (.observe label p q)

theorem enumerate_complete {S : Type*} {P : Primitives S} {fuel s p}
    (legal : Legal P fuel s p) : p ∈ enumerate P fuel s := by
  induction legal with
  | @act fuel s label h =>
    cases fuel <;> simp [enumerate, h]
  | @compute fuel s label next p h _ ih =>
    simp only [enumerate, List.mem_append]
    exact Or.inl (Or.inr
      (List.mem_flatMap.mpr ⟨(label, next), h, List.mem_map.mpr ⟨p, ih, rfl⟩⟩))
  | @observe fuel s label no yes p q h _ _ ihp ihq =>
    simp only [enumerate, List.mem_append]
    exact Or.inr (List.mem_flatMap.mpr ⟨(label, no, yes), h,
      List.mem_flatMap.mpr ⟨p, ihp, List.mem_map.mpr ⟨q, ihq, rfl⟩⟩⟩)

theorem enumerate_sound {S : Type*} (P : Primitives S) (fuel : ℕ) :
    ∀ s p, p ∈ enumerate P fuel s → Legal P fuel s p := by
  induction fuel with
  | zero =>
    intro s p h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact .act ha
  | succ fuel ih =>
    intro s p h
    simp only [enumerate, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact .act ha
    · obtain ⟨⟨a, next⟩, hn, h⟩ := List.mem_flatMap.mp h
      obtain ⟨child, hc, rfl⟩ := List.mem_map.mp h
      exact .compute hn (ih _ _ hc)
    · obtain ⟨⟨a, no, yes⟩, hn, h⟩ := List.mem_flatMap.mp h
      obtain ⟨pn, hpn, h⟩ := List.mem_flatMap.mp h
      obtain ⟨py, hpy, rfl⟩ := List.mem_map.mp h
      exact .observe hn (ih _ _ hpn) (ih _ _ hpy)

open PhysicalInformationTransition D24InformationFormation ATIT19Bridge
open FirstOrderPolicy FullAmountChain

/-- Convert the already generated traces to the existing product bridge's
input. The product changes the representation of the marginals only. -/
def processRep {M S E : Type*} (run : M → Process S E) (m : M) :
    List (ℚ × List E) :=
  (branches (run m)).map fun r => (r.probability, r.events)

theorem generated_window_solution {M S E : Type*} [Fintype M] [DecidableEq M]
    (run : M → Process S E) (window : E → Prop) [DecidablePred window]
    (weight : E → ℚ) (V : PureQEvaluator) (feasible : M → Prop)
    (c : {m // feasible m})
    (maximal : ∀ m, feasible m →
      localValue (branches (run m)) (fun e => decide (window e)) weight ≤
      localValue (branches (run c.1)) (fun e => decide (window e)) weight) :
    let W := world (processRep run) window weight feasible (fun _ => c)
    let eval : (M → ℚ) → M → ℚ := fun _ m =>
      localValue (branches (run m)) (fun e => decide (window e)) weight
    let Fm : M → ℚ := fun _ => eval (fun _ => 0) c.1
    W.IsEstimateOfF eval Fm ∧ D10Remainder W eval Fm := by
  let B := processOutcome run (fun e => decide (window e)) weight
  have same : SameRule B (processRep run) (contentRule window weight) := by
    intro m
    simp [B, processOutcome, outcome, processRep, contentRule, List.map_map, Function.comp_def]
  let W := world (processRep run) window weight feasible (fun _ => c)
  have readout (m : M) : expectedQ W m =
      localValue (branches (run m)) (fun e => decide (window e)) weight :=
    (coverage (processRep run) V B window weight same feasible (fun _ => c) m).trans
      (process_readout V run (fun e => decide (window e)) weight m)
  have hmax : ∀ m, W.D.feasible m → expectedQ W m ≤ expectedQ W c.1 := by
    intro m hm
    rw [readout, readout]
    exact maximal m hm
  have heval : expectedQ W = fun m =>
      localValue (branches (run m)) (fun e => decide (window e)) weight := funext readout
  have h := solve_from_local_max W c.1 rfl hmax
  rw [heval] at h
  exact h

/-- Two normalized point-mass tables yield different block values while an
unformed report is the same in both cases. -/
theorem unformed_D24_completions :
    let report := fun computed (v : ℚ) => if computed then some v else none
    let read := fun (w : ℚ) =>
      localValue ([⟨1, (), [w]⟩] : List (Branch Unit ℚ)) (fun _ => true) id
    report false (read 1 - read 2) = report false (read 2 - read 1) ∧
      read 1 - read 2 = -1 ∧ read 2 - read 1 = 1 := by norm_num [localValue]

def finiteExample : Primitives Unit :=
  ⟨fun _ => [0, 1], fun _ => [(2, ())], fun _ => [(3, (), ())]⟩

theorem finite_example_count : (enumerate finiteExample 1 ()).length = 8 := by decide

end ATI.Reconstruction.LocalWindowFixity
