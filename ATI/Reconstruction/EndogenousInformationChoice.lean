import ATI.Reconstruction.PhysicalInformationTransition

namespace ATI.Reconstruction.EndogenousInformationChoice

open PhysicalInformationTransition D24InformationFormation

inductive Judgment where
  | ordinary | premium | tied | unresolved
  deriving DecidableEq, BEq, Repr

structure Agent where
  time : ℕ
  fuel : ℕ
  gap : Option (ℚ × ℚ)
  deriving Repr

def premiumFeasible (s : Agent) : Bool := decide (s.time ≤ 1 && 0 < s.fuel)

/-- Endpoints are certified gaps for the common comparison window. An
overlapping interval leaves the order open. -/
def judge (s : Agent) : Judgment :=
  if !premiumFeasible s then .ordinary else
    match s.gap with
    | none => .unresolved
    | some (lo, hi) =>
      if 0 < lo then .premium else if hi < 0 then .ordinary
      else if lo = 0 && hi = 0 then .tied else .unresolved

/-- The fallback is a represented policy at a tie or unresolved comparison. -/
def act (s : Agent) : Process Agent Interaction :=
  .step [(s.time, if s.time > 2 then 0 else
    if judge s = .premium then 16 else 10)] (.finish s)

def spent (s : Agent) (gap : Option (ℚ × ℚ)) : Agent :=
  ⟨s.time + 1, s.fuel - 1, gap⟩

/-- One computation consumes one unit of fuel and emits an interaction.
The later decision is run on the new state. -/
def compute (s : Agent) (gap : Option (ℚ × ℚ))
    (next : Agent → Process Agent Interaction) : Process Agent Interaction :=
  if 0 < s.fuel then .step [(s.time, 1 / 4)] (next (spent s gap)) else act s

/-- A finite executable inference from recorded statewise gaps. -/
def coarseBounds (gaps : List ℚ) : Option (ℚ × ℚ) :=
  match gaps with
  | [] => none
  | x :: xs => some (interval x xs)

/-- For the recorded fair case the exact solver computes the arithmetic mean. -/
def exactBounds (gaps : List ℚ) : Option (ℚ × ℚ) :=
  if gaps.isEmpty then none else
    let mean := gaps.sum / (gaps.length : ℚ)
    some (mean, mean)

inductive Means where
  | immediate | observe | coarse | exact | review
  deriving DecidableEq, Repr

def evidence : List ℚ := [4, 8]

def run (s : Agent) : Means → Process Agent Interaction
  | .immediate => act s
  | .observe =>
    if 0 < s.fuel then
      .step [(s.time, 1 / 4)] (.observe
        (act (spent s (some (-2, -2)))) (act (spent s (some (6, 6)))))
    else act s
  | .coarse => compute s (coarseBounds evidence) act
  | .exact => compute s s.gap (fun s' => compute s' (exactBounds evidence) act)
  | .review => compute s s.gap (fun s' =>
      let afterCoarse := spent s' (coarseBounds evidence)
      if 0 < s'.fuel && judge afterCoarse == .premium then
        compute s' (coarseBounds evidence) act
      else act s')

def cutoff (e : Interaction) : Bool := decide (e.1 ≤ 3)

def value (s : Agent) (m : Means) : ℚ :=
  localValue (branches (run s m)) cutoff Prod.snd

def initial : Agent := ⟨0, 3, none⟩
def late : Agent := ⟨2, 3, none⟩
def options : List Means := [.immediate, .observe, .coarse, .exact, .review]

theorem spent_fuel_decreases (s : Agent) (gap : Option (ℚ × ℚ))
    (available : 0 < s.fuel) : (spent s gap).fuel < s.fuel := by
  simp only [spent]
  omega

theorem physical_step_bound (fuel : ℕ → ℕ) (n : ℕ)
    (decreases : ∀ i < n, fuel (i + 1) < fuel i) : n ≤ fuel 0 := by
  have bound : ∀ i, i ≤ n → fuel i + i ≤ fuel 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h₁ := ih (by omega)
      have h₂ := decreases i (by omega)
      omega
  have h := bound n le_rfl
  omega

theorem finite_max_exists {M : Type*} (candidates : Finset M) (nonempty : candidates.Nonempty)
    (score : M → ℚ) : ∃ m ∈ candidates, ∀ a ∈ candidates, score a ≤ score m := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup' nonempty score
  exact ⟨m, hm, fun a ha => he ▸ Finset.le_sup' score ha⟩

theorem values_initial :
    options.map (value initial) = [10, 53 / 4, 65 / 4, 21 / 2, 41 / 4] := by
  decide +kernel

theorem values_late :
    options.map (value late) = [10, 1 / 4, 1 / 4, 1 / 2, 1 / 4] := by
  decide +kernel

/-- The largest continuation value at the deadline is obtained by evaluating
the generated processes, including all their recorded interactions. -/
theorem late_stop (m : Means) (h : m ≠ .immediate) :
    value late m - value late .immediate ≤ -(19 / 2) := by
  have hv := values_late
  simp only [options, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
  rcases hv with ⟨h₀, h₁, h₂, h₃, h₄⟩
  cases m <;> simp_all <;> norm_num

theorem exact_loses_to_coarse : value initial .exact < value initial .coarse := by
  have hv := values_initial
  simp only [options, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
  rcases hv with ⟨_, _, h₁, h₂, _⟩
  rw [h₁, h₂]
  norm_num

end ATI.Reconstruction.EndogenousInformationChoice
