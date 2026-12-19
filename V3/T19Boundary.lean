import V3.T19Joint

/-!
An independence witness for the supplied Lean interfaces. The example is
NOT asserted to be an agent satisfying a stronger interpretation of P*.
It preserves all physical estimates. A second rule strictly selects the
certain act. No relation is erased and there is no tie between the acts.
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.Example
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer NoTruncationTrace
noncomputable section

/- Reuse the elementary finite sum proof from the supplied
ATIT19EstimateFix. No former theory of choice or fixed points is imported. -/
namespace Arithmetic
open T19Closure
def omitValue (xs : T19Closure.Rows) (x : Rat) := xs.filter fun z => !(z.2 == x)

theorem mass_omit (xs : T19Closure.Rows) (x y : Rat) :
    massAt (omitValue xs x) y = if x = y then 0 else massAt xs y := by
  induction xs with
  | nil => simp [massAt,omitValue]
  | cons z zs ih =>
    simp only [massAt,omitValue,List.filter_cons,beq_iff_eq,Bool.not_eq_true'] at *
    split <;> simp_all [List.filter_cons] <;> split <;> simp_all <;> grind

theorem split_value (xs : T19Closure.Rows) (x : Rat) :
    weighted xs = massAt xs x * x + weighted (omitValue xs x) := by
  induction xs with
  | nil => simp [weighted,massAt,omitValue] <;> grind
  | cons z zs ih =>
    by_cases h : z.2 = x
    · simp [weighted, massAt, omitValue,h] at *; grind
    · simp [weighted, massAt, omitValue,h] at *; grind

theorem same_weight (xs ys : T19Closure.Rows) (h : ∀ x, massAt xs x = massAt ys x) :
    weighted xs = weighted ys := by
  suffices ∀ n : Nat, ∀ a b : T19Closure.Rows, a.length + b.length ≤ n →
      (∀ x, massAt a x = massAt b x) → weighted a = weighted b by
    exact this _ xs ys (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro a b h _
    cases a <;> cases b <;> simp_all
  | succ n ih =>
    intro a b hlen same
    have step (x : Rat) (small :
        (omitValue a x).length + (omitValue b x).length ≤ n) :
        weighted a = weighted b := by
      rw [split_value a x, split_value b x, same x]
      have red := ih _ _ small (by intro y; rw [mass_omit,mass_omit,same y])
      rw [red]
    cases a with
    | cons z zs =>
      apply step z.2
      have h₁ : (omitValue zs z.2).length ≤ zs.length := List.length_filter_le _ _
      have h₂ : (omitValue b z.2).length ≤ b.length := List.length_filter_le _ _
      have he : omitValue (z :: zs) z.2 = omitValue zs z.2 := by simp [omitValue]
      rw [he]; simp only [List.length_cons] at hlen; omega
    | nil =>
      cases b with
      | nil => rfl
      | cons z zs =>
        apply step z.2
        have h₁ : (omitValue zs z.2).length ≤ zs.length := List.length_filter_le _ _
        have he : omitValue (z :: zs) z.2 = omitValue zs z.2 := by simp [omitValue]
        rw [he]; simp only [List.length_nil,List.length_cons] at hlen
        change 0 + _ ≤ _; omega

def meter : Meter where
  v := weighted
  empty := rfl
  certain := by intro x; change 1 * x + 0 = x; grind
  scale := by intro p x; change p*x+0 = p*(1*x+0); grind
  append := by
    intro xs ys
    induction xs with
    | nil => change weighted ys = 0 + weighted ys; grind
    | cons z zs ih =>
      change z.1*z.2 + weighted (zs ++ ys) = z.1*z.2 + weighted zs + weighted ys
      grind
  invariant := same_weight
end Arithmetic

def src := readout true

def both : Chain Event where
  events := [((),false),((),true)]
  nodup := by decide
  weight := weight
  present := fun k _ => decide (1 ≤ k)
  finish := 1
  positive := fun e _ => weight_positive e
  advance := by
    intro i j le e _ h
    simp only [decide_eq_true_eq] at h ⊢
    omega
  doneAt := by intros; rfl

def coin : Law Bool where
  rows := [(false,1/2),(true,1/2)]
  norm := by decide +kernel
  pos := by
    intro r h
    simp at h
    rcases h with rfl|rfl <;> decide +kernel

/-- true is certain 9, false is 6 or 15 on the same physical scale. -/
def branch (m z : Bool) : Chain Event :=
  if m then record true else if z then both else record false

def preview (W : Meter) : PreviewRound Nat Event Unit Bool Bool where
  meter := W
  background := point ()
  base := fun _ => 0
  kernel := fun _ _ => coin
  history := fun m _ z => branch m z
  start := 0
  length := 1
  represented := fun _ => True

def full (m z : Bool) : Rat := if m then 9 else if z then 15 else 6

theorem single (m z : Bool) :
    Q (branch m z) 0 = 0 ∧ Q (branch m z) 1 = full m z ∧
    U (branch m z) 1 = 0 := by
  cases m <;> cases z
  · exact ⟨initial_q false, terminal_q false, finished false 1 (by decide)⟩
  · change Q both 0 = 0 ∧ Q both 1 = 15 ∧ U both 1 = 0
    decide +kernel
  · exact ⟨initial_q true, terminal_q true, finished true 1 (by decide)⟩
  · exact ⟨initial_q true, terminal_q true, finished true 1 (by decide)⟩

theorem block (m z : Bool) : due (branch m z) 0 1 = full m z := by
  rw [progress, (single m z).1, (single m z).2.1]
  grind only

def q (m : Bool) : Rat := if m then 9 else 21/2

theorem measured (W : Meter) (m : Bool) : eventReport (preview W) m = q m := by
  rw [eventReport_eq_gain]
  unfold preview gain
  rw [estimate_mean]
  unfold laws
  rw [tower]
  simp only [pushE,pointE,block]
  change mean coin (fun z => full m z) = q m
  cases m <;> decide +kernel

theorem start_value (W : Meter) :
    estimate (preview W).meter (rootRemaining src)
      (push (preview W).background (preview W).base) = q true := by
  rw [estimate_mean,pushE]
  change mean (point ()) (fun _ => rootRemaining src 0) = _
  rw [pointE]
  change rootRemaining (readout true) ((readout true).stage 0) = _
  rw [root_stage]
  exact initial_left true

theorem remaining (W : Meter) (m : Bool) :
    forecastRemaining src (preview W) m = q true - q m := by
  unfold forecastRemaining balanceAt
  rw [start_value, ← eventReport_eq_gain, measured]

/-- The extra rule averages the mean and the worst supported outcome.
It agrees with the meter at ALL constant prospects. It is not L-MC. -/
def extra (meanValue a b : Rat) := (meanValue + min a b) / 2
theorem certain (x : Rat) : extra x x x = x := by
  unfold extra
  have e : min x x = x := by grind
  rw [e]
  grind

def score (m : Bool) := extra (q m) (full m false) (full m true)
def choose (s : Bool → Rat) := decide (s false < s true)
theorem strict : score false < score true := by decide +kernel
theorem issued : choose score = true := by decide +kernel

def model : PurposeStructure.Model Nat Bool Nat where
  present := fun _ _ => True
  predicts := fun _ _ => 1
  selected := fun _ m => m = choose score
  selected_present := fun _ _ _ => True.intro

def goal : AdvancePurpose model where
  purpose := {
    target := jointContent src
    condition := fun _ => jointContent src
    necessary := fun _ _ h => h
    directs := fun _ _ => jointContent src 1
    evaluation := fun _ _ _ => Iff.rfl
  }
  advances := fun _ m n => score n < score m

def goals : Unit → AdvancePurpose model := fun _ => goal
theorem adopted : AdoptedJoint src goals id 0 () :=
  ⟨rfl,fun _ => Iff.rfl⟩

theorem obeys : Conforms goal 0 := by
  intro c hc
  have e : c = true := (show c = choose score from hc).trans issued
  clear hc
  subst c
  refine ⟨True.intro,factual_finish src,?_⟩
  rintro ⟨m,_,h⟩
  change score true < score m at h
  cases m <;> revert h <;> decide +kernel

theorem open_cut : OpenCut src := by
  refine ⟨0,fun h => ?_⟩
  have e := (joint_zero src 0).mp h
  change rootRemaining (readout true) ((readout true).stage 0) = 0 at e
  rw [root_stage] at e
  have k : U (record true) 0 = 9 := initial_left true
  change U (record true) 0 = 0 at e
  grind only

theorem refutes (W : Meter) : ¬ BoundEquivalenceGoal src (preview W) goals id 0 () := by
  intro eq
  have h := ((adopted_equivalence_iff src (preview W) goals id 0 () adopted).mp eq
    true false True.intro True.intro).mp strict
  rw [measured,measured] at h
  revert h
  decide +kernel

theorem separation (W : Meter) :
    AdoptedJoint src goals id 0 () ∧ Conforms (goals ()) 0 ∧
    model.selected 0 true ∧ (goals ()).advances 0 true false ∧
    (∀ m, Report (preview W) m (q m)) ∧
    forecastRemaining src (preview W) true = 0 ∧
    forecastRemaining src (preview W) false = -3/2 ∧
    ¬ BoundEquivalenceGoal src (preview W) goals id 0 () ∧
    ¬ OneQuestion src (preview W) (model.present 0) ((goals ()).advances 0) := by
  refine ⟨adopted,obeys,issued.symm,strict,?_,?_,?_,refutes W,?_⟩
  · intro m
    exact (report_iff _ _ _).mpr (measured W m).symm
  · rw [remaining]; decide +kernel
  · rw [remaining]; decide +kernel
  · exact fun h => refutes W ((exact_boundary _ _ _ _ _ _ open_cut adopted).mpr h)

theorem concrete_gap :
    AdoptedJoint src goals id 0 () ∧ Conforms goal 0 ∧
    ¬ BoundEquivalenceGoal src (preview Arithmetic.meter) goals id 0 () :=
  ⟨adopted,obeys,refutes Arithmetic.meter⟩

def queryRows (W : Meter) (_m : Bool) :=
  Joint.table (Joint.startLaw (preview W))
    (fun y => rootRemaining src y + rootAccumulated src y)

theorem common (W : Meter) (m : Bool) :
    mean (records (preview W) m) (fun C => Q C (preview W).start) =
      Joint.past src (preview W) := by
  unfold records laws Joint.past Joint.startLaw
  rw [tower,pushE]
  have z (b : Bool) : Q (branch m b) 0 = 0 := (single m b).1
  have k : rootAccumulated src 0 = 0 := initial_q true
  simp only [preview,pushE,z,k,fixed]

theorem aligned (W : Meter) :
    Joint.sameLaw (queryRows W true)
      (Joint.table (records (preview W) true) (Joint.endRead (preview W))) := by
  intro v
  have h : rootRemaining src 0 = 9 := by
    change rootRemaining (readout true) ((readout true).stage 0) = _
    rw [root_stage]
    exact initial_left true
  have k : rootAccumulated src 0 = 0 := initial_q true
  have t : Q (record true) 1 = 9 := terminal_q true
  change massAt [(1*1,rootRemaining src 0 + rootAccumulated src 0)] v =
    massAt [(1*((1/2)*1),Q (record true) 1),(1*((1/2)*1),Q (record true) 1)] v
  rw [h,k,t]
  have a : (9:Rat) + 0 = 9 := by decide +kernel
  rw [a]
  by_cases e : (9:Rat) = v
  · subst v; decide +kernel
  · simp [massAt,e]

/-- All of Joint.result's other input conditions hold together. -/
theorem full_gap (W : Meter) :
    OpenCut src ∧ AdoptedJoint src goals id 0 () ∧ Conforms (goals ()) 0 ∧
    model.selected 0 true ∧
    (∀ m, model.present 0 m →
      mean (records (preview W) m) (fun C => Q C (preview W).start) =
        Joint.past src (preview W)) ∧
    (∀ m, Joint.sameLaw (queryRows W m)
      (Joint.table (Joint.startLaw (preview W))
        (fun y => rootRemaining src y + rootAccumulated src y))) ∧
    Joint.sameLaw (queryRows W true)
      (Joint.table (records (preview W) true) (Joint.endRead (preview W))) ∧
    ¬ GeneralChoice.Top (model.present 0) (Joint.total (preview W)) true ∧
    ¬ BoundEquivalenceGoal src (preview W) goals id 0 () := by
  refine ⟨open_cut,adopted,obeys,issued.symm,fun m _ => common W m,
    fun _ _ => rfl,aligned W,?_,refutes W⟩
  intro top
  have h := top.2 false True.intro
  rw [Joint.total_split src _ false (common W false),
    Joint.total_split src _ true (common W true),measured,measured] at h
  have k : q true < q false := by decide +kernel
  grind only
end
end ATI.Reconstruction.HistoricalReversal.Process.Example
