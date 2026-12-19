import V3.T19LocalPair

namespace ATI.Reconstruction.HistoricalReversal.Process.EqualSteps
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Identity Realization
noncomputable section

/-- A deterministic test of two equal, consecutive changes in a coordinate.
    It involves no probabilities or judgments of acts. -/
def EqualStep (f : Rat → Rat) :=
  ∀ x h, f (x+h+h) - f (x+h) = f (x+h) - f x

variable {S G I P E B X Act Out T : Type}
variable (R : RootReadout S G I P E)

/-- What the actual source establishes on attained triples. -/
theorem actual_steps (v : S → Rat) (ok : SameO R v) (a b c : S)
    (eq : rootAccumulated R c - rootAccumulated R b =
      rootAccumulated R b - rootAccumulated R a) :
    v c - v b = v b - v a := by
  rw [(identity_RE R b c _).mp (ok b c),(identity_RE R a b _).mp (ok a b),eq]

/-- Extending to arbitrary rational displays requires further scope. -/
theorem additive {f : Rat → Rat} (s : EqualStep f) (x y : Rat) :
    f (x+y) - f 0 = (f x - f 0) + (f y - f 0) := by
  have h := s x ((y-x)/2)
  have k := s 0 ((x+y)/2)
  have a : x+(y-x)/2 = (x+y)/2 := by grind
  have b : x+(y-x)/2+(y-x)/2 = y := by grind
  have c : 0+(x+y)/2+(x+y)/2 = x+y := by grind
  rw [b,a] at h
  rw [c,Rat.zero_add] at k
  grind only

theorem repeat_nat {f : Rat → Rat} (s : EqualStep f) (n : Nat) (x : Rat) :
    f (x*n) - f 0 = (f x - f 0)*n := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have e : (↑(n+1) : Rat) = n+1 := by rw [Rat.natCast_add]; rfl
    rw [e,Rat.mul_add,Rat.mul_one,additive s,ih]
    grind

theorem integer {f : Rat → Rat} (s : EqualStep f) (n : Int) :
    f n - f 0 = (f 1 - f 0)*n := by
  have nat (m : Nat) : f (m : Rat) - f 0 = (f 1 - f 0)*m := by
    simpa using repeat_nat s m 1
  cases n with
  | ofNat m => exact nat m
  | negSucc m =>
    change f ((-((m+1 : Nat) : Int) : Int) : Rat) - f 0 = (f 1 - f 0)*((-((m+1 : Nat) : Int) : Int) : Rat)
    rw [Rat.intCast_neg,Rat.intCast_natCast]
    have k := additive s ((m+1 : Nat) : Rat) (-((m+1 : Nat) : Rat))
    rw [Rat.add_neg_cancel,nat] at k
    grind

theorem affine {f : Rat → Rat} (s : EqualStep f) (x : Rat) :
    f x = f 0 + (f 1 - f 0)*x := by
  have nz : (x.den : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp x.den_nz
  have e := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at e
  have prod : x*x.den = (x.num : Rat) :=
    (congrArg (fun v : Rat => v * x.den) e.symm).trans (Rat.div_mul_cancel nz)
  have k := repeat_nat s x.den x
  rw [prod,integer s,← prod] at k
  have z : (f x - f 0 - (f 1 - f 0)*x)*x.den = 0 := by grind
  have := (Rat.mul_eq_zero.mp z).resolve_right nz
  grind only

theorem expectation {f : Rat → Rat} (s : EqualStep f) (d : Law Rat) :
    mean d f = f (LocalPair.score d) := by
  have linear (w : Coupling.Rows Rat) :
      Coupling.E w f = Coupling.E w (fun _ => f 0) + (f 1 - f 0) * Coupling.E w id := by
    induction w with
    | nil => change (0:Rat) = 0 + (f 1 - f 0)*0; grind
    | cons a w ih =>
      obtain ⟨x,p⟩ := a
      rw [Coupling.cons,Coupling.cons,Coupling.cons,ih,affine s x,id_eq]
      grind
  rw [affine s (LocalPair.score d)]
  exact (linear d.rows).trans (by rw [show Coupling.E d.rows (fun _ => f 0) = f 0 from fixed d _]; rfl)

/-- An arbitrary family of forecast channels and an arbitrary final relation.
    Neither positivity, channel weights, unanimity nor completeness are imposed. -/
def profile (f : T → Rat → Rat) (d : Law Rat) := fun t => mean d (f t)
def compareUsing (f : T → Rat → Rat) (J : (T → Rat) → (T → Rat) → Prop) :
    LocalPair.Judge := fun d e => J (profile f d) (profile f e)

variable (f : T → Rat → Rat) (J : (T → Rat) → (T → Rat) → Prop)
theorem profile_point (s : ∀ t, EqualStep (f t)) (d : Law Rat) :
    profile f d = profile f (point (LocalPair.score d)) := by
  funext t
  exact (expectation (s t) d).trans (pointE _ _).symm

theorem stable (s : ∀ t, EqualStep (f t)) :
    LocalPair.Stable (compareUsing f J) := by
  have h (d c : Law Rat) (m : LocalPair.Merge d c) : profile f d = profile f c := by
    rw [profile_point f s d,profile_point f s c,LocalPair.physical m]
  constructor <;> intro d c m w <;> simp only [compareUsing,h d c m] <;> exact ⟨id,id⟩

/-- Scope check. A channel uses just the total but fails the deterministic test. -/
def threshold (x : Rat) : Rat := if 9 ≤ x then 1 else 0
theorem threshold_failure : ¬ EqualStep threshold := by
  intro s
  have bad := s 0 6
  revert bad
  decide +kernel

/-- The full window counter-rule comes entirely from expected channels.
    Thresholds are indexed by rational values, plus one channel for the quantity. -/
def probes : Option Rat → Rat → Rat
  | none => id
  | some t => fun x => if t ≤ x then 1 else 0
def unanimous (a b : Option Rat → Rat) :=
  b none < a none ∧ ∀ t, b (some t) ≤ a (some t)
theorem full_rule : compareUsing probes unanimous = WholeWindow.ahead := rfl

variable (r : PreviewRound S E B X Act) {M : PurposeStructure.Model S Act Out}
    (goals : G → AdvancePurpose M) (read : S → Out) (x : S) (star : G)

theorem equivalent (op : OpenCut R) (ad : AdoptedJoint R goals read x star)
    (cal : ∀ a b, compareUsing f J (point a) (point b) ↔ Apply R a b)
    (reads : LocalPair.Reads r goals x star (compareUsing f J))
    (s : ∀ t, EqualStep (f t)) : BoundEquivalenceGoal R r goals read x star :=
  LocalPair.equivalence R r goals read x star _ op ad cal reads (stable f J s)

theorem locate (op : OpenCut R) (ad : AdoptedJoint R goals read x star)
    (cal : ∀ a b, compareUsing f J (point a) (point b) ↔ Apply R a b)
    (reads : LocalPair.Reads r goals x star (compareUsing f J))
    (fail : ¬ BoundEquivalenceGoal R r goals read x star) :
    ∃ t a h, f t (a+h+h) - f t (a+h) ≠ f t (a+h) - f t a := by
  apply Classical.byContradiction
  intro no
  apply fail
  apply equivalent R f J r goals read x star op ad cal reads
  intro t a h
  exact Classical.byContradiction fun bad => no ⟨t,a,h,bad⟩

open Joint
theorem joint (op : OpenCut R) (ad : AdoptedJoint R goals read x star)
    (cal : ∀ a b, compareUsing f J (point a) (point b) ↔ Apply R a b)
    (reads : LocalPair.Reads r goals x star (compareUsing f J))
    (s : ∀ t, EqualStep (f t))
    (dom : Conforms (goals star) x) (c : Act) (sel : M.selected x c)
    (common : ∀ m, M.present x m →
      mean (records r m) (fun C => Q C r.start) = past R r)
    (a : Act → T19Closure.Rows)
    (neutral : ∀ m, sameLaw (a m)
      (table (startLaw r) (fun y => rootRemaining R y + rootAccumulated R y)))
    (coverage : sameLaw (a c) (table (records r c) (endRead r))) :
    BoundEquivalenceGoal R r goals read x star ∧
    (∀ m, r.meter.v (a m) = total r c) ∧
    forecastRemaining R r c = 0 ∧ GeneralChoice.Top (M.present x) (total r) c ∧
    ∀ m, M.present x m →
      forecastRemaining R r m = r.meter.v (a m) - total r m ∧
      0 ≤ forecastRemaining R r m := by
  have eq := equivalent R f J r goals read x star op ad cal reads s
  exact Joint.result R r goals read x star op ad
    ((exact_boundary R r goals read x star op ad).mp eq) dom c sel common a neutral coverage

/- The same two readings, expressed in the SAME units, agree on the
   entire actual history, while one fails off its attained range. -/
open NoTruncationTrace
def step9 (u : Rat) := 9 * threshold u
theorem attained (y : Nat) :
    rootAccumulated Example.src y = 0 ∨ rootAccumulated Example.src y = 9 := by
  cases y with
  | zero => exact Or.inl (initial_q true)
  | succ y =>
    right
    have e : FiniteClosureContent.present (HistoricalClosure.closureFrame (context true))
        (y+1) ((),true) = true :=
      (FiniteClosureContent.present_iff _ _ _).mpr (by change 1 ≤ y+1; omega)
    change accumulated weight (FiniteClosureContent.present
      (HistoricalClosure.closureFrame (context true)) (y+1)) [((),true)] = 9
    simp only [accumulated,e,ite_true]
    decide +kernel

theorem factual_match (y : Nat) :
    step9 (rootAccumulated Example.src y) = rootAccumulated Example.src y := by
  rcases attained y with h|h <;> rw [h] <;> decide +kernel

theorem range_gap :
    SameO Example.src (fun y => step9 (rootAccumulated Example.src y)) ∧
    ¬ EqualStep step9 ∧
    mean (WholeWindow.forecastLaw false) step9 < mean (WholeWindow.forecastLaw true) step9 ∧
    LocalPair.score (WholeWindow.forecastLaw true) < LocalPair.score (WholeWindow.forecastLaw false) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b
    simp only [factual_match]
    exact source_value Example.src a b
  · intro k
    have bad := k 0 6
    revert bad
    decide +kernel
  · decide +kernel
  · decide +kernel

/-- A deterministic 6 in the unchosen forecast already fails insertion. -/
theorem fails_six :
    ¬ fits (Example.branch false false) 0 1 (step9 (Example.full false false)) := by
  rw [fits_iff,(Example.single false false).2.1,(Example.single false false).1]
  decide +kernel

/- A second route. Require only the actual positive rows of each forecast
   to be valid insertions, in the original unit. Use separate functions
   on records, separate meters and even different encodings for each act. -/
variable (v : T → Act → Chain E → Rat) (meter : T → Act → Meter)
def answers (m : Act) := fun i => estimate (meter i m) (v i m) (records r m)

theorem answers_eq (m : Act) (ok : ∀ i, Valid r m (v i m)) :
    answers r v meter m = fun _ => eventReport r m :=
  funext fun i => forecast r m (meter i m) (ok i)

theorem row_equivalence (op : OpenCut R) (ad : AdoptedJoint R goals read x star)
    (cal : ∀ a b, J (fun _ => a) (fun _ => b) ↔ Apply R a b)
    (useReport : ∀ m n, M.present x m → M.present x n →
      ((goals star).advances x m n ↔ J (answers r v meter m) (answers r v meter n)))
    (ok : ∀ m, M.present x m → ∀ i, Valid r m (v i m)) :
    BoundEquivalenceGoal R r goals read x star := by
  apply (adopted_equivalence_iff R r goals read x star ad).mpr
  intro m n hm hn
  rw [useReport m n hm hn,answers_eq r v meter m (ok m hm),
    answers_eq r v meter n (ok n hn),cal,extension R op]

theorem row_failure (op : OpenCut R) (ad : AdoptedJoint R goals read x star)
    (cal : ∀ a b, J (fun _ => a) (fun _ => b) ↔ Apply R a b)
    (useReport : ∀ m n, M.present x m → M.present x n →
      ((goals star).advances x m n ↔ J (answers r v meter m) (answers r v meter n)))
    (fail : ¬ BoundEquivalenceGoal R r goals read x star) :
    ∃ m, M.present x m ∧ ∃ i, ∃ w ∈ (records r m).rows,
      0 < w.2 ∧ ¬ fits w.1 r.start (r.start+r.length) (v i m w.1) := by
  apply Classical.byContradiction
  intro no
  apply fail
  apply row_equivalence R J r goals read x star v meter op ad cal useReport
  intro m hm i w hw pos
  exact Classical.byContradiction fun bad => no ⟨m,hm,i,w,hw,pos,bad⟩

#print axioms actual_steps
#print axioms affine
#print axioms expectation
#print axioms stable
#print axioms full_rule
#print axioms equivalent
#print axioms locate
#print axioms joint
#print axioms range_gap
#print axioms fails_six
#print axioms row_equivalence
#print axioms row_failure
end
end ATI.Reconstruction.HistoricalReversal.Process.EqualSteps
