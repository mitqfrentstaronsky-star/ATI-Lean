import V3.T19Process

/- The source norm identifies the contribution of a block BEFORE
   introducing any numerical value function, probability or command.
   An obligation operator on claims is not an operator on numbers. -/
namespace ATI.Reconstruction.HistoricalReversal.Process.Identity
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer
noncomputable section
variable {S G I P E B X Act Out : Type}

section Original
variable (R : RootReadout S G I P E)

/- The factual prefix, the rest of the record and the terminal amount
   are kept in their original physical units. z is the unknown segment.
   This defines a claim, not an objective function on acts. -/
def insert (a b : S) (z : Rat) : Normative.Claim S := fun y =>
  rootAccumulated R a + z + (rootAccumulated R y - rootAccumulated R b) =
    rootAccumulated R (R.stage R.finish)

theorem balance (a b : S) :
    rootAccumulated R b - rootAccumulated R a =
    rootRemaining R a - rootRemaining R b :=
  partition_balance R.weight
    (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) a)
    (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) b)
    R.events.events

theorem full (y : S) :
    jointContent R y ↔ rootAccumulated R y = rootAccumulated R (R.stage R.finish) := by
  have t := (joint_zero R _).mp (factual_finish R)
  have e := balance R y (R.stage R.finish)
  rw [jointContent,joint_zero]
  grind only

theorem source : R.N.ought R.x (jointContent R) :=
  T19.derivation_sound _ _ _ _ _ R.rules _ R.highest _ (joint_derives R)

theorem source_value (a b : S) :
    Normative.Equivalent (jointContent R)
      (insert R a b (rootAccumulated R b - rootAccumulated R a)) := by
  intro y
  rw [full]
  unfold insert
  grind only

/- A false reading cannot have even ONE point of joint fulfillment. -/
theorem compatible_iff (a b : S) (z : Rat) :
    (∃ y, jointContent R y ∧ insert R a b z y) ↔
      z = rootAccumulated R b - rootAccumulated R a := by
  constructor
  · rintro ⟨y,c,k⟩
    have e := (full R y).mp c
    unfold insert at k
    grind only
  · rintro rfl
    exact ⟨_,factual_finish R,(source_value R a b _).mp (factual_finish R)⟩

/- Full source derivability of the lawful replacement. -/
theorem source_derives (a b : S) :
    T19.Derives R.A (HistoricalClosure.achievementSpan R.context)
      R.stateAt R.horizon
      (insert R a b (rootAccumulated R b - rootAccumulated R a)) :=
  .equivalent (joint_derives R) (source_value R a b)

def Sane := ¬ R.N.ought R.x (fun _ => False)

theorem error_forces_false (a b : S) (z : Rat) (o : R.N.ought R.x (insert R a b z))
    (bad : z ≠ rootAccumulated R b - rootAccumulated R a) :
    R.N.ought R.x (fun _ => False) := by
  have both := R.rules.conjunction R.x _ _ (source R) o
  have eq : Normative.Equivalent (fun y => jointContent R y ∧ insert R a b z y)
      (fun _ => False) := fun y =>
    ⟨fun h => bad ((compatible_iff R a b z).mp ⟨y,h⟩),fun h => False.elim h⟩
  exact (Normative.ought_equivalent _ _ _ _ eq).mp both

theorem ought_iff (ok : Sane R) (a b : S) (z : Rat) :
    R.N.ought R.x (insert R a b z) ↔ z = rootAccumulated R b - rootAccumulated R a := by
  constructor
  · intro o
    exact Classical.byContradiction (fun bad => ok (error_forces_false R a b z o bad))
  · rintro rfl
    exact (Normative.ought_equivalent _ _ _ _ (source_value R a b)).mp (source R)

/- No consistency axiom needed if preserving the content is required. -/
theorem identity_RE (a b : S) (z : Rat) :
    Normative.Equivalent (jointContent R) (insert R a b z) ↔
      z = rootAccumulated R b - rootAccumulated R a := by
  constructor
  · intro eq
    exact (compatible_iff R a b z).mp ⟨_,factual_finish R,(eq _).mp (factual_finish R)⟩
  · rintro rfl
    exact source_value R a b

/- Orientation comes from the original event factors on one history. -/
theorem signed_identity (ok : Sane R) (a b : S) (z : Rat)
    (o : R.N.ought R.x (insert R a b z)) :
    z = rootAccumulated R b - rootAccumulated R a ∧
    z = -(rootRemaining R b - rootRemaining R a) ∧
    (0 < z ↔ historicalBetter R b a) := by
  have e := (ought_iff R ok a b z).mp o
  have p := balance R a b
  rw [factual_advance]
  grind only

/- A value coordinate is proposed only NOW. The physical unit was
   fixed by the insert test; the choice of additive zero is free. -/
def Represents (v : S → Rat) := ∀ a b, R.N.ought R.x (insert R a b (v b-v a))

theorem all_coordinates (ok : Sane R) (v : S → Rat) :
    Represents R v ↔ ∃ k : Rat, ∀ y, v y = k - rootRemaining R y := by
  constructor
  · intro h
    refine ⟨v (R.stage R.finish),?_⟩
    intro y
    have z := (joint_zero R _).mp (factual_finish R)
    have e := (signed_identity R ok y (R.stage R.finish) _ (h _ _)).2.1
    grind only
  · rintro ⟨k,h⟩ a b
    apply (ought_iff R ok a b _).mpr
    rw [balance,h a,h b]
    grind only

theorem exists_coordinate (ok : Sane R) :
    ∃ v, Represents R v ∧ v (R.stage R.finish) = 0 ∧
      ∀ w, Represents R w → w (R.stage R.finish) = 0 → w = v := by
  have z := (joint_zero R _).mp (factual_finish R)
  refine ⟨fun y => 0 - rootRemaining R y,(all_coordinates R ok _).mpr ⟨0,fun _ => rfl⟩,
    by grind only,?_⟩
  intro w hw endw
  obtain ⟨k,h⟩ := (all_coordinates R ok w).mp hw
  have := h (R.stage R.finish)
  funext y
  have := h y
  grind only
end Original

section Trial
/- Model semantics of the SAME insertion. This is an equation about
   represented records. It does not assert O inside a hypothetical world. -/
def fits (C : Chain E) (i j : Nat) (z : Rat) : Prop :=
  ∃ k, U C k = 0 ∧ Q C i + z + (Q C k - Q C j) = Q C C.finish

theorem fits_iff (C : Chain E) (i j : Nat) (z : Rat) :
    fits C i j z ↔ z = Q C j - Q C i := by
  constructor
  · rintro ⟨k,u,e⟩
    have q : Q C C.finish - Q C k = U C k - U C C.finish :=
      partition_balance C.weight (C.present k) (C.present C.finish) C.events
    rw [factual_terminal,u] at q
    grind only
  · intro h
    exact ⟨C.finish,factual_terminal C,by grind only⟩

theorem bridge (R : RootReadout S G I P E) (i j : Nat) (z : Rat) :
    Normative.Equivalent (jointContent R) (insert R (R.stage i) (R.stage j) z) ↔
    fits (rootChain R) i j z := by
  rw [identity_RE,fits_iff]
  rfl

theorem row_identity (C : Chain E) (i n : Nat) (z : Rat)
    (h : fits C i (i+n) z) :
    z = Q C (i+n) - Q C i ∧ z = -(U C (i+n) - U C i) ∧
    (0 < z ↔ moves C i (i+n)) ∧ 0 ≤ z := by
  rw [fits_iff] at h
  have p := factual_direction C (Nat.le_add_right i n)
  rw [moves_iff_Q]
  grind only

variable (r : PreviewRound S E B X Act)
def Valid (m : Act) (v : Chain E → Rat) :=
  ∀ w ∈ (records r m).rows, 0 < w.2 → fits w.1 r.start (r.start+r.length) (v w.1)

/- It suffices to have one compatible completion per positive row.
   Individual case contributions are identified before reducing the law. -/
theorem before_mean (m : Act) {v : Chain E → Rat} (h : Valid r m v) :
    ∀ w ∈ (records r m).rows, 0 < w.2 →
      v w.1 = Q w.1 (r.start+r.length) - Q w.1 r.start ∧
      v w.1 = -(U w.1 (r.start+r.length) - U w.1 r.start) ∧
      (0 < v w.1 ↔ moves w.1 r.start (r.start+r.length)) ∧ 0 ≤ v w.1 :=
  fun w hw hp => row_identity _ _ _ _ (h w hw hp)

theorem lawful (m : Act) : Valid r m (fun C => due C r.start r.length) := by
  intro w _ _
  exact (fits_iff _ _ _ _).mpr (progress _ _ _)

theorem forecast (m : Act) {v : Chain E → Rat} (V : Meter) (h : Valid r m v) :
    estimate V v (records r m) = eventReport r m := by
  apply (report_iff r m _).mp
  refine ⟨V,v,?_,rfl⟩
  intro w hw hp
  apply (block_unique _ _ _ _).mpr
  rw [progress]
  exact (before_mean r m h w hw hp).1

theorem cannot_change_report (m : Act) (v : Chain E → Rat) (V : Meter)
    (bad : estimate V v (records r m) ≠ eventReport r m) :
    ∃ w ∈ (records r m).rows, 0 < w.2 ∧
      ¬ fits w.1 r.start (r.start+r.length) (v w.1) := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply forecast r m V
  intro w hw hp
  exact Classical.byContradiction (fun nf => no ⟨w,hw,hp,nf⟩)

/- Identify the prospective judgment for the same signed quantity.
   No arbitrary second evaluator. No comparison of unpaired histories. -/
def Positive (m n : Act) :=
  ∀ (V W : Meter) (v w : Chain E → Rat), Valid r m v → Valid r n w →
    0 < estimate V v (records r m) - estimate W w (records r n)

theorem positive_iff (R : RootReadout S G I P E) (m n : Act) :
    Positive r m n ↔ forecastRemaining R r m < forecastRemaining R r n := by
  rw [← physical_advance_iff]
  constructor
  · intro h
    have hm := lawful r m
    have hn := lawful r n
    have a := h r.meter r.meter _ _ hm hn
    rw [forecast r m _ hm,forecast r n _ hn] at a
    grind only
  · intro lt V W v w hm hn
    rw [forecast r m _ hm,forecast r n _ hn]
    grind only

/- The direction is the sign of the forecast of the physical quantity
   previously identified by the source norm. It is not E[sign]. -/
theorem normative_result (R : RootReadout S G I P E)
    (C : Normative.Claim S) (eq : Normative.Equivalent C (jointContent R)) :
    R.N.ought R.x C ∧
    EquivalentOn r.represented (⟨C,Positive r⟩ : ForwardNorm S Act) (descentV R r) :=
  ⟨(Normative.ought_equivalent _ _ _ _ eq).mpr (source R),
   fun y => (eq y).trans (joint_zero R y),fun m n _ _ => positive_iff r R m n⟩
end Trial

section Direction
variable (R : RootReadout S G I P E) (r : PreviewRound S E B X Act)

/- Replaceability in the original O. No prior consistency premise. -/
def SameO (v : S → Rat) :=
  ∀ a b, Normative.Equivalent (jointContent R) (insert R a b (v b-v a))

theorem same_iff (v : S → Rat) :
    SameO R v ↔ ∃ k : Rat, ∀ y, v y = k - rootRemaining R y := by
  constructor
  · intro h
    refine ⟨v (R.stage R.finish),?_⟩
    intro y
    have z := (joint_zero R _).mp (factual_finish R)
    have e := (identity_RE R y (R.stage R.finish) _).mp (h _ _)
    rw [balance] at e
    grind only
  · rintro ⟨k,h⟩ a b
    apply (identity_RE R a b _).mpr
    rw [balance,h a,h b]
    grind only

theorem pre_identity (v : S → Rat) (h : SameO R v) (a b : S) :
    R.N.ought R.x (insert R a b (v b - v a)) ∧
    v b - v a = rootAccumulated R b - rootAccumulated R a ∧
    v b - v a = -(rootRemaining R b - rootRemaining R a) ∧
    (0 < v b - v a ↔ historicalBetter R b a) := by
  have e := (identity_RE R a b _).mp (h _ _)
  have p := balance R a b
  refine ⟨(Normative.ought_equivalent _ _ _ _ (h _ _)).mp (source R), e, ?_⟩
  rw [factual_advance]
  grind only

/- Ask the direction question only of the signed unit-calibrated
   difference. The question has no rankings of prospects as inputs. -/
structure Bearing (v : S → Rat) (j : Rat → Prop) : Prop where
  cuts : ∀ a b, j (v b - v a) ↔ historicalBetter R b a
  units : ∀ d k : Rat, 0 < k → (j (k*d) ↔ j d)

theorem origin_exists : ∃ v j, SameO R v ∧ Bearing R v j := by
  let v := fun y => rootAccumulated R y
  have h : SameO R v := fun a b => source_value R a b
  exact ⟨v,fun d => 0 < d,h,fun a b => (pre_identity R v h a b).2.2.2,
    (canonical R).units⟩

theorem bearing_iff (op : OpenCut R) (v : S → Rat) (j : Rat → Prop)
    (h : SameO R v) (axis : Bearing R v j) (d : Rat) : j d ↔ 0 < d := by
  have J : Dial R j := by
    refine ⟨?_,axis.units⟩
    intro a b
    have e : changeOf R a b = v a - v b := by
      have t := (pre_identity R v h b a).2.2.1
      unfold changeOf Ostar
      grind only
    rw [e]
    exact axis.cuts b a
  exact identified_dial R op J d

/- The only semantic identification used here is that the question
   asked after forecasting is the same question about a directed amount.
   The formula does NOT require a positive forecast or a choice order. -/
def SameQuestion (m n : Act) : Prop :=
  ∀ v j, SameO R v → Bearing R v j →
    ∀ (V W : Meter) (f g : Chain E → Rat), Valid r m f → Valid r n g →
      j (estimate V f (records r m) - estimate W g (records r n))

theorem same_question_iff (op : OpenCut R) (m n : Act) :
    SameQuestion R r m n ↔ forecastRemaining R r m < forecastRemaining R r n := by
  rw [← positive_iff]
  constructor
  · intro ans V W f g hm hn
    obtain ⟨v,j,h,a⟩ := origin_exists R
    exact (bearing_iff R op v j h a _).mp (ans v j h a V W f g hm hn)
  · intro p v j h a V W f g hm hn
    exact (bearing_iff R op v j h a _).mpr (p V W f g hm hn)

theorem generated_norm (op : OpenCut R) (C : Normative.Claim S)
    (eq : Normative.Equivalent C (jointContent R)) :
    R.N.ought R.x C ∧
    EquivalentOn r.represented (⟨C,SameQuestion R r⟩ : ForwardNorm S Act) (descentV R r) :=
  ⟨(Normative.ought_equivalent _ _ _ _ eq).mpr (source R),
    fun y => (eq y).trans (joint_zero R y),fun m n _ _ => same_question_iff R r op m n⟩
end Direction

end
end ATI.Reconstruction.HistoricalReversal.Process.Identity
