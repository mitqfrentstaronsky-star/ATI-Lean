import V3.T19Boundary

/- Post-reflection self-application and proof-relevant transmission.
   The new rules below define a calculus. They are NOT axioms about an
   arbitrary AdvancePurpose. The adequacy hypotheses are visible below. -/
namespace ATI.Reconstruction.HistoricalReversal.Process.Self
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer
noncomputable section
variable {S G I P E B X Act Out : Type}
variable (R : RootReadout S G I P E)

/- Current normative office and historically retained content have
   different quantifiers. The token test below does not use Eligible. -/
def afterContent (x : S) (content : G → Normative.Claim S) : Normative.Claim S :=
  fun y => ∀ p, R.A.root x p → Facts.Possible R.A p → content p y

def tokenDone (p : G) (y : S) : Prop :=
  ∃ t, R.A.afterGeneration p t ∧ R.context.timeline.le t (R.context.position y) ∧
    R.A.history.actual t = R.A.history.target p

variable {M : PurposeStructure.Model S Act Out}
variable (goals : G → AdvancePurpose M) (read : S → Out) (x : S) (star : G)
def contentOf (p : G) := (SourceV (goals p) read x).completion

structure Updated : Prop where
  adopted : AdoptedJoint R goals read x star
  sole : ∀ p, R.A.root x p → p = star
  token : Normative.Equivalent (contentOf goals read x star) (tokenDone R star)

theorem self_application (u : Updated R goals read x star) :
    Facts.Possible R.A star ∧
    Normative.Equivalent (afterContent R x (contentOf goals read x))
      (contentOf goals read x star) ∧
    R.N.ought R.x (afterContent R x (contentOf goals read x)) ∧
    R.N.ought R.x (tokenDone R star) ∧
    (∀ y, tokenDone R star y ↔ rootRemaining R y = 0) ∧
    (∀ p, HistoricalRoots.Eligible R.A R.stateAt R.horizon p →
      ∀ y, tokenDone R star y →
        Achievement.Realized R.A.history (HistoricalClosure.achievementSpan R.context) p y) := by
  have e (y : S) := (u.token y).symm.trans (u.adopted.2 y)
  have poss : Facts.Possible R.A star := by
    obtain ⟨t,b,_,a⟩ := (e _).mpr (factual_finish R)
    exact ⟨t,b,a⟩
  have reduce : Normative.Equivalent (afterContent R x (contentOf goals read x))
      (contentOf goals read x star) := by
    intro y
    refine ⟨fun h => h star u.adopted.1 poss, ?_⟩
    intro h p hp _
    rw [u.sole p hp]
    exact h
  have zero (y : S) := (e y).trans (joint_zero R y)
  have ought := (Normative.ought_equivalent R.N R.x (tokenDone R star)
    (fun y => rootRemaining R y = 0) zero).mpr (root_norm R)
  exact ⟨poss,reduce,(Normative.ought_equivalent R.N R.x _ _
    (fun y => (reduce y).trans (u.token y))).mpr ought,ought,zero,
    fun p hp y h => (e y).mp h p hp⟩

/- Stronger statement: on a covered date, self-application does not
   require proving that every compatible former root lost its office.
   The post-update formula uses actual token achievement for EVERY p. -/
theorem self_without_sole (ad : AdoptedJoint R goals read x star)
    (token : Normative.Equivalent (contentOf goals read x star) (tokenDone R star))
    (covered : ∃ t, R.horizon t ∧ R.stateAt t = x) :
    Facts.Possible R.A star ∧
    Normative.Equivalent (afterContent R x (tokenDone R)) (tokenDone R star) ∧
    R.N.ought R.x (afterContent R x (tokenDone R)) ∧
    R.N.ought R.x (tokenDone R star) := by
  have idJ (y : S) := (token y).symm.trans (ad.2 y)
  have poss : Facts.Possible R.A star := by
    obtain ⟨t,b,_,hit⟩ := (idJ _).mpr (factual_finish R)
    exact ⟨t,b,hit⟩
  have eq : Normative.Equivalent (afterContent R x (tokenDone R)) (tokenDone R star) := by
    intro y
    refine ⟨fun h => h star ad.1 poss,?_⟩
    intro h p hp pp
    obtain ⟨i,hi,ex⟩ := covered
    have hr : R.A.root (R.stateAt i) p := ex.symm ▸ hp
    have eligible := HistoricalRoots.held_later_possible_root_is_eligible
      R.A R.stateAt R.horizon i p hi hr pp
    obtain ⟨t,⟨_,hw⟩,seen,hit⟩ := (idJ y).mp h p eligible
    exact ⟨t,(R.context.birth_scope p t).mpr hw.1,seen,hit⟩
  have ought := (Normative.ought_equivalent R.N R.x (tokenDone R star)
    (fun y => rootRemaining R y = 0) (fun y => (idJ y).trans (joint_zero R y))).mpr (root_norm R)
  exact ⟨poss,eq,(Normative.ought_equivalent R.N R.x _ _ eq).mpr ought,ought⟩

/- A reason may be presented as a command query, as an unfinished
   calculation, or as a numerical coordinate. The second argument of
   calc is an accumulated subtotal, not a free compensating quantity. -/
inductive Form (A : Type) where
  | ask (m : A)
  | calc (rows : T19Closure.Rows) (subtotal : Rat)
  | num (v : Rat)

variable (r : PreviewRound S E B X Act)
def rows (m : Act) :=
  Joint.table (records r m) (fun C => due C r.start r.length)

def amount : Form Act → Rat
  | .ask m => eventReport r m
  | .calc w b => r.meter.v w + b
  | .num a => a

/- Elementary steps of a single calculation. No ordering of actions.
   'post' acts on a probability-weighted contribution, not on a new law. -/
inductive Step : Form Act → Form Act → Prop where
  | openQuery (m : Act) : Step (.ask m) (.calc (rows r m) 0)
  | post (p a b : Rat) (w : T19Closure.Rows) :
      Step (.calc ((p,a)::w) b) (.calc w (b + p*a))
  | finish (b : Rat) : Step (.calc [] b) (.num b)

theorem conserved {u v : Form Act} (s : Step r u v) :
    amount r u = amount r v := by
  cases s with
  | openQuery m =>
    simp only [amount,eventReport_eq_gain,gain,estimate,rows,Joint.table,records,Rat.add_zero]
  | post p a b w =>
    simp only [amount,lmc]
    change p*a + weighted w + b = weighted w + (b+p*a)
    grind only
  | finish b => simp [amount,r.meter.empty,Rat.zero_add]

/- The ONLY initial verdict is between two actual cuts. k and t fix
   the common measurement unit and coordinate origin. The carried
   proposition is allowed to be false. No comparison of histories. -/
inductive Derivation : Form Act → Form Act → Prop → Prop where
  | fact (a b : S) (k t : Rat) (hk : 0 < k) :
      Derivation (.num (k * Ostar R a + t)) (.num (k * Ostar R b + t))
        (historicalBetter R a b)
  | left {u u' v z} : Step r u u' → Derivation u' v z → Derivation u v z
  | right {u v v' z} : Step r v v' → Derivation u v' z → Derivation u v z

theorem sound {u v : Form Act} {z : Prop} (h : Derivation R r u v z) :
    z ↔ amount r v < amount r u := by
  induction h with
  | fact a b k t hk =>
    have eq := ((canonical R).units (changeOf R a b) k hk)
    rw [factual_sign]
    unfold changeOf at *
    simp only [amount]
    rw [← eq]
    grind
  | left s _ ih => rw [conserved r s,ih]
  | right s _ ih => rw [conserved r s,ih]

theorem coordinates (op : OpenCut R) (a b : Rat) :
    ∃ f h : S, ∃ k t : Rat, 0 < k ∧ a = k * Ostar R f + t ∧ b = k * Ostar R h + t := by
  obtain ⟨f,h,hf⟩ := anchor R op
  have pos := (factual_sign R f h).mp hf
  unfold changeOf at pos
  have split (x y : Rat) (lt : y < x) :
      ∃ k t : Rat, 0 < k ∧ x = k * Ostar R f + t ∧ y = k * Ostar R h + t := by
    let k := (x-y) / (Ostar R f - Ostar R h)
    have e : k * (Ostar R f - Ostar R h) = x-y := Rat.div_mul_cancel (by grind only)
    have hk : 0 < k := by
      apply Classical.byContradiction
      intro no
      have bad := Rat.mul_le_mul_of_nonneg_left (show k ≤ 0 by grind only)
        (show 0 ≤ Ostar R f - Ostar R h by grind only)
      rw [Rat.mul_comm _ k,e] at bad
      grind
    exact ⟨k,y-k*Ostar R h,hk,by grind,by grind⟩
  by_cases lt : b < a
  · exact ⟨f,h,split a b lt⟩
  by_cases gt : a < b
  · obtain ⟨k,t,p,u,v⟩ := split b a gt
    exact ⟨h,f,k,t,p,v,u⟩
  · exact ⟨f,f,1,a-Ostar R f,by decide,by grind,by grind⟩

theorem reduce_left (w : T19Closure.Rows) (b : Rat) (v : Form Act) (z : Prop)
    (h : Derivation R r (.num (r.meter.v w + b)) v z) :
    Derivation R r (.calc w b) v z := by
  induction w generalizing b with
  | nil => rw [r.meter.empty,Rat.zero_add] at h; exact .left (.finish b) h
  | cons a w ih =>
    obtain ⟨p,x⟩ := a
    have e := conserved r (.post p x b w)
    simp only [amount] at e
    rw [e] at h
    exact .left (.post p x b w) (ih _ h)

theorem reduce_right (w : T19Closure.Rows) (b : Rat) (u : Form Act) (z : Prop)
    (h : Derivation R r u (.num (r.meter.v w + b)) z) :
    Derivation R r u (.calc w b) z := by
  induction w generalizing b with
  | nil => rw [r.meter.empty,Rat.zero_add] at h; exact .right (.finish b) h
  | cons a w ih =>
    obtain ⟨p,x⟩ := a
    have e := conserved r (.post p x b w)
    simp only [amount] at e
    rw [e] at h
    exact .right (.post p x b w) (ih _ h)

theorem complete (op : OpenCut R) (m n : Act) :
    ∃ z : Prop, Derivation R r (.ask m) (.ask n) z := by
  obtain ⟨a,b,k,t,hk,ha,hb⟩ := coordinates R op (r.meter.v (rows r m) + 0)
    (r.meter.v (rows r n) + 0)
  refine ⟨historicalBetter R a b, .left (.openQuery m) (.right (.openQuery n)
    (reduce_left R r _ _ _ _ (reduce_right R r _ _ _ _ ?_)))⟩
  rw [ha,hb]
  exact .fact a b k t hk

/- Intrinsic meaning of strict advancement in the generated calculus. -/
def warranted (m n : Act) := ∃ z : Prop, Derivation R r (.ask m) (.ask n) z ∧ z

theorem generated_order (op : OpenCut R) (m n : Act) :
    warranted R r m n ↔ forecastRemaining R r m < forecastRemaining R r n := by
  rw [← physical_advance_iff]
  constructor
  · rintro ⟨z,h,hz⟩
    exact (sound R r h).mp hz
  · intro lt
    obtain ⟨z,h⟩ := complete R r op m n
    exact ⟨z,h,(sound R r h).mpr lt⟩

/- This is the upstream normative statement for the relation generated
   from the realization question alone. There is no agent-level choice. -/
theorem generated_self (op : OpenCut R) (ad : AdoptedJoint R goals read x star)
    (token : Normative.Equivalent (contentOf goals read x star) (tokenDone R star))
    (covered : ∃ t, R.horizon t ∧ R.stateAt t = x) :
    R.N.ought R.x (afterContent R x (tokenDone R)) ∧ R.N.ought R.x (tokenDone R star) ∧
    EquivalentOn (M.present x)
      (⟨afterContent R x (tokenDone R), warranted R r⟩ : ForwardNorm S Act)
      (descentV R r) := by
  obtain ⟨_,eq,h1,h2⟩ := self_without_sole R goals read x star ad token covered
  exact ⟨h1,h2,fun y => (eq y).trans ((token y).symm.trans
    ((ad.2 y).trans (joint_zero R y))),fun m n _ _ => generated_order R r op m n⟩

/- Local coherence tests for a relation supplied by an agent. A label
   distinguishes a question about an act from an unfinished calculation.
   There is NO prior stipulation that the relation factors through a scalar. -/
abbrev Test (A : Type) := Form A → Form A → Prop
def Calibrated (J : Test Act) : Prop :=
  ∀ a b : S, ∀ k t : Rat, 0 < k →
    (J (.num (k * Ostar R a + t)) (.num (k * Ostar R b + t)) ↔ historicalBetter R a b)

def Reads (J : Test Act) : Prop :=
  ∀ m n, M.present x m → M.present x n →
    ((goals star).advances x m n ↔ J (.ask m) (.ask n))

def Keeps (J : Test Act) : Prop :=
  ∀ {u v : Form Act}, Step r u v → ∀ w, (J v w → J u w) ∧ (J w v → J w u)
def Only (J : Test Act) : Prop :=
  ∀ {u v : Form Act}, Step r u v → ∀ w, (J u w → J v w) ∧ (J w u → J w v)

theorem carry {J : Test Act} (cal : Calibrated R J) (keep : Keeps r J)
    {u v z} (d : Derivation R r u v z) : z → J u v := by
  induction d with
  | fact a b k t hk => exact (cal a b k t hk).mpr
  | left s _ ih => exact fun hz => (keep s _).1 (ih hz)
  | right s _ ih => exact fun hz => (keep s _).2 (ih hz)

theorem trace {J : Test Act} (cal : Calibrated R J) (only : Only r J)
    {u v z} (d : Derivation R r u v z) : J u v → z := by
  induction d with
  | fact a b k t hk => exact (cal a b k t hk).mp
  | left s _ ih => exact fun h => ih ((only s _).1 h)
  | right s _ ih => exact fun h => ih ((only s _).2 h)

/- No invented strict preference is required to be excluded to obtain Top.
   Even additional preferences cannot authorize a strictly worse command. -/
theorem no_veto {J : Test Act} (op : OpenCut R) (cal : Calibrated R J)
    (keep : Keeps r J) (rd : Reads goals x star J)
    (dom : Conforms (goals star) x) (c : Act) (sel : M.selected x c) :
    (∀ m, M.present x m → forecastRemaining R r c ≤ forecastRemaining R r m) ∧
    GeneralChoice.Top (M.present x) (eventReport r) c := by
  have hc := M.selected_present x c sel
  have low (m : Act) (hm : M.present x m) :
      forecastRemaining R r c ≤ forecastRemaining R r m := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨z,d,hz⟩ := (generated_order R r op m c).mpr (by grind only)
    exact (dom c sel).2.2 ⟨m,hm,(rd m c hm hc).mpr (carry R r cal keep d hz)⟩
  refine ⟨low,hc,?_⟩
  intro m hm
  have h := low m hm
  have e := physical_advance_iff R r m c
  grind only

theorem bound (op : OpenCut R) (ad : AdoptedJoint R goals read x star)
    {J : Test Act} (cal : Calibrated R J) (keep : Keeps r J)
    (only : Only r J) (rd : Reads goals x star J) :
    BoundEquivalenceGoal R r goals read x star := by
  refine ⟨fun y => (ad.2 y).trans (joint_zero R y),?_⟩
  intro m n hm hn
  change (goals star).advances x m n ↔ forecastRemaining R r m < forecastRemaining R r n
  rw [rd m n hm hn,← generated_order R r op]
  constructor
  · intro h
    obtain ⟨z,d⟩ := complete R r op m n
    exact ⟨z,d,trace R r cal only d h⟩
  · rintro ⟨z,d,hz⟩
    exact carry R r cal keep d hz

/- Establish exact strength and consistency. The concrete extension below
   is only used in the reverse implication, never in the forward proof. -/
theorem exact (op : OpenCut R) (ad : AdoptedJoint R goals read x star) :
    BoundEquivalenceGoal R r goals read x star ↔
      ∃ J : Test Act, Calibrated R J ∧ Keeps r J ∧ Only r J ∧ Reads goals x star J := by
  constructor
  · intro eq
    let J : Test Act := fun u v => amount r v < amount r u
    refine ⟨J,?_,?_,?_,?_⟩
    · intro a b k t hk
      exact (sound R r (.fact a b k t hk)).symm
    · intro u v s w
      unfold J
      rw [conserved r s]
      exact ⟨id,id⟩
    · intro u v s w
      unfold J
      rw [conserved r s]
      exact ⟨id,id⟩
    · exact (adopted_equivalence_iff R r goals read x star ad).mp eq
  · rintro ⟨J,cal,keep,only,rd⟩
    exact bound R goals read x star r op ad cal keep only rd

/- Endogenous, nondegenerate F is allowed. No equality between a trial
   law and the full law is requested except for the governed command.
   The reference below is prospective; it is not a read of actual R.finish. -/
theorem final_window (op : OpenCut R) (u : Updated R goals read x star)
    {J : Test Act} (cal : Calibrated R J) (keep : Keeps r J)
    (only : Only r J) (rd : Reads goals x star J)
    (dom : Conforms (goals star) x) (c : Act) (sel : M.selected x c)
    (b : Rat) (prefixMean : ∀ m, M.present x m →
      mean (records r m) (fun C => Q C r.start) = b)
    (query : Act → T19Closure.Rows)
    (neutral : ∀ m n, M.present x m → M.present x n → Joint.sameLaw (query m) (query n))
    (coverage : Joint.sameLaw (query c) (Joint.table (records r c) (Joint.endRead r))) :
    R.N.ought R.x (tokenDone R star) ∧ BoundEquivalenceGoal R r goals read x star ∧
    GeneralChoice.Top (M.present x) (Joint.total r) c ∧
    r.meter.v (query c) - Joint.total r c = 0 ∧
    (∀ m, M.present x m → r.meter.v (query m) = Joint.total r c ∧
      0 ≤ r.meter.v (query m) - Joint.total r m) ∧
    (∀ m n, M.present x m → M.present x n →
       ((goals star).advances x m n ↔
        r.meter.v (query m) - Joint.total r m < r.meter.v (query n) - Joint.total r n)) := by
  have eq := bound R goals read x star r op u.adopted cal keep only rd
  have top := (no_veto R goals x star r op cal keep rd dom c sel).2
  have window (m : Act) (hm : M.present x m) :
      Joint.total r m = b + eventReport r m := by
    have h := meter_reads_gain r.meter (records r m) (Nat.le_add_right r.start r.length)
    rw [prefixMean m hm] at h
    unfold Joint.total
    rw [estimate_mean]
    change mean (records r m) (fun C => Q C (r.start+r.length)) = b +
      r.meter.v (eventRows (records r m) r.start (r.start+r.length))
    grind only
  have link (m : Act) (hm : M.present x m) : r.meter.v (query m) = Joint.total r c :=
    (r.meter.invariant _ _ (neutral m c hm top.1)).trans (r.meter.invariant _ _ coverage)
  have upper (m : Act) (hm : M.present x m) : Joint.total r m ≤ Joint.total r c := by
    rw [window m hm,window c top.1]
    have := top.2 m hm
    grind only
  refine ⟨(self_application R goals read x star u).2.2.2.1,eq,⟨top.1,upper⟩,
    by rw [link c top.1]; grind only,?_,?_⟩
  · intro m hm
    exact ⟨link m hm,by rw [link m hm]; have := upper m hm; grind only⟩
  · intro m n hm hn
    have e := (adopted_equivalence_iff R r goals read x star u.adopted).mp eq m n hm hn
    rw [e,link m hm,link n hn,window m hm,window n hn]
    grind only

namespace TestCase
open Example NoTruncationTrace
theorem updated : Updated src Example.goals id 0 () := by
  refine ⟨adopted,fun p _ => by cases p; rfl,?_⟩
  intro y
  change jointContent src y ↔ tokenDone src () y
  constructor
  · intro h
    obtain ⟨t,_,seen,hit⟩ := h () eligible
    exact ⟨t,Nat.zero_le _,seen,hit⟩
  · rintro ⟨t,_,seen,hit⟩
    intro p hp
    cases p
    change t ≤ y at seen
    change min t 1 = 1 at hit
    exact ⟨1,⟨hp,Nat.zero_le _,Nat.le_refl 1⟩,show 1 ≤ y by omega,rfl⟩

theorem veto_required (W : Meter) {J : Test Bool}
    (cal : Calibrated src J) (rd : Reads Example.goals 0 () J) : ¬ Keeps (preview W) J := by
  intro k
  have top := (no_veto src Example.goals 0 () (preview W) open_cut cal k rd obeys true issued.symm).2
  have h := top.2 false True.intro
  rw [measured,measured] at h
  revert h
  decide +kernel
end TestCase
end
end ATI.Reconstruction.HistoricalReversal.Process.Self
