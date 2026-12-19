import T19Prefix

/-!
保留 HistoricalClosure.Context，删除实际阶段列的 finish 和 completed。
context.resolved 仍是全局语义数据。纯本地的选择命题见 LocalDecision.t19_prefix。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.OpenHistory
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge JournalBoundary FinalBattle LocalDecision
open ATI.FourScore.Empirical
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}

structure OpenRoot (State Goal Index Point Event : Type) where
  A : Facts.Frame State Goal Index Point
  stateAt : Index → State
  horizon : Index → Prop
  context : HistoricalClosure.Context A stateAt horizon Event
  N : Normative.Layer State
  rules : T19.SourceRules A N (HistoricalClosure.achievementSpan context) stateAt horizon
  x : State
  highest : D16.RootPossibilityNorm A N x
  roots : List (HistoricalClosure.Selected A stateAt horizon)
  nonempty : roots ≠ []
  complete : ∀ r, r ∈ roots
  carrier : Magnitude.Carrier Rat
  weight : Event → Rat
  events : PaperI.FiniteMeasure.Enumeration
    (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame context))
  positive : ∀ e, FiniteClosureContent.UniverseWindow
    (HistoricalClosure.closureFrame context) e → carrier.lt carrier.zero (weight e)
  numericalPositive : ∀ e ∈ events.events, 0 < weight e
  stage : Nat → State
  advance : ∀ i j, i ≤ j → context.timeline.le (context.position (stage i)) (context.position (stage j))

/-- 忘掉终局信息，保留原阶段列。 -/
def forget (C : RootReadout S G I P E) : OpenRoot S G I P E where
  A := C.A
  stateAt := C.stateAt
  horizon := C.horizon
  context := C.context
  N := C.N
  rules := C.rules
  x := C.x
  highest := C.highest
  roots := C.roots
  nonempty := C.nonempty
  complete := C.complete
  carrier := C.carrier
  weight := C.weight
  events := C.events
  positive := C.positive
  numericalPositive := C.numericalPositive
  stage := C.stage
  advance := C.advance

variable (R : OpenRoot S G I P E)
def occurs := FiniteClosureContent.present (HistoricalClosure.closureFrame R.context)
def pastQ (y : S) := accumulated R.weight (occurs R y) R.events.events
def leftU (y : S) := remaining R.weight (occurs R y) R.events.events

def joint : Normative.Claim S := HistoricalRoots.JointRealization R.A
  (HistoricalClosure.achievementSpan R.context) R.stateAt R.horizon
abbrev Der (c : Normative.Claim S) :=
  T19.Derives R.A (HistoricalClosure.achievementSpan R.context) R.stateAt R.horizon c

theorem joint_proof : Der R (joint R) := by
  apply joint_source R.A (HistoricalClosure.achievementSpan R.context) R.stateAt R.horizon (R.roots.map Subtype.val) _ _ R.x
  · intro h
    exact R.nonempty (List.map_eq_nil_iff.mp h)
  · intro p
    constructor
    · intro h
      obtain ⟨r,_,e⟩ := List.mem_map.mp h
      exact e ▸ r.property
    · exact fun h => List.mem_map.mpr ⟨⟨p,h⟩,R.complete _,rfl⟩


theorem all_iff (y : S) :
    joint R y ↔ FiniteClosureContent.AllAchieved (HistoricalClosure.closureFrame R.context) y :=
  ⟨fun a r => (HistoricalClosure.selected_achievement_equivalent R.context r y).mp (a _ r.property),
   fun a p hp => (HistoricalClosure.selected_achievement_equivalent R.context ⟨p,hp⟩ y).mpr (a _)⟩

theorem joint_iff (y : S) : joint R y ↔ leftU R y = 0 := by
  rw [all_iff,FiniteClosureContent.all_achieved_iff_window_present,
    leftU,remaining_zero_iff _ _ _ R.numericalPositive]
  exact ⟨fun a e he => a e ((R.events.represents e).mp he),
    fun a e he => a e ((R.events.represents e).mpr he)⟩

/-- 有满足态的语义与某条给定阶段列走到该态是两个命题。 -/
theorem possible_state (ok : ¬ Der R (fun _ => False)) :
    ∃ y, D16.RootConformance R.A y ∧ leftU R y = 0 := by
  apply Classical.byContradiction
  intro no
  exact ok (.equivalent (.conjunction .highest (joint_proof R)) (fun y =>
    ⟨fun h => no ⟨y,h.1,(joint_iff R y).mp h.2⟩,fun h => h.elim⟩))

/-- 当存在未完成切口时，只要求单调的阶段列可以永远留在该切口。
    这项独立性检验只针对 stage 的类型约束。 -/
def stalled (x : S) : OpenRoot S G I P E :=
  { R with stage := fun _ => x, advance := fun _ _ _ => R.context.timeline.refl _ }

theorem stalled_never_finishes (x : S) (hx : leftU R x ≠ 0)
    (ok : ¬ Der R (fun _ => False)) :
    (¬ Der (stalled R x) (fun _ => False)) ∧
    ¬ ∃ i, FiniteClosureContent.AllAchieved (HistoricalClosure.closureFrame (stalled R x).context)
      ((stalled R x).stage i) := by
  refine ⟨ok,?_⟩
  rintro ⟨i,hi⟩
  exact hx ((joint_iff R x).mp ((all_iff R x).mpr hi))

def seen (x y : S) := R.context.timeline.le (R.context.position y) (R.context.position x)

theorem monotone_seen {x y : S} (h : seen R x y) (e : E) :
    occurs R y e = true → occurs R x e = true :=
  fun he => (FiniteClosureContent.present_iff (HistoricalClosure.closureFrame R.context) x e).mpr
    (R.context.timeline.trans
      ((FiniteClosureContent.present_iff (HistoricalClosure.closureFrame R.context) y e).mp he) h)

/-- 在本轮 x 截去所有尚未出现的事件。 -/
def tape (x : S) : Tape S G E where
  events := R.events.events.filter (occurs R x)
  weight := R.weight
  present := occurs R
  positive := fun e he => R.numericalPositive e (List.mem_filter.mp he).1
  seen := seen R x
  nested := by
    intro a b _ _
    rcases R.context.timeline.total (R.context.position a) (R.context.position b) with ab|ba
    · exact Or.inl (fun e _ => monotone_seen R (x := b) (y := a) ab e)
    · exact Or.inr (fun e _ => monotone_seen R (x := a) (y := b) ba e)
  root := R.A.root x
  operative := R.A.operative x

private theorem accum_filter (w : E → Rat) (p q : E → Bool)
    (h : ∀ e, p e = true → q e = true) (es : List E) :
    accumulated w p (es.filter q) = accumulated w p es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases hq : q e with
    | true => simp [hq,accumulated,ih]
    | false =>
      have hp : p e = false := Bool.eq_false_iff.mpr (fun hp => by
        have t := h e hp
        rw [hq] at t
        cases t)
      simp [hq,hp,accumulated,ih,Rat.zero_add]

theorem cut_exact (x a : S) (ha : seen R x a) :
    amount (tape R x) a = pastQ R a :=
  accum_filter R.weight (occurs R a) (occurs R x)
    (monotone_seen R (x := x) (y := a) ha) R.events.events

/-- 共同参照可以是任意函数。旧命题把它取成一个终局常数。 -/
def test (ref : S → Rat) (o a : S) (z : Rat) : Normative.Claim S :=
  fun y => pastQ R o + z + (pastQ R y - pastQ R a) = ref y

theorem pair_gap (ok : ¬ Der R (fun _ => False)) (ref : S → Rat)
    (o a b : S) (z w : Rat) (l : Der R (test R ref o a z))
    (h : Der R (test R ref o b w)) :
    z - w = pastQ R a - pastQ R b := by
  apply Classical.byContradiction
  intro bad
  apply ok
  refine T19.Derives.equivalent (.conjunction l h) ?_
  intro y
  constructor
  · rintro ⟨p,q⟩
    unfold test at p q
    apply bad
    grind only
  · intro f
    exact f.elim

/-- 只用同一次事件分解的总权重充当参照，没有实际阶段达到该量的假设。 -/
def totalAt (y : S) := pastQ R y + leftU R y
theorem same_total (a b : S) : totalAt R a = totalAt R b := by
  have h : pastQ R b - pastQ R a = leftU R a - leftU R b :=
    partition_balance R.weight (occurs R a) (occurs R b) R.events.events
  unfold totalAt
  grind only

def justified (o a : S) (z : Rat) := Der R (test R (totalAt R) o a z)

theorem accurate (x : S) (ok : ¬ Der R (fun _ => False)) :
    Accurate (tape R x) (justified R) := by
  intro o a b so sa sb z w l h
  rw [cut_exact R x a sa,cut_exact R x b sb]
  exact pair_gap R ok (totalAt R) o a b z w l h

/-- 非空性与唯一性。规范证明允许且只允许真实的段增量。
    正向用一致性，反向只用联合内容可推导和事件分解。 -/
theorem segment_exact (ok : ¬ Der R (fun _ => False)) (o a : S) (z : Rat) :
    justified R o a z ↔ z = pastQ R a - pastQ R o := by
  have good : justified R o a (pastQ R a - pastQ R o) := by
    refine T19.Derives.equivalent (joint_proof R) ?_
    intro y
    rw [joint_iff]
    unfold test totalAt
    grind only
  constructor
  · intro l
    have h := pair_gap R ok (totalAt R) o a a z (pastQ R a - pastQ R o) l good
    grind only
  · rintro rfl
    exact good

/-- 规范推导在已见切口上的外延就是本地无偏的事件差。 -/
theorem justified_local (x : S) (ok : ¬ Der R (fun _ => False))
    (o a : S) (so : seen R x o) (sa : seen R x a) (z : Rat) :
    justified R o a z ↔ localRead (tape R x) (fun _ => 0) o a z := by
  rw [segment_exact R ok]
  unfold localRead
  rw [cut_exact R x a sa,cut_exact R x o so,Rat.add_zero]


/-- 两类 P-SRC 证书逐一等价，连原根和委托链都可以保留。 -/
theorem certificate_local_iff (x : S) (ok : ¬ Der R (fun _ => False))
    (calls : G → G → Prop) (K : Prop → Prop) (p : G) (u v : Rat) :
    Certificate (tape R x) (justified R) calls K p u v ↔
    Certificate (tape R x) (localRead (tape R x) (fun _ => 0)) calls K p u v := by
  constructor
  · exact change_read (tape R x) (justified R) calls
      (fun o a so sa z => (justified_local R x ok o a so sa z).mp)
  · exact change_read (tape R x) (localRead (tape R x) (fun _ => 0)) calls
      (fun o a so sa z => (justified_local R x ok o a so sa z).mpr)

def amountTarget :=
  FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame R.context)
    R.carrier R.weight R.events

theorem joint_amount (y : S) : joint R y ↔ amountTarget R y :=
  (all_iff R y).trans (FiniteClosureContent.all_achieved_iff_full_amount
    (HistoricalClosure.closureFrame R.context) R.carrier R.weight R.events R.positive y)

variable (x : S)
variable {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    {J : ContentReflection.Reflection S G}

/-- 仅负责目标身份。它不声称主体已经持有这个根。 -/
structure TargetMatch (gs : G → AdvancePurpose M) (read : S → O) (star : G)
    (J : ContentReflection.Reflection S G) : Prop where
  content : Normative.Equivalent (J.targetContent star) (amountTarget R)
  own : Normative.Equivalent (Self.contentOf gs read x star) (J.targetContent star)

theorem target_iff (h : TargetMatch R x gs read star J) (y : S) :
    (gs star).purpose.target (read y) ↔ leftU R y = 0 :=
  (h.own y).trans ((h.content y).trans ((joint_amount R y).symm.trans (joint_iff R y)))

/-- 如需实际接纳和排除冲突的根，仍要反思的两个事实条件。 -/
theorem actual_adoption (h : TargetMatch R x gs read star J)
    (recognized : J.recognizes R.x star)
    (step : T19.CompletedIndependentReflection R.A (HistoricalClosure.achievementSpan R.context)
      R.stateAt R.horizon J R.x x) :
    R.A.root x star ∧ (∀ p, R.A.incompatible x star p → ¬ R.A.root x p) := by
  obtain ⟨_,root,excl⟩ := T19.t19_after_completed_independent_reflection
    R.A R.stateAt R.horizon R.context R.N R.rules R.x x R.highest R.roots R.nonempty
    R.complete R.carrier R.weight R.events R.positive J star h.content recognized step
  exact ⟨root,excl⟩

variable (r : PreviewRound S E B X A)
open T19Review (seenList count_list)

structure HistoryWindow (star : G) (birth H : Nat) : Prop where
  generated : R.context.position (R.stage birth) = R.context.generated star
  active : birth ≤ r.start
  endpoint : r.start + r.length = H
  noEarlier : ∀ m b z k, k < birth → seenList (r.history m b z) k = []
  units : ∀ m b z e, e ∈ seenList (r.history m b z) H →
    (r.history m b z).weight e = R.weight e

variable {birth H : Nat}
theorem physical_sum (h : HistoryWindow R r star birth H)
    (m : A) (b : B) (z : X) (k : Nat) (hk : k ≤ H) :
    Q (r.history m b z) k = ((seenList (r.history m b z) k).map R.weight).sum := by
  rw [Q,count_list]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨inList,yes⟩ := List.mem_filter.mp he
  exact h.units m b z e (List.mem_filter.mpr
    ⟨inList,(r.history m b z).advance k H hk e inList yes⟩)

private theorem perm_sum {l k : List Rat} (h : l.Perm k) : l.sum = k.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; grind only
  | trans _ _ i j => exact i.trans j

/-- History agreement is equality of the past event records up to permutation.
    No common enumeration of later events or equality of amounts is assumed. -/
theorem homogeneous_at (h : HistoryWindow R r star birth H)
    (m : A) (b : B) (z : X) (k : Nat) (hk : k ≤ H) (y : S)
    (hist : (seenList (r.history m b z) k).Perm
      (R.events.events.filter
        (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) y))) :
    Q (r.history m b z) k = pastQ R y := by
  rw [physical_sum R r h m b z k hk,pastQ,count_list]
  exact perm_sum (hist.map R.weight)

def BaseRecords : Prop :=
  ∀ m b z, (seenList (r.history m b z) r.start).Perm
    (R.events.events.filter
      (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) (r.base b)))

theorem physical_prefix (h : HistoryWindow R r star birth H) (base : BaseRecords R r)
    (menu : A → Prop) : Prefix r menu (mean r.background (fun b => pastQ R (r.base b))) := by
  have eq (m b z) := homogeneous_at R r h m b z r.start
    (by rw [← h.endpoint]; omega) (r.base b) (base m b z)
  intro m _
  exact initial_mean r.background r.kernel r.history (fun b => pastQ R (r.base b))
    r.start eq m

def windowM (R : OpenRoot S G I P E) (H : Nat) (C : Chain E) :=
  ((seenList C H).map R.weight).sum

/-- 对原来的已闭合预测链，读数在外延上只读 H 前的可见事件。
    从条件标记过渡到这一公式仍需每条模拟链的 resolved_full。 -/
theorem row_visible (h : HistoryWindow R r star birth H) (m : A) (b : B) (z : X) :
    d10 r resolved m (r.history m b z) = windowM R H (r.history m b z) := by
  rw [d10_read,resolved_full]
  change Q (r.history m b z) (r.start+r.length) = _
  rw [h.endpoint]
  exact physical_sum R r h m b z H (Nat.le_refl _)

theorem fixed_prior (h : HistoryWindow R r star birth H) (m : A) :
    prior r resolved m = mean (records r m) (windowM R H) := by
  rw [total_amount,Joint.total,estimate_mean]
  unfold records laws Joint.endRead
  rw [tower,tower]
  apply congrArg (mean r.background)
  funext b
  rw [pushE,pushE]
  apply congrArg (mean (r.kernel b m))
  funext z
  rw [h.endpoint]
  exact physical_sum R r h m b z H (Nat.le_refl _)


/-- 完全保留原 signed forecastRemaining 的运算。 -/
def forecast (m : A) :=
  estimate r.meter (leftU R) (push r.background r.base) -
    gain r.meter r.background r.kernel r.history r.start r.length m

def descent : ForwardNorm S A where
  completion := fun y => leftU R y = 0
  better := fun m n => forecast R r m < forecast R r n

def OpenGoal (gs : G → AdvancePurpose M) (read : S → O) (star : G) :=
  EquivalentOn (M.present x) (SourceV (gs star) read x) (descent R r)

theorem forecast_eq (L : Nat) (m : A) :
    forecast R (WindowRatchet.withLength r L) m =
      mean r.background (fun b => leftU R (r.base b)) -
        (WindowRatchet.level r m (r.start + L) - WindowRatchet.level r m r.start) := by
  change estimate r.meter (leftU R) (push r.background r.base) -
      gain r.meter r.background r.kernel r.history r.start L m =
    mean r.background (fun b => leftU R (r.base b)) -
      (mean (laws r.background r.kernel r.history m) (fun C => Q C (r.start+L)) -
       mean (laws r.background r.kernel r.history m) (fun C => Q C r.start))
  unfold gain
  rw [estimate_mean,pushE,estimate_mean,← estimate_due r.meter,
    meter_reads_gain _ _ (Nat.le_add_right r.start L)]

theorem invariant {menu : A → Prop} {b : Nat}
    (fb : WindowRatchet.FrontierBound r menu b) {m n : A} (hm : menu m) (hn : menu n)
    {L L' : Nat} (hL : b ≤ r.start + L) (hL' : b ≤ r.start + L') :
    (descent R (WindowRatchet.withLength r L)).better m n ↔
      (descent R (WindowRatchet.withLength r L')).better m n := by
  change forecast R (WindowRatchet.withLength r L) m <
      forecast R (WindowRatchet.withLength r L) n ↔
    forecast R (WindowRatchet.withLength r L') m < forecast R (WindowRatchet.withLength r L') n
  rw [forecast_eq, forecast_eq, forecast_eq, forecast_eq]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hL
  obtain ⟨j', hj'⟩ := Nat.exists_eq_add_of_le hL'
  have e := WindowRatchet.gap_frozen r fb hm hn j
  have e' := WindowRatchet.gap_frozen r fb hm hn j'
  rw [hj, hj']
  grind only

def dataRows (m : A) : ATI.FourScore.Entries :=
  Joint.table (records r m) (d10 r resolved m)

theorem table_mean (a : A) :
    ATI.FourScore.weighted (dataRows r a) = prior r resolved a :=
  FourChoice.table_prior r resolved a

variable (calls : S → G → G → Prop) (V : ATI.FourScore.Reader)

/-- 将本地定理应用到同一套 D10 表，得到原来六项结论。
    只用到在场手段已被表征这个方向。若 done 代表实际比较的日志，
    则应改用 t19_prefix 的一般 done 和相应覆盖条件。 -/
theorem t19_final_open {c : A} (front : Nat → Nat) (t : Nat)
    (target : TargetMatch R x gs read star J)
    (h : HistoryWindow R r star birth (WindowRatchet.ratchet front t))
    (base : BaseRecords R r)
    (fb : WindowRatchet.FrontierBound r (M.present x) (front t))
    (ok : ¬ Der R (fun _ => False))
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (cover : ∀ m, M.present x m → r.represented m)
    (src : Sourced (tape R x) (justified R) (calls x) (M.present x)
      (WindowRatchet.formedDone r) ((gs star).advances x) (vRead r V resolved) id)
    (veto : Sourced (tape R x) (justified R) (calls x) (M.present x)
      (WindowRatchet.formedDone r) ((gs star).advances x) (vRead r V resolved) Not)
    (dom : Conforms (gs star) x) (sel : M.selected x c)
    {rule : (A → Rat) → A} (issued : GeneralChoice.Uses rule (vRead r V resolved) c) :
    let F := Origin.fullHat r (Origin.simulate r rule (vRead r V resolved)) V resolved
    OpenGoal R x r gs read star ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    (∀ m, M.present x m → forecast R r c ≤ forecast R r m) ∧
    F = prior r resolved c ∧
    (∀ m, M.present x m → 0 ≤ F - prior r resolved m) ∧
    (∀ L', front t ≤ r.start + L' → ∀ m n, M.present x m → M.present x n →
      ((descent R r).better m n ↔ (descent R (WindowRatchet.withLength r L')).better m n)) := by
  have audit := ATI.FourScore.Fold.audit_of_three fold units
    (ATI.FourScore.Fold.noncollapse_of_response fold units resp)
  have good (m : A) (_ : M.present x m) : ATI.FourScore.Good (dataRows r m) :=
    FourChoice.good_table _ _ (FourChoice.amount_nn r resolved m)
  have done (m n : A) (hm : M.present x m) (hn : M.present x n) :
      WindowRatchet.formedDone r m n := ⟨cover m hm,cover n hn⟩
  obtain ⟨ordered,best⟩ := t19_prefix (tape R x) (justified R) (calls x) (accurate R x ok)
    (rows := dataRows r) (p := gs star) (x := x) (c := c) (done := WindowRatchet.formedDone r)
    fold units resp good src veto (fun m hm _ => done m c hm (dom c sel).1) dom sel
  have eq : (fun m => ATI.FourScore.weighted (dataRows r m)) = prior r resolved :=
    funext (table_mean r)
  rw [eq] at best
  have pref := physical_prefix R r h base (M.present x)
  have relates (m n : A) (hm : M.present x m) (hn : M.present x n) :
      (gs star).advances x m n ↔ forecast R r m < forecast R r n := by
    have cmp := ordered m n hm hn (done m n hm hn)
    rw [table_mean r,table_mean r] at cmp
    refine cmp.trans ((amount_order r pref hm hn).trans ?_)
    rw [eventReport_eq_gain r n,eventReport_eq_gain r m]
    unfold forecast
    grind only
  have f := Origin.calibrated r (Origin.simulate r rule (vRead r V resolved)) audit resolved issued
  refine ⟨⟨target_iff R x target,relates⟩,best,?_,f,?_,?_⟩
  · intro m hm
    exact Rat.not_lt.mp fun lt =>
      (dom c sel).2.2 ⟨m,hm,(relates m c hm best.1).mpr lt⟩
  · intro m hm
    have le := best.2 m hm
    rw [f]
    grind only
  · intro L' hL' m n hm hn
    have hl : front t ≤ r.start + r.length := by
      rw [h.endpoint]; exact WindowRatchet.front_le_ratchet front t
    exact invariant R r fb hm hn (L := r.length) (L' := L') hl hL'

#print axioms pair_gap
#print axioms justified_local
#print axioms certificate_local_iff
#print axioms row_visible
#print axioms possible_state
#print axioms stalled_never_finishes
#print axioms actual_adoption
#print axioms fixed_prior
#print axioms t19_final_open
end
end ATI.Reconstruction.HistoricalReversal.Process.OpenHistory
