import V3.PStarWindowOnly
import V3.T19Self
import ATI.Quantity

/-!
事实部分。以原工程的根实现、历史、量值接口为准。没有给任一候选手段赋予事实地位。
限于已给出的有限成功历史，尤其不从 ought 推出发生。Lean 核验版。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.ActualSpan
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open ATI.WindowOnly NormativeDirection
noncomputable section
variable {S G P E Act Out : Type} {M : PurposeStructure.Model S Act Out}
variable (R : RootReadout S G Nat P E)

abbrev Member := HistoricalClosure.Selected R.A R.stateAt R.horizon
def finish (p : Member R) := (R.context.resolved p).endpoint
def born (p : Member R) := R.context.generated p.val
def clock := ∀ i j, R.context.timeline.le i j ↔ i ≤ j
def lastRoot (p : Member R) := ∀ r : Member R, finish R r ≤ finish R p

/-- 不要求当前只有一个根。反思已接纳、内容身份成立且这次持有被历史域覆盖，
    可从原工程的完成见证得到星号的历史资格。 -/
theorem in_history (gs : G → AdvancePurpose M) (read : S → Out) (x : S) (star : G)
    (ad : AdoptedJoint R gs read x star)
    (token : Normative.Equivalent (Self.contentOf gs read x star) (Self.tokenDone R star))
    (covered : ∃ t, R.horizon t ∧ R.stateAt t = x) :
    HistoricalRoots.Eligible R.A R.stateAt R.horizon star ∧
    Normative.Equivalent (Self.tokenDone R star) (jointContent R) := by
  have poss := (Self.self_without_sole R gs read x star ad token covered).1
  obtain ⟨i,hi,atX⟩ := covered
  have root : R.A.root (R.stateAt i) star := by rw [atX]; exact ad.1
  exact ⟨⟨⟨i,hi,root⟩,poss⟩,fun y => (token y).symm.trans (ad.2 y)⟩

theorem done_iff (p : Member R) (time : clock R) (y : S) :
    Self.tokenDone R p.val y ↔ finish R p ≤ R.context.position y := by
  constructor
  · rintro ⟨i,hi,seen,hit⟩
    have h := (R.context.resolved p).first i ((R.context.birth_scope p.val i).mp hi) hit
    exact (time _ _).mp (R.context.timeline.trans h seen)
  · intro h
    exact ⟨finish R p,(R.context.birth_scope _ _).mpr (R.context.resolved p).after_generation,
      (time _ _).mpr h,(R.context.resolved p).target_at_end⟩

/-- 在时间对齐、能读取首次完成切口的历史中，原合取的达成等价
    恰好刻画“p 是最晚完成者之一”。它还没有说这个最晚日期是哪一天。 -/
theorem joint_iff_last (p : Member R) (time : clock R)
    (seen : ∃ y, R.context.position y = finish R p) :
    Normative.Equivalent (Self.tokenDone R p.val) (jointContent R) ↔ lastRoot R p := by
  constructor
  · intro eq r
    obtain ⟨y,hy⟩ := seen
    have hit := (done_iff R p time y).mpr (by rw [hy]; exact Nat.le_refl _)
    have le := (time _ _).mp ((historical_cut R y).mp ((eq y).mp hit) r)
    rw [hy] at le
    exact le
  · intro last y
    constructor
    · intro hit
      apply (historical_cut R y).mpr
      intro r
      exact (time _ _).mpr (Nat.le_trans (last r) ((done_iff R p time y).mp hit))
    · intro joint
      exact (done_iff R p time y).mpr ((time _ _).mp ((historical_cut R y).mp joint p))

/-- 只读取原联合窗口中在 p 生成后（含当时）的事件。早期旧根的其他事件不能重复算给 p。 -/
def fromBirth (p : Member R) (e : E) : Bool :=
  decide (born R p ≤ R.context.eventPosition e)

def spanAt (p : Member R) (T : Nat) (e : E) : Prop :=
  R.context.actualUniverseEvent e ∧ born R p ≤ R.context.eventPosition e ∧
    R.context.eventPosition e ≤ T

theorem events_iff (p : Member R) (time : clock R) (last : lastRoot R p) (e : E) :
    e ∈ R.events.events.filter (fromBirth R p) ↔ spanAt R p (finish R p) e := by
  rw [List.mem_filter,R.events.represents]
  constructor
  · rintro ⟨⟨actual,r,_,endR⟩,after⟩
    have start : born R p ≤ R.context.eventPosition e := by
      unfold fromBirth at after
      exact of_decide_eq_true after
    have lim : R.context.eventPosition e ≤ finish R r := (time _ _).mp endR
    exact ⟨actual,start,Nat.le_trans lim (last r)⟩
  · rintro ⟨actual,start,lim⟩
    exact ⟨⟨actual,p,(time _ _).mpr start,(time _ _).mpr lim⟩,decide_eq_true start⟩

/-- 事实事件集一致的精确判据。允许时间标签不同而中间没有可达事件。
    原模型在达到 p 的首次终点时有实在的端点事件，所以缩短一定漏事件。 -/
theorem same_events_iff (p : Member R) (time : clock R) (last : lastRoot R p) (T : Nat) :
    (∀ e, e ∈ R.events.events.filter (fromBirth R p) ↔ spanAt R p T e) ↔
      finish R p ≤ T ∧ ∀ e, R.context.actualUniverseEvent e →
        finish R p < R.context.eventPosition e → T < R.context.eventPosition e := by
  have gen : born R p ≤ finish R p := (time _ _).mp (R.context.resolved p).after_generation
  constructor
  · intro same
    constructor
    · let u := R.context.endpointEvent p
      have hu : R.context.eventPosition u = finish R p := R.context.endpoint_position p
      have inside : spanAt R p (finish R p) u :=
        ⟨R.context.endpoint_actual p,by rw [hu]; exact gen,Nat.le_of_eq hu⟩
      have h := ((same u).mp ((events_iff R p time last u).mpr inside)).2.2
      rw [hu] at h
      exact h
    · intro e he post
      apply Classical.byContradiction
      intro bad
      have h : spanAt R p T e := ⟨he,by omega,by omega⟩
      exact (Nat.not_le_of_gt post) (((events_iff R p time last e).mp ((same e).mpr h)).2.2)
  · rintro ⟨le,empty⟩ e
    rw [events_iff R p time last e]
    constructor
    · rintro ⟨he,g,u⟩
      exact ⟨he,g,Nat.le_trans u le⟩
    · rintro ⟨he,g,u⟩
      refine ⟨he,g,?_⟩
      exact Classical.byContradiction fun bad =>
        (Nat.not_le_of_gt (empty e he (by omega))) u

/-- 不增加独立达成事件，用所有历史前沿均已走过来刻画累积评价结束。
    只有要求这个评价和旧 token 在每个可读切口上同步时，才需要两端严格相等。 -/
theorem compatibility (p : Member R) (time : clock R)
    {initial T : Nat} {fronts : List Nat} (hist : History initial fronts T)
    (seenP : ∃ y, R.context.position y = finish R p)
    (seenT : ∃ y, R.context.position y = T) :
    Normative.Equivalent (Self.tokenDone R p.val)
        (fun y => Covers initial fronts (R.context.position y)) ↔ finish R p = T := by
  have done (y : S) : Covers initial fronts (R.context.position y) ↔ T ≤ R.context.position y := by
    rw [history_exact hist]
    exact covers_iff
  constructor
  · intro eq
    obtain ⟨a,ha⟩ := seenP
    obtain ⟨b,hb⟩ := seenT
    have h := (done a).mp ((eq a).mp ((done_iff R p time a).mpr (Nat.le_of_eq ha.symm)))
    have k := (done_iff R p time b).mp ((eq b).mpr ((done b).mpr (Nat.le_of_eq hb.symm)))
    rw [ha] at h
    rw [hb] at k
    exact Nat.le_antisymm k h
  · intro e y
    simpa only [done_iff R p time y, e] using (done y).symm

/-- 只保留生成时刻起的事件。即使没有辨认真实端点，这也保留了整个归零命题。
    证明仅使用旧工程已经给出的 p 的端点事件。 -/
def unpaid (p : Member R) (y : S) : Rat :=
  remaining R.weight
    (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) y)
    (R.events.events.filter (fromBirth R p))

theorem trimmed_zero (p : Member R) (time : clock R) (y : S) :
    rootRemaining R y = 0 ↔ unpaid R p y = 0 := by
  have pos : ∀ e ∈ R.events.events.filter (fromBirth R p), 0 < R.weight e :=
    fun e h => R.numericalPositive e (List.mem_filter.mp h).1
  unfold rootRemaining unpaid
  rw [remaining_zero_iff _ _ _ R.numericalPositive,remaining_zero_iff _ _ _ pos]
  constructor
  · exact fun all e h => all e (List.mem_filter.mp h).1
  · intro all e he
    by_cases h : born R p ≤ R.context.eventPosition e
    · exact all e (List.mem_filter.mpr ⟨he,decide_eq_true h⟩)
    let u := R.context.endpointEvent p
    have hu : R.context.eventPosition u = finish R p := R.context.endpoint_position p
    have gen : born R p ≤ finish R p := (time _ _).mp (R.context.resolved p).after_generation
    have hu' : born R p ≤ R.context.eventPosition u := by rw [hu]; exact gen
    have mem : u ∈ R.events.events := by
      apply (R.events.represents u).mpr
      exact ⟨R.context.endpoint_actual p,p,(time _ _).mpr hu',(time _ _).mpr (Nat.le_of_eq hu)⟩
    have seen := all u (List.mem_filter.mpr ⟨mem,decide_eq_true hu'⟩)
    have late : R.context.eventPosition u ≤ R.context.position y :=
      (time _ _).mp ((FiniteClosureContent.present_iff
        (HistoricalClosure.closureFrame R.context) y u).mp seen)
    apply (FiniteClosureContent.present_iff (HistoricalClosure.closureFrame R.context) y e).mpr
    exact (time _ _).mpr (show R.context.eventPosition e ≤ R.context.position y by omega)

theorem trimmed_obligation (p : Member R) (time : clock R) :
    R.N.ought R.x (fun y => unpaid R p y = 0) :=
  (Normative.ought_equivalent R.N R.x (fun y => rootRemaining R y = 0)
    (fun y => unpaid R p y = 0) (trimmed_zero R p time)).mp (root_norm R)

/-- 只在历史资格和首次达成已给出时读取 D10 成功项。
    outcome 来自 eligible 的真实达成证据，不由应当命题生成。 -/
def resolvedOutcome (p : Member R) : ATI.Quantity.Outcome := by
  classical
  exact if Facts.Possible R.A p.val then .succeeded else .failed

theorem accounting (p : Member R) (time : clock R) (last : lastRoot R p)
    (items : ATI.PaperI.FiniteMeasure.Enumeration (spanAt R p (finish R p))) :
    ATI.Quantity.Q R.carrier R.weight (resolvedOutcome R p)
        (R.events.events.filter (fromBirth R p)) =
      ATI.PaperI.FiniteMeasure.amount R.carrier R.weight items := by
  have ok : resolvedOutcome R p = .succeeded := by
    classical
    unfold resolvedOutcome
    exact ite_eq_left p.property.2
  rw [ok, ATI.Quantity.success_full_history]
  apply ATI.Magnitude.total_perm
  apply ATI.PaperI.FiniteMeasure.perm_of_same_occurrences
  · exact R.events.nodup.filter _
  · exact items.nodup
  · intro e
    exact (events_iff R p time last e).trans (items.represents e).symm

/-- 真实达成日与最后一次历史棘轮相等，恰好需要覆盖与端点来源。
    history 与时间同刻度。这是精确的剩余条件，并未把它说成新证明的物理规律。 -/
theorem endpoint_iff (p : Member R) {initial T : Nat} {fronts : List Nat}
    (history : History initial fronts T) :
    finish R p = T ↔ Exact initial fronts (finish R p) := by
  rw [history_exact history]
  exact exact_iff.symm

/-- 在端点来源另有依据时，得所求完整窗口上的事实量值。 -/
theorem factual_window (p : Member R) (time : clock R)
    (seen : ∃ y, R.context.position y = finish R p)
    (idJ : Normative.Equivalent (Self.tokenDone R p.val) (jointContent R))
    {initial T : Nat} {fronts : List Nat} (history : History initial fronts T)
    (covers : Covers initial fronts (finish R p))
    (source : Reached initial fronts (finish R p))
    (items : ATI.PaperI.FiniteMeasure.Enumeration (spanAt R p T)) :
    ATI.Quantity.Q R.carrier R.weight (resolvedOutcome R p)
        (R.events.events.filter (fromBirth R p)) =
      ATI.PaperI.FiniteMeasure.amount R.carrier R.weight items := by
  have eq := (endpoint_iff R p history).mpr ⟨covers,source⟩
  subst T
  exact accounting R p time ((joint_iff_last R p time seen).mp idJ) items

/-- 同一时标下，当前仍活跃的根的首次达成必须严格晚于当下。 -/
theorem held_before_end (p : Member R) (time : clock R)
    (laws : Lifecycle.Laws R.A R.context.timeline R.stateAt R.context.generated)
    (t : Nat) (held : R.A.root (R.stateAt t) p.val) : t < finish R p := by
  apply Classical.byContradiction
  intro bad
  have reached : R.context.timeline.le (R.context.resolved p).endpoint t :=
    (time _ _).mpr (show finish R p ≤ t by omega)
  have past := (Lifecycle.past_iff_endpoint_reached R.A.history R.context.timeline
    R.context.generated p.val (R.context.resolved p) t).mpr reached
  exact Lifecycle.resolved_purpose_is_not_current_root R.A R.context.timeline R.stateAt
    R.context.generated laws t p.val past held

/-- 若末次持有仍是活跃根，且旧历史界没有超过该时点，
    则至少有一个历史前沿要严格越过它。无需该记录在最后一轮仍被保留。 -/
theorem future_witness (p : Member R) (time : clock R)
    (laws : Lifecycle.Laws R.A R.context.timeline R.stateAt R.context.generated)
    (t : Nat) (held : R.A.root (R.stateAt t) p.val)
    {initial T : Nat} {fronts : List Nat} (history : History initial fronts T)
    (link : finish R p = T) (before : initial ≤ t) :
    ∃ j ∈ fronts, t < j := by
  have lt := held_before_end R p time laws t held
  rw [link,history_exact history] at lt
  exact lost_record before lt

#print axioms in_history
#print axioms joint_iff_last
#print axioms same_events_iff
#print axioms compatibility
#print axioms trimmed_obligation
#print axioms factual_window
#print axioms future_witness
end
end ATI.Reconstruction.HistoricalReversal.Process.ActualSpan
