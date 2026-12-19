import T19OpenHistory
import T19CertificateLocal

/-!
实际历史上的事后入选与当场可用的比较依据。
时标沿用原仓 Lifecycle.Timeline，不要求知道任一根的首次达成日。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.OpenHistory
open ForwardDefinition AdvanceDefinition EquivalenceAttempt LocalDecision
open NoTruncation NormativeDirection
noncomputable section
variable {S G I P E A O : Type} {M : PurposeStructure.Model S A O}
variable (R : OpenRoot S G I P E)
local notation "K" => R.context
local notation "L" => R.context.timeline

/-- 与旧 Self.tokenDone 相同的语义，不读取 stage 和 finish。 -/
def hitBy (p : G) (y : S) : Prop :=
  ∃ i, R.A.afterGeneration p i ∧ R.context.timeline.le i (R.context.position y) ∧
    R.A.history.actual i = R.A.history.target p

/-- 若 p 曾是范围内的根，一致性下，要求每个联合满足态都见证 p 的实际实现，
    恰好等价于 p 终会在实际历史中实现。不可无代价地加回这一半身份。 -/
theorem hit_cost (ok : ¬ Der R (fun _ => False)) {p : G}
    (held : Lifecycle.RootsOn R.A R.stateAt R.horizon p) :
    (∀ y, joint R y → hitBy R p y) ↔ Facts.Possible R.A p := by
  constructor
  · intro link
    obtain ⟨y,_,zero⟩ := possible_state R ok
    obtain ⟨i,gen,_,hit⟩ := link y ((joint_iff R y).mpr zero)
    exact ⟨i,gen,hit⟩
  · intro possible y done
    obtain ⟨i,⟨_,inside⟩,before,hit⟩ := done p ⟨held,possible⟩
    exact ⟨i,(R.context.birth_scope p i).mpr inside.1,before,hit⟩

theorem target_hit_cost (ok : ¬ Der R (fun _ => False))
    {x : S} {gs : G → AdvancePurpose M} {read : S → O} {p : G}
    {J : ContentReflection.Reflection S G} (matchGoal : TargetMatch R x gs read p J)
    (held : Lifecycle.RootsOn R.A R.stateAt R.horizon p) :
    (∀ y, (gs p).purpose.target (read y) → hitBy R p y) ↔ Facts.Possible R.A p := by
  have eq (y : S) := (target_iff R x matchGoal y).trans (joint_iff R y).symm
  rw [← hit_cost R ok held]
  exact ⟨fun f y h => f y ((eq y).mpr h),fun f y h => f y ((eq y).mp h)⟩

/-- 不使用最后根、未来新增根或全局终点。一个仍活跃的合资格根就覆盖自生成以来的前缀。 -/
theorem active_scope {p : G} {t : I}
    (life : Lifecycle.Laws R.A L R.stateAt R.context.generated)
    (inScope : R.horizon t) (held : R.A.root (R.stateAt t) p)
    (possible : Facts.Possible R.A p) (e : E)
    (lo : R.context.timeline.le (R.context.generated p) (R.context.eventPosition e))
    (hi : R.context.timeline.le (R.context.eventPosition e) t) :
    e ∈ R.events.events ↔ R.context.actualUniverseEvent e := by
  let r : HistoricalClosure.Selected R.A R.stateAt R.horizon :=
    ⟨p,⟨t,inScope,held⟩,possible⟩
  have win := Lifecycle.operative_within_resolution_window R.A L R.stateAt R.context.generated
    life t p (Facts.root_is_operative R.A _ _ held) (R.context.resolved r)
  rw [R.events.represents]
  exact ⟨And.left,fun act => ⟨act,r,lo,R.context.timeline.trans hi win.2⟩⟩

/-- 可在当下核对的充分条件。根已出现、已经命中过，且在事件发生前还没有命中。
    与 active_scope 不同，所有时间见证都可位于今天或更早。 -/
structure PastWitness (now : I) (p : G) (e : E) : Prop where
  actual : R.context.actualUniverseEvent e
  held : ∃ i, R.context.timeline.le i now ∧ R.horizon i ∧ R.A.root (R.stateAt i) p
  reached : ∃ i, R.A.afterGeneration p i ∧ R.context.timeline.le i now ∧
      R.A.history.actual i = R.A.history.target p
  afterBirth : R.context.timeline.le (R.context.generated p) (R.context.eventPosition e)
  beforeFirst : ∀ i, R.A.afterGeneration p i → R.context.timeline.le i now →
    R.A.history.actual i = R.A.history.target p → R.context.timeline.le (R.context.eventPosition e) i

theorem past_member {now : I} {p : G} {e : E} (h : PastWitness R now p e) :
    e ∈ R.events.events ∧ R.context.timeline.le (R.context.eventPosition e) now := by
  obtain ⟨j,_,scope,root⟩ := h.held
  obtain ⟨i,born,early,hit⟩ := h.reached
  let r : HistoricalClosure.Selected R.A R.stateAt R.horizon :=
    ⟨p,⟨j,scope,root⟩,i,born,hit⟩
  let first := R.context.resolved r
  have known := R.context.timeline.trans (first.first i ((R.context.birth_scope p i).mp born) hit) early
  have inside := h.beforeFirst first.endpoint
    ((R.context.birth_scope p first.endpoint).mpr first.after_generation) known first.target_at_end
  exact ⟨(R.events.represents e).mpr ⟨h.actual,r,h.afterBirth,inside⟩,R.context.timeline.trans inside known⟩

theorem past_moving {x a : S} {p : G} {e : E}
    (h : PastWitness R (R.context.position x) p e)
    (before : seen R x a) (absent : ¬ R.context.timeline.le (R.context.eventPosition e) (R.context.position a)) :
    Moving (tape R x) := by
  obtain ⟨he,hx⟩ := past_member R h
  have here : occurs R x e = true :=
    (FiniteClosureContent.present_iff (HistoricalClosure.closureFrame K) x e).mpr hx
  have mem : e ∈ (tape R x).events := List.mem_filter.mpr ⟨he,here⟩
  have sx : (tape R x).seen x := R.context.timeline.refl _
  refine ⟨x,a,sx,before,(order_iff (tape R x) (a := x) (b := a) sx before).mp ?_⟩
  constructor
  · exact fun f _ => monotone_seen R before f
  · intro bad
    exact absent ((FiniteClosureContent.present_iff (HistoricalClosure.closureFrame K) a e).mp
      (bad e mem here))

variable {E' : Type}
/-- 双向桥接。两张资料各自只需一个可区分的过去增量。可用 past_moving 给出左边。
    两边可以包含不同的事件，甚至使用不同的事件类型。 -/
theorem source_local_iff (x : S) (ok : ¬ Der R (fun _ => False))
    (T : Tape S G E') (calls : G → G → Prop)
    (roots : ∀ p, R.A.root x p ↔ T.root p)
    (ops : ∀ p, R.A.operative x p ↔ T.operative p)
    (oldStep : Moving (tape R x)) (localStep : Moving T)
    (menu : A → Prop) (done rel : A → A → Prop) (v : A → Rat) (tag : Prop → Prop) :
    Sourced (tape R x) (justified R) calls menu done rel v tag ↔
    Sourced T (plain T) calls menu done rel v tag := by
  constructor
  · intro src
    apply sources_transfer (tape R x) calls T (fun p => (roots p).mp) (fun p => (ops p).mp)
      localStep
    intro m n hm hn hd j
    obtain ⟨p,c⟩ := src m n hm hn hd j
    exact ⟨p,(certificate_local_iff R x ok calls tag p _ _).mp c⟩
  · intro src m n hm hn hd j
    have h := sources_transfer T calls (tape R x)
      (fun p => (roots p).mpr) (fun p => (ops p).mpr) oldStep src
    obtain ⟨p,c⟩ := h m n hm hn hd j
    exact ⟨p,(certificate_local_iff R x ok calls tag p _ _).mpr c⟩

#print axioms hit_cost
#print axioms target_hit_cost
#print axioms active_scope
#print axioms past_member
#print axioms past_moving
#print axioms source_local_iff
end
end ATI.Reconstruction.HistoricalReversal.Process.OpenHistory
