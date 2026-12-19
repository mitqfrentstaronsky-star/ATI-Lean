import V3.T19ZeroFrontier
import V3.T19Governance

/-!
与 T19_Blend_Checked 中原 Governance、D7 和 Report 相接的条件证明。
无需 Blend.Test、评分函数、选中校准、候选非负性或最大化选择器。
须在同一调用上核实记录的来源。仅仅在事后能构造一份记录不能证明历史上实际使用过它。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.ZeroDecision
open ATI.PStarWindow
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer

noncomputable section
variable {A : Type}

/-- 本轮原量比较记录。some true 表示检出了差异，不带方向。
    some false 为相等。none 表示没有完成，绝不能按相等处理。 -/
structure Entry (A : Type) where
  gen : Nat
  atTime : Nat
  stop : Nat
  a : A
  b : A
  left : Rat
  right : Rat
  answer : Option Bool

def Compared (L : List (Entry A)) (a b : A) : Prop :=
  ∃ e ∈ L, e.answer ≠ none ∧ ((e.a = a ∧ e.b = b) ∨ (e.a = b ∧ e.b = a))

/-- 两层承诺分开。Audit 检查已完成项目的同轮算术。Effective 说明该次
    区分确实作用于支配发令的目的。后者未从“算过”或 D16(ii) 推出。 -/
structure Audit (w : Window A) (H : Nat) (L : List (Entry A)) : Prop where
  same : ∀ e ∈ L, e.answer ≠ none →
    e.gen = w.gen ∧ e.atTime = w.now ∧ e.stop = H
  replay : ∀ e ∈ L, e.answer ≠ none → Replay e.stop e.a e.b w.rows e.left e.right
  result : ∀ e ∈ L, e.answer ≠ none → e.answer = some (decide (e.left ≠ e.right))

def Effective (D : A → A → Prop) (L : List (Entry A)) : Prop :=
  ∀ e ∈ L, e.answer = some true → D e.a e.b ∨ D e.b e.a

/-- 一种可实现的发令端接口。只读已完成的比较记录，不查原量表或最优手段。 -/
def generated (L : List (Entry A)) (a b : A) : Prop :=
  ∃ e ∈ L, e.answer = some true ∧
    ((e.a = a ∧ e.b = b ∧ e.right < e.left) ∨
     (e.a = b ∧ e.b = a ∧ e.left < e.right))

theorem generated_effective {w : Window A} {H : Nat} {L : List (Entry A)}
    (audit : Audit w H L) : Effective (generated L) L := by
  intro e he yes
  have closed : e.answer ≠ none := by simp [yes]
  have ne : e.left ≠ e.right := by
    intro eq
    have bad := audit.result e he closed
    simp [yes,eq] at bad
  by_cases gt : e.right < e.left
  · exact .inl ⟨e,he,yes,.inl ⟨rfl,rfl,gt⟩⟩
  · have lt : e.left < e.right := by grind only
    exact .inr ⟨e,he,yes,.inr ⟨rfl,rfl,lt⟩⟩

/-- 已经做了本轮原量比较却没有严格判向，若实际区分不会被撤销，
    那么对任一覆盖前沿的窗口，都能反推出两项同量。 -/
theorem same_readout {w : Window A} {menu : A → Prop} {H K : Nat}
    {L : List (Entry A)} {D : A → A → Prop} {a b : A}
    (h : w.b menu ≤ H) (k : w.b menu ≤ K)
    (logOK : Audit w H L) (used : Effective D L) (ha : menu a) (hb : menu b)
    (done : Compared L a b) (ab : ¬ D a b) (ba : ¬ D b a) :
    w.q K a = w.q K b := by
  obtain ⟨e,he,closed,pair⟩ := done
  have run := logOK.replay e he closed
  rw [(logOK.same e he closed).2.2] at run
  have tie : e.left = e.right := by
    apply Classical.byContradiction
    intro ne
    have yes : e.answer = some true := by
      rw [logOK.result e he closed]
      simp [ne]
    have dir := used e he yes
    rcases pair with ⟨l,r⟩ | ⟨l,r⟩
    · rw [l,r] at dir
      exact dir.elim ab ba
    · rw [l,r] at dir
      exact dir.elim ba ab
  rcases pair with ⟨l,r⟩ | ⟨l,r⟩
  · rw [l,r] at run
    exact no_false_tie ha hb h k run tie
  · rw [l,r] at run
    exact (no_false_tie hb ha h k run tie).symm

/-- 精确定位选择层的承诺。在同一批已核验的记录上，Effective 等价于
    “原量不同必有某个严格方向”。它不规定方向，但确实含有不压平的要求。
    因而不能将 Effective 改名为“比较过”就当作上下游缺口已解决。 -/
theorem effective_iff {w : Window A} {menu : A → Prop} {H K : Nat}
    {L : List (Entry A)} {D : A → A → Prop}
    (h : w.b menu ≤ H) (k : w.b menu ≤ K) (logOK : Audit w H L)
    (inside : ∀ e ∈ L, e.answer ≠ none → menu e.a ∧ menu e.b) :
    Effective D L ↔
      ∀ a b, menu a → menu b → Compared L a b → w.q K a ≠ w.q K b → D a b ∨ D b a := by
  constructor
  · intro used a b ha hb pair ne
    apply Classical.byContradiction
    intro noneStrict
    exact ne (same_readout h k logOK used ha hb pair
      (fun d => noneStrict (.inl d)) (fun d => noneStrict (.inr d)))
  · intro dir e he yes
    have closed : e.answer ≠ none := by simp [yes]
    obtain ⟨ha,hb⟩ := inside e he closed
    apply dir e.a e.b ha hb ⟨e,he,closed,.inl ⟨rfl,rfl⟩⟩
    intro eq
    have run := logOK.replay e he closed
    rw [(logOK.same e he closed).2.2] at run
    have bal := (conserved run).trans
      (invariant_diff (w.quiet menu h ha hb) (w.quiet menu k ha hb))
    unfold Window.q at eq
    have tie : e.left = e.right := by grind only
    have ans := logOK.result e he closed
    simp [yes,tie] at ans

/-- 只读取方向无关的真实比较连通性。中间节点也必须仍然留存。 -/
inductive Joined (live : A → Prop) (L : List (Entry A)) : A → A → Prop where
  | stay (a : A) : Joined live L a a
  | step {a b c : A} : live a → live b → Compared L a b →
      Joined live L b c → Joined live L a c

theorem transmit {live : A → Prop} {L : List (Entry A)} {a b : A} {f : A → Rat}
    (edge : ∀ i j, live i → live j → Compared L i j → f i = f j)
    (p : Joined live L a b) : f a = f b := by
  induction p with
  | stay => rfl
  | step hi hj e _ ih => exact (edge _ _ hi hj e).trans ih

variable {S G I P E B X Act Out : Type} {M : PurposeStructure.Model S Act Out}
variable (R : RootReadout S G I P E) (calls : S → G → G → Prop)
    (x : S) (star : G) (r : PreviewRound S E B X Act)
    (gs : G → AdvancePurpose M) (read : S → Out)
    (w : Window Act) (H : Nat) (L : List (Entry Act))

/-- 两项独立的模型对齐要求。W 用绝对时标，r.start 在这里也取同一时标。
    若工程用相对下标，需先做保序坐标变换。Report 是原工程的正概率行计量接口。
    同一数值的 Report 证书本身不证明预测或发令的因果来源。 -/
structure Aligned : Prop where
  clock : w.now = r.start ∧ w.B (M.present x) = r.start + r.length
  source : ∀ m, M.present x m →
    Report r m (sumTo (w.B (M.present x)) m w.rows)

theorem as_report (sync : Aligned (M := M) x r w) {m : Act} (hm : M.present x m) :
    w.q (w.B (M.present x)) m = w.past + eventReport r m :=
  congrArg (fun z : Rat => w.past + z) ((report_iff r m _).mp (sync.source m hm))

theorem no_loss_on_record (sync : Aligned (M := M) x r w)
    (cover : w.b (M.present x) ≤ H)
    (audit : Audit w H L) (used : Effective ((gs star).advances x) L)
    {m n : Act} (hm : M.present x m) (hn : M.present x n)
    (done : Compared L m n)
    (mn : ¬ (gs star).advances x m n) (nm : ¬ (gs star).advances x n m) :
    eventReport r m = eventReport r n := by
  have e := same_readout cover (w.b_le_B (M.present x)) audit used hm hn done mn nm
  rw [as_report x r w sync hm,as_report x r w sync hn] at e
  grind only

/-- 仅在确实完成的比较上识别原严格关系。正向可靠性来自原项目的授权定理。 -/
theorem strict_on_record (ok : ¬ RootAuthority.Der R (fun _ => False))
    (u : Governance.Updated R calls x star r gs read)
    (sync : Aligned (M := M) x r w) (cover : w.b (M.present x) ≤ H)
    (audit : Audit w H L) (used : Effective ((gs star).advances x) L)
    {m n : Act} (hm : M.present x m) (hn : M.present x n)
    (done : Compared L m n) :
    (gs star).advances x m n ↔ eventReport r n < eventReport r m := by
  refine ⟨Governance.licensed_step R calls x star r gs read ok u hm hn,?_⟩
  intro lt
  apply Classical.byContradiction
  intro silent
  have rev : ¬ (gs star).advances x n m := by
    intro bad
    have k := Governance.licensed_step R calls x star r gs read ok u hn hm bad
    grind only
  have eq := no_loss_on_record x star r gs w H L sync cover audit used hm hn done silent rev
  grind only

/-- 强结论。只有要求任意两项的原严格序等价时，才在这里用全对覆盖。
    同一项不必自比。 -/
theorem full_order (ok : ¬ RootAuthority.Der R (fun _ => False))
    (u : Governance.Updated R calls x star r gs read)
    (sync : Aligned (M := M) x r w) (cover : w.b (M.present x) ≤ H)
    (audit : Audit w H L) (used : Effective ((gs star).advances x) L)
    (all : ∀ m n, M.present x m → M.present x n → m ≠ n → Compared L m n) :
    BoundEquivalenceGoal R r gs read x star := by
  apply (adopted_equivalence_iff R r gs read x star u.content.adopted).mpr
  intro m n hm hn
  by_cases same : m = n
  · subst n
    refine ⟨Governance.licensed_step R calls x star r gs read ok u hm hm,?_⟩
    intro bad
    exfalso
    grind only
  · exact strict_on_record R calls x star r gs read w H L ok u sync cover audit used
      hm hn (all m n hm hn same)

/-- 弱结论。对未被淘汰者，只需比较图连通。无需预设所有留存项同分。
    不要求输家之间全部比较，也没有用治理版 Conforms 的 settled 字段。 -/
theorem issued (ok : ¬ RootAuthority.Der R (fun _ => False))
    (u : Governance.Updated R calls x star r gs read)
    (sync : Aligned (M := M) x r w) (cover : w.b (M.present x) ≤ H)
    (audit : Audit w H L) (used : Effective ((gs star).advances x) L)
    (finite : ∃ xs : List Act, ∀ m, M.present x m → m ∈ xs)
    (connected : ∀ a b, Governance.Survivor (gs star) x a →
      Governance.Survivor (gs star) x b →
      Joined (Governance.Survivor (gs star) x) L a b)
    (dom : AdvanceDefinition.Conforms (gs star) x)
    {c : Act} (sel : M.selected x c) :
    GeneralChoice.Top r.represented (eventReport r) c ∧
    ∀ K, w.b (M.present x) ≤ K → GeneralChoice.Top (M.present x) (w.q K) c := by
  obtain ⟨xs,domain⟩ := finite
  have hc : Governance.Survivor (gs star) x c := ⟨(dom _ sel).1,(dom _ sel).2.2⟩
  have step : ∀ a b, Governance.Survivor (gs star) x a →
      Governance.Survivor (gs star) x b → Compared L a b → eventReport r a = eventReport r b := by
    intro a b ha hb e
    exact no_loss_on_record x star r gs w H L sync cover audit used ha.1 hb.1 e
      (fun d => hb.2 ⟨a,ha.1,d⟩) (fun d => ha.2 ⟨b,hb.1,d⟩)
  have bound (m : Act) (hm : M.present x m) : eventReport r m ≤ eventReport r c := by
    obtain ⟨a,ha,le⟩ :=
      Governance.reach_survivor R calls x star r gs read ok u xs m hm
        (fun i hi _ => domain i hi)
    have eq := transmit step (connected a c ha hc)
    rw [eq] at le
    exact le
  refine ⟨⟨(u.menu c).mp hc.1,fun m hm => bound m ((u.menu m).mpr hm)⟩,?_⟩
  intro K hk
  refine ⟨hc.1,?_⟩
  intro m hm
  have eq := w.windowDiff (M.present x) hk (w.b_le_B (M.present x)) hm hc.1
  rw [as_report x r w sync hm,as_report x r w sync hc.1] at eq
  have le := bound m hm
  grind only

/-- 全量估计的校准是独立的下游接口。此处只搬运同窗结果，不预设 J3。 -/
theorem calibrated_gap {K : Nat} {c : Act} {e : Rat}
    (top : GeneralChoice.Top (M.present x) (w.q K) c) (sat : e = w.q K c) :
    e - w.q K c = 0 ∧ ∀ m, M.present x m → 0 ≤ e - w.q K m := by
  constructor
  · grind only
  · intro m hm
    have k := top.2 m hm
    grind only

end
end ATI.Reconstruction.HistoricalReversal.Process.ZeroDecision
