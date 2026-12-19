import V3.T19Merged

/-!
# 审计读数器与规范排序的桥接（证明清单 L1/L2、L5、L6）

本文件只新增定理，不修改任何已有定义。

* L1/L2：任一通过 Audit 的读数器 V，对每个在场手段读出的数值都等于 prior。
  因而由规范许可得到的排序，与主体自己用 V 读整张表得到的排序完全一致。
  这说明 Meter 字段与 Step.post 内置的线性求值，在 Audit 之下不再是额外内容。
  它没有删除这两处定义，只证明它们在 Audit 下是冗余的。
* L5：预计余量里的事实项对所有手段相同。把它换成任意公共常数 e，最优性不变。
* L6：若完成状态上每个根目的都可能实现，原推导系统一致。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.AuditBridge
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied
noncomputable section

variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (r : PreviewRound S E B X A)

/-- 主体用读数器 V 读手段 a 的整张 D10 预测表。 -/
def vRead (V : ATI.FourScore.Reader) (status : Flags E A) (a : A) : Rat :=
  V.run (ATI.FourScore.profile (Joint.table (records r a) (d10 r status a)))

/-- L2 的核心：Audit 下 V 的读数就是 prior。没有用 Meter 的任何字段。 -/
theorem vRead_eq_prior {V : ATI.FourScore.Reader}
    (h : ATI.FourScore.Origin.Audit V) (status : Flags E A) (a : A) :
    vRead r V status a = prior r status a := by
  unfold vRead
  rw [ATI.FourScore.unique_value (ATI.FourScore.Origin.direct_four h) _
      (FourChoice.good_table _ _ (FourChoice.amount_nn r status a)),
    FourChoice.table_prior]

/-- 共同前缀下，V 的严格比较与事件推进量的严格比较等价。 -/
theorem vRead_order {V : ATI.FourScore.Reader}
    (h : ATI.FourScore.Origin.Audit V) {menu : A → Prop} {b : Rat}
    (base : Prefix r menu b) {a c : A} (ha : menu a) (hc : menu c) :
    vRead r V resolved c < vRead r V resolved a ↔ eventReport r c < eventReport r a := by
  rw [vRead_eq_prior r h, vRead_eq_prior r h]
  exact amount_order r base ha hc

/-- L1：规范许可的判断，用主体自己的审计读数器重述。
    s = true 当且仅当 V 读出 a 严格高于 b。 -/
theorem truthful_audit (R : RootReadout S G I P E) (calls : S → G → G → Prop) (x : S)
    {V : ATI.FourScore.Reader} (h : ATI.FourScore.Origin.Audit V)
    {menu : A → Prop} {b0 : Rat} (base : Prefix r menu b0)
    (ok : ¬ RootAuthority.Der R (fun _ => False)) {a b : A} {s : Bool}
    (ha : menu a) (hb : menu b)
    (valid : Valid R calls x r ⟨a,b,s⟩) :
    (s = true ↔ vRead r V resolved b < vRead r V resolved a) := by
  rw [vRead_order r h base ha hb]
  exact truthful R calls x r ok valid

/-- 合并定理的推论：选中项在主体自己的审计读数器下也是最大。 -/
theorem merged_top_audit (R : RootReadout S G I P E) (calls : S → G → G → Prop)
    (x : S) (gs : G → AdvancePurpose M) (read : S → O) (star : G)
    {L : Journal A} {c : A} {pastQ : B → Rat}
    (up : Self.Updated R gs read x star)
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (binds : Practical R calls x r L ((gs star).advances x))
    (done : Examined R calls x r L (M.present x) c)
    (dom : AdvanceDefinition.Conforms (gs star) x) (sel : M.selected x c)
    (base : Origin.SamePast r (M.present x) pastQ)
    {Gc : (A → Rat) → A} {v : A → Rat} (exec : Origin.Production r Gc v)
    (call : GeneralChoice.Uses Gc v c)
    {V : ATI.FourScore.Reader} (h : ATI.FourScore.Origin.Audit V) :
    GeneralChoice.Top (M.present x) (vRead r V resolved) c ∧
    Origin.fullHat r exec V resolved = vRead r V resolved c := by
  obtain ⟨_,top,eq,_⟩ := Origin.merged_t19 r R calls x gs read star up ok binds done
    dom sel base exec call h
  have fn : vRead r V resolved = prior r resolved := funext (vRead_eq_prior r h resolved)
  rw [fn]
  exact ⟨top, eq⟩

/-- L5：预计余量 = 公共常数 − 事件推进量。常数不依赖手段。 -/
theorem forecast_common (R : RootReadout S G I P E) :
    ∃ K : Rat, ∀ m, forecastRemaining R r m = K - eventReport r m := by
  refine ⟨estimate r.meter (rootRemaining R) (push r.background r.base), ?_⟩
  intro m
  unfold forecastRemaining balanceAt
  rw [eventReport_eq_gain]

/-- L5：把公共项换成任意 e（例如主体对全量的任一估计），最小余量与最大推进量等价。
    因而 t 时不可知的事实余量不参与任何比较。 -/
theorem any_common_estimate (e : Rat) (menu : A → Prop) (c : A) :
    GeneralChoice.Top menu (eventReport r) c ↔
      (menu c ∧ ∀ m, menu m → e - eventReport r c ≤ e - eventReport r m) := by
  constructor
  · rintro ⟨hc,t⟩
    exact ⟨hc, fun m hm => by have := t m hm; grind only⟩
  · rintro ⟨hc,t⟩
    exact ⟨hc, fun m hm => by have := t m hm; grind only⟩

/-- L6：完成状态上每个根目的都可能实现时，原推导系统一致。
    联合内容在完成状态上按定义成立，所以只需这一条根合规。 -/
theorem consistent_of_final (R : RootReadout S G I P E)
    (roots : ∀ p, R.A.root (R.stage R.finish) p → Facts.Possible R.A p) :
    ¬ RootAuthority.Der R (fun _ => False) :=
  (RootAuthority.consistency R).mpr
    ⟨R.stage R.finish, roots, (Identity.full R _).mpr rfl⟩

/-! ## L1：不含逐行累加的判断演算

原 `Step` 用 openQuery、post、finish 逐行累加 p·x。这里换成一步：
`.ask m` 直接变为主体用 V 读整张表得到的数。起点规则与原 `License` 相同，
仍然只比较实际历史上的两个切口。下面的可靠性与 D7 选择定理不假设 V 满足任何条件；
Audit 只在最后把 V 的读数认定为 prior 时使用。 -/

section Calculus
variable (R : RootReadout S G I P E) (calls : S → G → G → Prop) (x : S)
variable (V : ATI.FourScore.Reader)

inductive AStep : Self.Form A → Self.Form A → Prop where
  | read (m : A) : AStep (.ask m) (.num (vRead r V resolved m))

def aAmount : Self.Form A → Rat
  | .ask m => vRead r V resolved m
  | .calc _ b => b
  | .num a => a

theorem astep_conserved {u v : Self.Form A} (s : AStep r V u v) :
    aAmount r V u = aAmount r V v := by
  cases s with
  | read m => rfl

/-- 起点规则的语义，直接由事实段读数与余量平衡得到，不经过原 `Step` 或 `Meter`。 -/
theorem start_order (ok : ¬ RootAuthority.Der R (fun _ => False)) (o a b : S) (z w k t : Rat)
    (lp : RootAuthority.Der R (Identity.insert R o a z))
    (rp : RootAuthority.Der R (Identity.insert R o b w)) (hk : 0 < k) :
    historicalBetter R a b ↔ k*w+t < k*z+t := by
  have z' := (RootAuthority.segment R ok o a z).mp lp
  have w' := (RootAuthority.segment R ok o b w).mp rp
  have az := Identity.balance R o a
  have bw := Identity.balance R o b
  rw [factual_advance]
  constructor
  · intro lt
    have : w < z := by grind only
    have := Rat.mul_lt_mul_of_pos_left this hk
    grind only
  · intro lt
    have h1 : k*w < k*z := by grind only
    have : w < z := (Rat.mul_lt_mul_left hk).mp h1
    grind only

inductive LicenseA : G → Self.Form A → Self.Form A → Prop where
  | start {p} (root : R.A.root x p) (o a b : S) (z w k t : Rat)
      (leftProof : RootAuthority.Der R (Identity.insert R o a z))
      (rightProof : RootAuthority.Der R (Identity.insert R o b w))
      (scale : 0 < k) (better : historicalBetter R a b) :
      LicenseA p (.num (k*z+t)) (.num (k*w+t))
  | delegate {p q u v} : R.A.operative x p → calls x p q →
      LicenseA q u v → LicenseA p u v
  | left {p u u' v} : AStep r V u u' → LicenseA p u' v → LicenseA p u v
  | right {p u v v'} : AStep r V v v' → LicenseA p u v' → LicenseA p u v

inductive RefusalA : G → Self.Form A → Self.Form A → Prop where
  | start {p} (root : R.A.root x p) (o a b : S) (z w k t : Rat)
      (leftProof : RootAuthority.Der R (Identity.insert R o a z))
      (rightProof : RootAuthority.Der R (Identity.insert R o b w))
      (scale : 0 < k) (better : ¬ historicalBetter R a b) :
      RefusalA p (.num (k*z+t)) (.num (k*w+t))
  | delegate {p q u v} : R.A.operative x p → calls x p q →
      RefusalA q u v → RefusalA p u v
  | left {p u u' v} : AStep r V u u' → RefusalA p u' v → RefusalA p u v
  | right {p u v v'} : AStep r V v v' → RefusalA p u v' → RefusalA p u v

/-- 可靠性。起点借用原 `License.start` 的事实比较，其余步骤只是读数守恒。 -/
theorem soundA (ok : ¬ RootAuthority.Der R (fun _ => False)) {p u v}
    (l : LicenseA r R calls x V p u v) : aAmount r V v < aAmount r V u := by
  induction l with
  | start root o a b z w k t lp rp hk better =>
    exact (start_order R ok o a b z w k t lp rp hk).mp better
  | delegate _ _ _ ih => exact ih
  | left s _ ih => rw [astep_conserved r V s]; exact ih
  | right s _ ih => rw [astep_conserved r V s]; exact ih

theorem soundA_no (ok : ¬ RootAuthority.Der R (fun _ => False)) {p u v}
    (l : RefusalA r R calls x V p u v) : ¬ aAmount r V v < aAmount r V u := by
  induction l with
  | start root o a b z w k t lp rp hk better =>
    exact fun lt => better ((start_order R ok o a b z w k t lp rp hk).mpr lt)
  | delegate _ _ _ ih => exact ih
  | left s _ ih => rw [astep_conserved r V s]; exact ih
  | right s _ ih => rw [astep_conserved r V s]; exact ih

def ValidA (f : Finding A) : Prop :=
  if f.yes then ∃ g, LicenseA r R calls x V g (.ask f.challenger) (.ask f.incumbent)
  else ∃ g, RefusalA r R calls x V g (.ask f.challenger) (.ask f.incumbent)

/-- 有效判断与 V 读数的严格比较一致。没有使用 Audit。 -/
theorem truthfulA (ok : ¬ RootAuthority.Der R (fun _ => False)) {a b : A} {s : Bool}
    (h : ValidA r R calls x V ⟨a,b,s⟩) :
    (s = true ↔ vRead r V resolved b < vRead r V resolved a) := by
  cases s with
  | true =>
    obtain ⟨g,l⟩ := (show ∃ g, LicenseA r R calls x V g (.ask a) (.ask b) from h)
    exact iff_of_true rfl (soundA r R calls x V ok l)
  | false =>
    obtain ⟨g,l⟩ := (show ∃ g, RefusalA r R calls x V g (.ask a) (.ask b) from h)
    exact iff_of_false (by decide) (soundA_no r R calls x V ok l)

def PracticalA (L : Journal A) (D : A → A → Prop) :=
  ∀ f ∈ L, ValidA r R calls x V f → (D f.challenger f.incumbent ↔ f.yes = true)

def ExaminedA (L : Journal A) (menu : A → Prop) (c : A) :=
  ∀ m, menu m → m ≠ c → ∃ s : Bool, (⟨m,c,s⟩ : Finding A) ∈ L ∧ ValidA r R calls x V ⟨m,c,s⟩

/-- D7 选择：c 在 V 的读数下不被严格超过。没有使用 Audit、Meter 或 Step.post。 -/
theorem gain_max_A {L : Journal A} {p : AdvancePurpose M} {c : A}
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (binds : PracticalA r R calls x V L (p.advances x))
    (answered : ExaminedA r R calls x V L (M.present x) c)
    (dom : AdvanceDefinition.Conforms p x) (sel : M.selected x c) :
    GeneralChoice.Top (M.present x) (vRead r V resolved) c := by
  have permit := dom c sel
  refine ⟨permit.1,?_⟩
  intro m hm
  by_cases e : m = c
  · rw [e]; exact Rat.le_refl
  obtain ⟨s,mem,valid⟩ := answered m hm e
  have no : ¬ vRead r V resolved c < vRead r V resolved m := by
    intro lt
    have yes : s = true := (truthfulA r R calls x V ok valid).mpr lt
    have adv : p.advances x m c := (binds _ mem valid).mpr yes
    exact permit.2.2 ⟨m,hm,adv⟩
  grind only

/-- 单一来源版本的合并结论。期望只经由 Audit 进入，共同前缀不再需要。 -/
theorem merged_single_source {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    {L : Journal A} {c : A}
    (up : Self.Updated R gs read x star)
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (binds : PracticalA r R calls x V L ((gs star).advances x))
    (done : ExaminedA r R calls x V L (M.present x) c)
    (dom : AdvanceDefinition.Conforms (gs star) x) (sel : M.selected x c)
    {Gc : (A → Rat) → A} {v : A → Rat} (exec : Origin.Production r Gc v)
    (call : GeneralChoice.Uses Gc v c)
    (h : ATI.FourScore.Origin.Audit V) :
    R.N.ought R.x (Self.tokenDone R star) ∧
    GeneralChoice.Top (M.present x) (vRead r V resolved) c ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    Origin.fullHat r exec V resolved = prior r resolved c ∧
    (∀ m, M.present x m → 0 ≤ Origin.fullHat r exec V resolved - prior r resolved m) := by
  have topV := gain_max_A r R calls x V ok binds done dom sel
  have fn : vRead r V resolved = prior r resolved := funext (vRead_eq_prior r h resolved)
  have topP : GeneralChoice.Top (M.present x) (prior r resolved) c := fn ▸ topV
  have eq := Origin.calibrated r exec h resolved call
  refine ⟨(Self.self_application R gs read x star up).2.2.2.1,topV,topP,eq,?_⟩
  intro m hm
  have le := topP.2 m hm
  rw [eq]
  grind only

/-! ## 非空真检查：每一对手段都有一个正确的有效判断

只要实际历史上有一个尚未完成的切口（`OpenCut`），并且有根目的，就能为任意两项手段
构造与 V 读数一致的许可或拒绝。所以 `ExaminedA`、`PracticalA` 可以同时满足，
上面的选择定理不是空真。 -/

private theorem fit {z w vA vB : Rat} (hzw : w < z) (hv : vB < vA) :
    ∃ k t : Rat, 0 < k ∧ k*z+t = vA ∧ k*w+t = vB := by
  have hd : z - w ≠ 0 := by grind only
  let k := (vA - vB) / (z - w)
  have kd : k * (z - w) = vA - vB := Rat.div_mul_cancel hd
  have kpos : 0 < k := by
    show 0 < (vA - vB) * (z - w)⁻¹
    exact Rat.mul_pos (by grind only) (Rat.inv_pos.mpr (by grind only))
  refine ⟨k, vA - k*z, kpos, by grind only, ?_⟩
  have : k*w = k*z - (vA - vB) := by rw [← kd]; grind
  grind only

theorem licenseA_complete (ok : ¬ RootAuthority.Der R (fun _ => False))
    {p : G} (root : R.A.root x p) (op : OpenCut R) (a b : A)
    (lt : vRead r V resolved b < vRead r V resolved a) :
    LicenseA r R calls x V p (.ask a) (.ask b) := by
  obtain ⟨f,h,better⟩ := anchor R op
  have lp := (RootAuthority.segment R ok f f _).mpr rfl
  have rp := (RootAuthority.segment R ok f h _).mpr rfl
  have ord := (start_order R ok f f h _ _ 1 0 lp rp (by decide +kernel)).mp better
  obtain ⟨k,t,hk,e1,e2⟩ := fit (z := rootAccumulated R f - rootAccumulated R f)
    (w := rootAccumulated R h - rootAccumulated R f) (by grind only) lt
  have L := LicenseA.start (r := r) (calls := calls) (V := V) root f f h _ _ k t lp rp hk better
  rw [e1,e2] at L
  exact .left (.read a) (.right (.read b) L)

theorem refusalA_complete (ok : ¬ RootAuthority.Der R (fun _ => False))
    {p : G} (root : R.A.root x p) (op : OpenCut R) (a b : A)
    (le : vRead r V resolved a ≤ vRead r V resolved b) :
    RefusalA r R calls x V p (.ask a) (.ask b) := by
  obtain ⟨f,h,better⟩ := anchor R op
  by_cases eq : vRead r V resolved a = vRead r V resolved b
  · have lp := (RootAuthority.segment R ok f f _).mpr rfl
    have notb : ¬ historicalBetter R f f := by
      rw [factual_advance]; grind only
    have L := RefusalA.start (r := r) (calls := calls) (V := V) root f f f _ _ 1
      (vRead r V resolved a - (1 * (rootAccumulated R f - rootAccumulated R f)))
      lp lp (by decide +kernel) notb
    have e1 : 1 * (rootAccumulated R f - rootAccumulated R f) +
        (vRead r V resolved a - 1 * (rootAccumulated R f - rootAccumulated R f)) =
        vRead r V resolved a := by grind only
    rw [e1] at L
    have key : ∀ u, vRead r V resolved a = u →
        RefusalA r R calls x V p (.num (vRead r V resolved a)) (.num u) :=
      fun u hu => hu ▸ L
    exact .left (.read a) (.right (.read b) (key _ eq))
  · have lt : vRead r V resolved a < vRead r V resolved b := by grind only
    have lp := (RootAuthority.segment R ok f h _).mpr rfl
    have rp := (RootAuthority.segment R ok f f _).mpr rfl
    have fb := (start_order R ok f f h _ _ 1 0 rp lp (by decide +kernel)).mp better
    have notb : ¬ historicalBetter R h f := by
      rw [factual_advance]; rw [factual_advance] at better; grind only
    obtain ⟨k,t,hk,e1,e2⟩ := fit (z := rootAccumulated R f - rootAccumulated R f)
      (w := rootAccumulated R h - rootAccumulated R f) (by grind only) lt
    have L := RefusalA.start (r := r) (calls := calls) (V := V) root f h f _ _ k t lp rp hk notb
    rw [e2,e1] at L
    exact .left (.read a) (.right (.read b) L)

/-- 对任意两项手段，与 V 读数一致的那个判断总是有效的。 -/
theorem validA_complete (ok : ¬ RootAuthority.Der R (fun _ => False))
    {p : G} (root : R.A.root x p) (op : OpenCut R) (a b : A) :
    ValidA r R calls x V
      ⟨a, b, decide (vRead r V resolved b < vRead r V resolved a)⟩ := by
  by_cases lt : vRead r V resolved b < vRead r V resolved a
  · simp only [ValidA, lt, decide_true, ite_true]
    exact ⟨p, licenseA_complete r R calls x V ok root op a b lt⟩
  · simp only [ValidA, lt, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨p, refusalA_complete r R calls x V ok root op a b (by grind only)⟩

/-- 前提可以同时满足：对任一有限菜单，把每项与 c 的正确判断记入日志，
    推进关系取 V 的严格序，则 `ExaminedA` 与 `PracticalA` 都成立。 -/
def fullJournal (menu : List A) (c : A) : Journal A :=
  menu.map fun m => ⟨m, c, decide (vRead r V resolved c < vRead r V resolved m)⟩

theorem premises_satisfiable (ok : ¬ RootAuthority.Der R (fun _ => False))
    {p : G} (root : R.A.root x p) (op : OpenCut R) (menu : List A) (c : A) :
    ExaminedA r R calls x V (fullJournal r V menu c) (· ∈ menu) c ∧
    PracticalA r R calls x V (fullJournal r V menu c)
      (fun a b => vRead r V resolved b < vRead r V resolved a) := by
  constructor
  · intro m hm _
    exact ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, validA_complete r R calls x V ok root op m c⟩
  · intro f _ valid
    exact (truthfulA r R calls x V ok valid).symm

end Calculus


/-! ## L4：只用决策时点及以前的切口作刻度

`Seen y` 表示切口 y 不晚于当前状态 x。起点规则只允许已经发生的切口，
因此 t 时一个判断是否有效，只取决于 t 以前的事实。完备性只需要一个条件：
在 x 以前已经有一段正的实际推进（`Progressed`）。 -/

section Past
variable (R : RootReadout S G I P E) (calls : S → G → G → Prop) (x : S)
variable (V : ATI.FourScore.Reader)

def Seen (y : S) : Prop := R.context.timeline.le (R.context.position y) (R.context.position x)

/-- 当前状态 x 已经比某个更早的切口 h 推进得更多。 -/
def Progressed : Prop := ∃ h, Seen R x h ∧ historicalBetter R x h

/-- `Progressed` 的来源：只要在某个不晚于 x 的切口 h 之后、x 之前，联合闭包里
    至少有一个事件已经出现，就有两个不同的过去刻度。无论这个事件来自更早的根目的的
    窗口，还是来自完成这次比较的计算本身（D24b），都适用。 -/
def EventSince : Prop :=
  ∃ h, Seen R x h ∧ ∃ e : {e // e ∈ R.events.events}, factor R e x ∧ ¬ factor R e h

theorem progressed_of_event (ev : EventSince R x) : Progressed R x := by
  obtain ⟨h,sh,e,ex,eh⟩ := ev
  exact ⟨h, sh, included R h x sh, fun inc => eh (inc e ex)⟩

/-- 反过来也成立：`Progressed` 恰好就是"有一个闭包事件在 x 之前、某个过去切口之后出现"。 -/
theorem progressed_iff_event : Progressed R x ↔ EventSince R x := by
  constructor
  · rintro ⟨h,sh,_,notinc⟩
    refine ⟨h,sh,?_⟩
    apply Classical.byContradiction
    intro no
    apply notinc
    intro e ex
    apply Classical.byContradiction
    intro eh
    exact no ⟨e,ex,eh⟩
  · exact progressed_of_event R x

inductive LicenseP : G → Self.Form A → Self.Form A → Prop where
  | start {p} (root : R.A.root x p) (o a b : S)
      (so : Seen R x o) (sa : Seen R x a) (sb : Seen R x b) (z w k t : Rat)
      (leftProof : RootAuthority.Der R (Identity.insert R o a z))
      (rightProof : RootAuthority.Der R (Identity.insert R o b w))
      (scale : 0 < k) (better : historicalBetter R a b) :
      LicenseP p (.num (k*z+t)) (.num (k*w+t))
  | delegate {p q u v} : R.A.operative x p → calls x p q →
      LicenseP q u v → LicenseP p u v
  | left {p u u' v} : AStep r V u u' → LicenseP p u' v → LicenseP p u v
  | right {p u v v'} : AStep r V v v' → LicenseP p u v' → LicenseP p u v

inductive RefusalP : G → Self.Form A → Self.Form A → Prop where
  | start {p} (root : R.A.root x p) (o a b : S)
      (so : Seen R x o) (sa : Seen R x a) (sb : Seen R x b) (z w k t : Rat)
      (leftProof : RootAuthority.Der R (Identity.insert R o a z))
      (rightProof : RootAuthority.Der R (Identity.insert R o b w))
      (scale : 0 < k) (better : ¬ historicalBetter R a b) :
      RefusalP p (.num (k*z+t)) (.num (k*w+t))
  | delegate {p q u v} : R.A.operative x p → calls x p q →
      RefusalP q u v → RefusalP p u v
  | left {p u u' v} : AStep r V u u' → RefusalP p u' v → RefusalP p u v
  | right {p u v v'} : AStep r V v v' → RefusalP p u v' → RefusalP p u v

/-- 过去版本是原版本的特例：每个过去许可都是许可。 -/
theorem licenseP_sub {p u v} (l : LicenseP r R calls x V p u v) :
    LicenseA r R calls x V p u v := by
  induction l with
  | start root o a b _ _ _ z w k t lp rp hk better => exact .start root o a b z w k t lp rp hk better
  | delegate o e _ ih => exact .delegate o e ih
  | left s _ ih => exact .left s ih
  | right s _ ih => exact .right s ih

theorem refusalP_sub {p u v} (l : RefusalP r R calls x V p u v) :
    RefusalA r R calls x V p u v := by
  induction l with
  | start root o a b _ _ _ z w k t lp rp hk better => exact .start root o a b z w k t lp rp hk better
  | delegate o e _ ih => exact .delegate o e ih
  | left s _ ih => exact .left s ih
  | right s _ ih => exact .right s ih

def ValidP (f : Finding A) : Prop :=
  if f.yes then ∃ g, LicenseP r R calls x V g (.ask f.challenger) (.ask f.incumbent)
  else ∃ g, RefusalP r R calls x V g (.ask f.challenger) (.ask f.incumbent)

theorem validP_sub {f : Finding A} (h : ValidP r R calls x V f) : ValidA r R calls x V f := by
  obtain ⟨a,b,s⟩ := f
  cases s with
  | true =>
    obtain ⟨g,l⟩ := (show ∃ g, LicenseP r R calls x V g (.ask a) (.ask b) from h)
    exact ⟨g, licenseP_sub r R calls x V l⟩
  | false =>
    obtain ⟨g,l⟩ := (show ∃ g, RefusalP r R calls x V g (.ask a) (.ask b) from h)
    exact ⟨g, refusalP_sub r R calls x V l⟩

theorem truthfulP (ok : ¬ RootAuthority.Der R (fun _ => False)) {a b : A} {s : Bool}
    (h : ValidP r R calls x V ⟨a,b,s⟩) :
    (s = true ↔ vRead r V resolved b < vRead r V resolved a) :=
  truthfulA r R calls x V ok (validP_sub r R calls x V h)

def PracticalP (L : Journal A) (D : A → A → Prop) :=
  ∀ f ∈ L, ValidP r R calls x V f → (D f.challenger f.incumbent ↔ f.yes = true)

def ExaminedP (L : Journal A) (menu : A → Prop) (c : A) :=
  ∀ m, menu m → m ≠ c → ∃ s : Bool, (⟨m,c,s⟩ : Finding A) ∈ L ∧ ValidP r R calls x V ⟨m,c,s⟩

theorem gain_max_P {L : Journal A} {p : AdvancePurpose M} {c : A}
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (binds : PracticalP r R calls x V L (p.advances x))
    (answered : ExaminedP r R calls x V L (M.present x) c)
    (dom : AdvanceDefinition.Conforms p x) (sel : M.selected x c) :
    GeneralChoice.Top (M.present x) (vRead r V resolved) c := by
  have permit := dom c sel
  refine ⟨permit.1,?_⟩
  intro m hm
  by_cases e : m = c
  · rw [e]; exact Rat.le_refl
  obtain ⟨s,mem,valid⟩ := answered m hm e
  have no : ¬ vRead r V resolved c < vRead r V resolved m := by
    intro lt
    have yes : s = true := (truthfulP r R calls x V ok valid).mpr lt
    exact permit.2.2 ⟨m,hm,(binds _ mem valid).mpr yes⟩
  grind only

theorem seen_self : Seen R x x := R.context.timeline.refl _

theorem licenseP_complete (ok : ¬ RootAuthority.Der R (fun _ => False))
    {p : G} (root : R.A.root x p) (pg : Progressed R x) (a b : A)
    (lt : vRead r V resolved b < vRead r V resolved a) :
    LicenseP r R calls x V p (.ask a) (.ask b) := by
  obtain ⟨h,sh,better⟩ := pg
  have sx := seen_self R x
  have lp := (RootAuthority.segment R ok x x _).mpr rfl
  have rp := (RootAuthority.segment R ok x h _).mpr rfl
  have ord := (start_order R ok x x h _ _ 1 0 lp rp (by decide +kernel)).mp better
  obtain ⟨k,t,hk,e1,e2⟩ := fit (z := rootAccumulated R x - rootAccumulated R x)
    (w := rootAccumulated R h - rootAccumulated R x) (by grind only) lt
  have L := LicenseP.start (r := r) (calls := calls) (V := V) root x x h sx sx sh _ _ k t
    lp rp hk better
  rw [e1,e2] at L
  exact .left (.read a) (.right (.read b) L)

theorem refusalP_complete (ok : ¬ RootAuthority.Der R (fun _ => False))
    {p : G} (root : R.A.root x p) (pg : Progressed R x) (a b : A)
    (le : vRead r V resolved a ≤ vRead r V resolved b) :
    RefusalP r R calls x V p (.ask a) (.ask b) := by
  obtain ⟨h,sh,better⟩ := pg
  have sx := seen_self R x
  by_cases eq : vRead r V resolved a = vRead r V resolved b
  · have lp := (RootAuthority.segment R ok x x _).mpr rfl
    have notb : ¬ historicalBetter R x x := by
      rw [factual_advance]; grind only
    have L := RefusalP.start (r := r) (calls := calls) (V := V) root x x x sx sx sx _ _ 1
      (vRead r V resolved a - (1 * (rootAccumulated R x - rootAccumulated R x)))
      lp lp (by decide +kernel) notb
    have e1 : 1 * (rootAccumulated R x - rootAccumulated R x) +
        (vRead r V resolved a - 1 * (rootAccumulated R x - rootAccumulated R x)) =
        vRead r V resolved a := by grind only
    rw [e1] at L
    have key : ∀ u, vRead r V resolved a = u →
        RefusalP r R calls x V p (.num (vRead r V resolved a)) (.num u) :=
      fun u hu => hu ▸ L
    exact .left (.read a) (.right (.read b) (key _ eq))
  · have lt : vRead r V resolved a < vRead r V resolved b := by grind only
    have lp := (RootAuthority.segment R ok x h _).mpr rfl
    have rp := (RootAuthority.segment R ok x x _).mpr rfl
    have fb := (start_order R ok x x h _ _ 1 0 rp lp (by decide +kernel)).mp better
    have notb : ¬ historicalBetter R h x := by
      rw [factual_advance]; rw [factual_advance] at better; grind only
    obtain ⟨k,t,hk,e1,e2⟩ := fit (z := rootAccumulated R x - rootAccumulated R x)
      (w := rootAccumulated R h - rootAccumulated R x) (by grind only) lt
    have L := RefusalP.start (r := r) (calls := calls) (V := V) root x h x sx sh sx _ _ k t
      lp rp hk notb
    rw [e2,e1] at L
    exact .left (.read a) (.right (.read b) L)

theorem validP_complete (ok : ¬ RootAuthority.Der R (fun _ => False))
    {p : G} (root : R.A.root x p) (pg : Progressed R x) (a b : A) :
    ValidP r R calls x V
      ⟨a, b, decide (vRead r V resolved b < vRead r V resolved a)⟩ := by
  by_cases lt : vRead r V resolved b < vRead r V resolved a
  · simp only [ValidP, lt, decide_true, ite_true]
    exact ⟨p, licenseP_complete r R calls x V ok root pg a b lt⟩
  · simp only [ValidP, lt, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨p, refusalP_complete r R calls x V ok root pg a b (by grind only)⟩

theorem premisesP_satisfiable (ok : ¬ RootAuthority.Der R (fun _ => False))
    {p : G} (root : R.A.root x p) (pg : Progressed R x) (menu : List A) (c : A) :
    ExaminedP r R calls x V (fullJournal r V menu c) (· ∈ menu) c ∧
    PracticalP r R calls x V (fullJournal r V menu c)
      (fun a b => vRead r V resolved b < vRead r V resolved a) := by
  constructor
  · intro m hm _
    exact ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, validP_complete r R calls x V ok root pg m c⟩
  · intro f _ valid
    exact (truthfulP r R calls x V ok valid).symm

/-- 过去切口版本的单一来源合并定理。 -/
theorem merged_past {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    {L : Journal A} {c : A}
    (up : Self.Updated R gs read x star)
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (binds : PracticalP r R calls x V L ((gs star).advances x))
    (done : ExaminedP r R calls x V L (M.present x) c)
    (dom : AdvanceDefinition.Conforms (gs star) x) (sel : M.selected x c)
    {Gc : (A → Rat) → A} {v : A → Rat} (exec : Origin.Production r Gc v)
    (call : GeneralChoice.Uses Gc v c)
    (h : ATI.FourScore.Origin.Audit V) :
    R.N.ought R.x (Self.tokenDone R star) ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    Origin.fullHat r exec V resolved = prior r resolved c ∧
    (∀ m, M.present x m → 0 ≤ Origin.fullHat r exec V resolved - prior r resolved m) := by
  have topV := gain_max_P r R calls x V ok binds done dom sel
  have fn : vRead r V resolved = prior r resolved := funext (vRead_eq_prior r h resolved)
  have topP : GeneralChoice.Top (M.present x) (prior r resolved) c := fn ▸ topV
  have eq := Origin.calibrated r exec h resolved call
  refine ⟨(Self.self_application R gs read x star up).2.2.2.1,topP,eq,?_⟩
  intro m hm
  have le := topP.2 m hm
  rw [eq]
  grind only

/-- Production 不是独立前提：把发令过程的全量预测定义为"同一个模型对所发命令的预测"
    （L-FIX (ii)：一次决策只有一个模型），它由 `Origin.simulate` 构造得到。
    剩下的只有 Uses：命令确实是评分程序作用于本轮评分的输出（D7 的"实际支配"）。 -/
theorem merged_past_one_model {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    {L : Journal A} {c : A}
    (up : Self.Updated R gs read x star)
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (binds : PracticalP r R calls x V L ((gs star).advances x))
    (done : ExaminedP r R calls x V L (M.present x) c)
    (dom : AdvanceDefinition.Conforms (gs star) x) (sel : M.selected x c)
    {Gc : (A → Rat) → A} {v : A → Rat}
    (call : GeneralChoice.Uses Gc v c)
    (h : ATI.FourScore.Origin.Audit V) :
    R.N.ought R.x (Self.tokenDone R star) ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    Origin.fullHat r (Origin.simulate r Gc v) V resolved = prior r resolved c ∧
    (∀ m, M.present x m →
      0 ≤ Origin.fullHat r (Origin.simulate r Gc v) V resolved - prior r resolved m) :=
  merged_past r R calls x V up ok binds done dom sel (Origin.simulate r Gc v) call h

end Past

#print axioms vRead_eq_prior
#print axioms truthful_audit
#print axioms merged_top_audit
#print axioms forecast_common
#print axioms any_common_estimate
#print axioms consistent_of_final
#print axioms start_order
#print axioms soundA
#print axioms truthfulA
#print axioms gain_max_A
#print axioms merged_single_source
#print axioms validA_complete
#print axioms premises_satisfiable
#print axioms gain_max_P
#print axioms validP_complete
#print axioms premisesP_satisfiable
#print axioms merged_past
#print axioms progressed_iff_event
#print axioms merged_past_one_model
end
end ATI.Reconstruction.HistoricalReversal.Process.AuditBridge
