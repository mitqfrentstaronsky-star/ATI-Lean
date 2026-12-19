import FoldReduction

/-!
本文件的决策定理只接收过去切口和本轮已经形成的有限读数表。
不接收实际历史的终点、任何预测链、反思记录或未来的实际事件。
原判定中的两次 AStep.read 在这里直接化成两边的读数。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.LocalDecision
open ForwardDefinition AdvanceDefinition NoTruncation NormativeDirection NormativeAxis
open ATI.FourScore.Empirical
noncomputable section
variable {S G E A O : Type} {M : PurposeStructure.Model S A O}

/-- 一个现实起点。seen 指允许引用的切口。事件只需在这些切口上嵌套。 -/
structure Tape (S G E : Type) where
  events : List E
  weight : E → Rat
  present : S → E → Bool
  positive : ∀ e ∈ events, 0 < weight e
  seen : S → Prop
  nested : ∀ a b, seen a → seen b →
    (∀ e ∈ events, present a e = true → present b e = true) ∨
    (∀ e ∈ events, present b e = true → present a e = true)
  root : G → Prop
  operative : G → Prop

variable (T : Tape S G E)

def amount (a : S) : Rat := accumulated T.weight (T.present a) T.events

def included (a b : S) : Prop :=
  ∀ e ∈ T.events, T.present a e = true → T.present b e = true

def richer (a b : S) : Prop := included T b a ∧ ¬ included T a b

theorem order_iff {a b : S} (sa : T.seen a) (sb : T.seen b) :
    richer T a b ↔ amount T b < amount T a := by
  have mono (i j : S) (h : included T i j) : amount T i ≤ amount T j := by
    obtain ⟨d,_,nn⟩ := actual_transition T.weight (T.present i) (T.present j) T.events h
      (fun e he => by have := T.positive e he; grind only)
    unfold amount
    grind only
  constructor
  · rintro ⟨h,no⟩
    have ex : ∃ e ∈ T.events, T.present b e = false ∧ T.present a e = true := by
      apply Classical.byContradiction
      intro none
      apply no
      intro e he ha
      cases hb : T.present b e with
      | true => rfl
      | false => exact False.elim (none ⟨e,he,hb,ha⟩)
    have pos := (new_event_positive T.weight (T.present b) (T.present a)
      T.events T.positive).mp ex
    have eq := (actual_transition T.weight (T.present b) (T.present a) T.events h
      (fun e he => by have := T.positive e he; grind only)).1
    unfold amount
    grind only
  · intro lt
    have no : ¬ included T a b := fun h => (Rat.not_lt.mpr (mono a b h)) lt
    exact ⟨(T.nested a b sa sb).resolve_left no,no⟩

/-- D o a z 表示从切口 o 到切口 a 的读数 z 有依据。只需同一参照下的差。 -/
def Accurate (D : S → S → Rat → Prop) : Prop :=
  ∀ o a b, T.seen o → T.seen a → T.seen b → ∀ z w,
    D o a z → D o b w → z - w = amount T a - amount T b

/-- 完全本地的一种实现。允许同一原点的任意共同偏置。 -/
def localRead (bias : S → Rat) (o a : S) (z : Rat) : Prop :=
  z = amount T a - amount T o + bias o

theorem local_accurate (bias : S → Rat) : Accurate T (localRead T bias) := by
  intro o a b _ _ _ z w l h
  unfold localRead at l h
  grind only

/-- K = id 表示推进，K = Not 表示否决。保留共同原点、正比例、平移与委托。
    本条只比较过去的事件包含关系。 -/
inductive Certificate (D : S → S → Rat → Prop) (calls : G → G → Prop)
    (K : Prop → Prop) : G → Rat → Rat → Prop where
  | start {p} (root : T.root p) (o a b : S)
      (so : T.seen o) (sa : T.seen a) (sb : T.seen b) (z w k t : Rat)
      (lp : D o a z) (rp : D o b w) (hk : 0 < k) (judgment : K (richer T a b)) :
      Certificate D calls K p (k*z+t) (k*w+t)
  | delegate {p q u v} : T.operative p → calls p q →
      Certificate D calls K q u v → Certificate D calls K p u v

variable (D : S → S → Rat → Prop) (calls : G → G → Prop)

/-- 每个证书只引用已见切口上的段断言。 -/
theorem change_read {D' : S → S → Rat → Prop} {K : Prop → Prop} {p : G} {u v : Rat}
    (carry : ∀ o a, T.seen o → T.seen a → ∀ z, D o a z → D' o a z)
    (h : Certificate T D calls K p u v) : Certificate T D' calls K p u v := by
  induction h with
  | start root o a b so sa sb z w k t lp rp hk j =>
    exact .start root o a b so sa sb z w k t (carry o a so sa z lp) (carry o b so sb w rp) hk j
  | delegate op e _ ih => exact .delegate op e ih

theorem sound (acc : Accurate T D) {K : Prop → Prop} {p : G} {u v : Rat}
    (h : Certificate T D calls K p u v) : K (v < u) := by
  induction h with
  | start root o a b so sa sb z w k t lp rp hk j =>
    have eq := acc o a b so sa sb z w lp rp
    have equiv : richer T a b ↔ k*w+t < k*z+t := by
      rw [order_iff T sa sb]
      constructor
      · intro lt
        have wz : w < z := by grind only
        have := Rat.mul_lt_mul_of_pos_left wz hk
        grind only
      · intro lt
        have hkw : k*w < k*z := by grind only
        have := (Rat.mul_lt_mul_left hk).mp hkw
        grind only
    exact Eq.mp (congrArg K (propext equiv)) j
  | delegate _ _ _ ih => exact ih

def Sourced (menu : A → Prop) (done rel : A → A → Prop) (score : A → Rat)
    (K : Prop → Prop) : Prop :=
  ∀ m n, menu m → menu n → done m n → K (rel m n) →
    ∃ p, Certificate T D calls K p (score m) (score n)

/-- 局部可靠性只在两项真正比较过的范围内使用 P-SRC。 -/
theorem ranked (acc : Accurate T D) {menu : A → Prop} {done rel : A → A → Prop}
    {score : A → Rat}
    (src : Sourced T D calls menu done rel score id)
    (veto : Sourced T D calls menu done rel score Not)
    {m n : A} (hm : menu m) (hn : menu n) (tested : done m n) :
    rel m n ↔ score n < score m := by
  constructor
  · intro adv
    obtain ⟨p,h⟩ := src m n hm hn tested adv
    exact sound T D calls acc h
  · intro gt
    apply Classical.byContradiction
    intro no
    obtain ⟨p,h⟩ := veto m n hm hn tested no
    exact (sound T D calls acc h) gt

def readTable (V : ATI.FourScore.Reader) (rows : A → ATI.FourScore.Entries) (m : A) :=
  V.run (ATI.FourScore.profile (rows m))

/-- 只需实际完成每个挑战者与选中项的比较。此处不设置“分数最高者当选”前提。
    对其他比较，仅对 done 的项给出排序。 -/
theorem t19_prefix (acc : Accurate T D)
    {V : ATI.FourScore.Reader} {rows : A → ATI.FourScore.Entries}
    {p : AdvancePurpose M} {x : S} {c : A} {done : A → A → Prop}
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (good : ∀ m, M.present x m → ATI.FourScore.Good (rows m))
    (src : Sourced T D calls (M.present x) done (p.advances x) (readTable V rows) id)
    (veto : Sourced T D calls (M.present x) done (p.advances x) (readTable V rows) Not)
    (cover : ∀ m, M.present x m → m ≠ c → done m c)
    (dom : Conforms p x) (sel : M.selected x c) :
    (∀ m n, M.present x m → M.present x n → done m n →
      (p.advances x m n ↔ ATI.FourScore.weighted (rows n) < ATI.FourScore.weighted (rows m))) ∧
    GeneralChoice.Top (M.present x) (fun m => ATI.FourScore.weighted (rows m)) c := by
  have correct (m : A) (hm : M.present x m) :
      readTable V rows m = ATI.FourScore.weighted (rows m) :=
    ATI.FourScore.Fold.expected_of_response fold units resp (rows m) (good m hm)
  have order (m n : A) (hm : M.present x m) (hn : M.present x n) (hd : done m n) :
      p.advances x m n ↔ ATI.FourScore.weighted (rows n) < ATI.FourScore.weighted (rows m) := by
    have h := ranked T D calls acc src veto hm hn hd
    rw [correct n hn,correct m hm] at h
    exact h
  have perm := dom c sel
  refine ⟨order,perm.1,?_⟩
  intro m hm
  by_cases eq : m = c
  · rw [eq]; exact Rat.le_refl
  exact Rat.not_lt.mp fun gt =>
    perm.2.2 ⟨m,hm,(order m c hm perm.1 (cover m hm eq)).mpr gt⟩

/-- 确定本地的计量法后，连通用的 D 与 Accurate 也不作为输入。 -/
theorem t19_observed
    {V : ATI.FourScore.Reader} {rows : A → ATI.FourScore.Entries}
    {p : AdvancePurpose M} {x : S} {c : A} {done : A → A → Prop}
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (good : ∀ m, M.present x m → ATI.FourScore.Good (rows m))
    (src : Sourced T (localRead T (fun _ => 0)) calls (M.present x) done (p.advances x) (readTable V rows) id)
    (veto : Sourced T (localRead T (fun _ => 0)) calls (M.present x) done (p.advances x) (readTable V rows) Not)
    (cover : ∀ m, M.present x m → m ≠ c → done m c)
    (dom : Conforms p x) (sel : M.selected x c) :
    (∀ m n, M.present x m → M.present x n → done m n →
      (p.advances x m n ↔ ATI.FourScore.weighted (rows n) < ATI.FourScore.weighted (rows m))) ∧
    GeneralChoice.Top (M.present x) (fun m => ATI.FourScore.weighted (rows m)) c := by
  exact t19_prefix T (localRead T (fun _ => 0)) calls (local_accurate T (fun _ => 0))
    (rows := rows) (p := p) (x := x) (c := c) (done := done)
    fold units resp good src veto cover dom sel

#print axioms t19_observed
#print axioms order_iff
#print axioms local_accurate
#print axioms ranked
#print axioms t19_prefix
end
end ATI.Reconstruction.HistoricalReversal.Process.LocalDecision
