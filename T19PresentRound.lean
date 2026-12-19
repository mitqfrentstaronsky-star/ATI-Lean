import T19CertificateLocal

/-!
单轮的有限输入。只使用已经观测的物理记录和主体模型输出的预测行。
每行的 status 是预测的 D10 结果，允许正权失败行。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound
open ForwardDefinition AdvanceDefinition LocalDecision Coupling
open ATI.FourScore.Empirical
noncomputable section
variable {S G E O A Z : Type} {M : PurposeStructure.Model S A O}

/-- E 为带身份的事件。输入是当前可取得的记录，绝不按事后入选的根筛选。 -/
structure Data (S G E : Type) where
  birth : Nat
  now : Nat
  active : birth ≤ now
  time : E → Nat
  weight : E → Rat
  positive : ∀ e, 0 < weight e
  observed : List E
  unique : observed.Nodup
  position : S → Nat
  root : G → Prop
  operative : G → Prop

structure Row (E : Type) where
  events : List E
  unique : events.Nodup
  status : ATI.Quantity.Outcome

variable (D : Data S G E)
def past := D.observed.filter fun e => decide (D.birth ≤ D.time e ∧ D.time e ≤ D.now)
def later (b : Row E) := b.events.filter fun e => decide (D.now < D.time e)
def trace (b : Row E) := past D ++ later D b
def through (k : Nat) (b : Row E) :=
  (trace D b).filter fun e => decide (D.time e ≤ k)

theorem past_iff (e : E) :
    e ∈ past D ↔ e ∈ D.observed ∧ D.birth ≤ D.time e ∧ D.time e ≤ D.now := by
  simp [past]
theorem later_iff (b : Row E) (e : E) :
    e ∈ later D b ↔ e ∈ b.events ∧ D.now < D.time e := by simp [later]

theorem no_double_count (b : Row E) : (trace D b).Nodup := by
  unfold trace List.Nodup
  apply List.pairwise_append.mpr
  refine ⟨D.unique.filter _,b.unique.filter _,?_⟩
  intro e he f hf eq
  subst f
  exact (Nat.not_lt_of_ge ((past_iff D e).mp he).2.2) ((later_iff D b e).mp hf).2

/-- 逐事件的双向刻画。给定预测中的真实后续变化必须在窗口内全部计入。 -/
theorem exact_window (k : Nat) (b : Row E) (e : E) :
    e ∈ through D k b ↔ D.birth ≤ D.time e ∧ D.time e ≤ k ∧
      ((D.time e ≤ D.now ∧ e ∈ D.observed) ∨ (D.now < D.time e ∧ e ∈ b.events)) := by
  simp only [through,trace,List.mem_filter,List.mem_append,past_iff,later_iff,decide_eq_true_eq]
  have := D.active
  grind

theorem before_birth (k : Nat) (hk : k < D.birth) (b : Row E) : through D k b = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  have h := (exact_window D k b e).mp he
  omega

theorem common_past (b : Row E) : through D D.now b = past D := by
  unfold through trace
  rw [List.filter_append]
  have a : (past D).filter (fun e => decide (D.time e ≤ D.now)) = past D :=
    List.filter_eq_self.mpr fun e he => decide_eq_true ((past_iff D e).mp he).2.2
  have h : (later D b).filter (fun e => decide (D.time e ≤ D.now)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he yes
    exact (Nat.not_le_of_gt ((later_iff D b e).mp he).2) (of_decide_eq_true yes)
  rw [a,h,List.append_nil]

/-- 只允许引用 P* 生成后且不晚于当前时点的切口。 -/
def observedTape : Tape S G E where
  events := past D
  weight := D.weight
  present := fun a e => decide (D.time e ≤ D.position a)
  positive := fun e _ => D.positive e
  seen := fun a => D.birth ≤ D.position a ∧ D.position a ≤ D.now
  nested := by
    intro a b _ _
    rcases Nat.le_total (D.position a) (D.position b) with h|h
    · exact Or.inl fun e _ he => decide_eq_true (Nat.le_trans (of_decide_eq_true he) h)
    · exact Or.inr fun e _ he => decide_eq_true (Nat.le_trans (of_decide_eq_true he) h)
  root := D.root
  operative := D.operative

theorem observed_step {a b : S} {e : E} (em : e ∈ D.observed)
    (lo : D.birth ≤ D.position a) (gap : D.position a < D.time e)
    (seen : D.time e ≤ D.position b) (hi : D.position b ≤ D.now) :
    Moving (observedTape D) := by
  have sa : (observedTape D).seen a := ⟨lo,by omega⟩
  have sb : (observedTape D).seen b := ⟨by omega,hi⟩
  refine ⟨b,a,sb,sa,(order_iff (observedTape D) sb sa).mp ?_⟩
  constructor
  · intro f _ h
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true h) (by omega : D.position a ≤ D.position b))
  · intro bad
    have hm := (past_iff D e).mpr ⟨em,by omega,by omega⟩
    exact (Nat.not_le_of_gt gap) (of_decide_eq_true (bad e hm (decide_eq_true seen)))

def massAt (k : Nat) (b : Row E) : Rat :=
  ATI.Magnitude.total NoTruncationTrace.ratCarrier D.weight (through D k b)

def credit (k : Nat) (b : Row E) : Rat :=
  ATI.Quantity.Q NoTruncationTrace.ratCarrier D.weight b.status (through D k b)

theorem credit_rule (k : Nat) (b : Row E) :
    credit D k b = match b.status with
    | .failed => 0
    | .succeeded => massAt D k b := by
  unfold credit
  cases b.status <;> rfl

theorem credit_nn (k : Nat) (b : Row E) : 0 ≤ credit D k b := by
  rw [credit_rule]
  cases b.status with
  | failed => exact Rat.le_refl
  | succeeded =>
    change 0 ≤ massAt D k b
    unfold massAt through
    rw [WindowProof.count]
    exact ProjectedSpan.accumulated_nonneg _ _ _ (fun e _ => D.positive e)

/- 每个手段可以有完全不同的概率律、结果、时间和事件。
    输入权重来自本轮同一个预测器，概率是模型的概率。 -/
variable (pred : A → Law (Row E))
def tables (k : Nat) (m : A) : ATI.FourScore.Entries :=
  Joint.table (pred m) (credit D k)
def expected (k : Nat) (m : A) := mean (pred m) (credit D k)
def score (V : ATI.FourScore.Reader) (k : Nat) :=
  readTable V (tables D pred k)

theorem good (k : Nat) (m : A) : ATI.FourScore.Good (tables D pred k m) := by
  constructor
  · unfold ATI.FourScore.mass tables Joint.table
    rw [List.map_map]
    exact (pred m).norm
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact ⟨(pred m).pos u hu,credit_nn D k u.1⟩

theorem score_faithful {V : ATI.FourScore.Reader}
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V) (k : Nat) (m : A) :
    score D pred V k m = expected D pred k m :=
  ATI.FourScore.Fold.expected_of_response fold units resp _ (good D pred k m)

/-- 用实际记录的比较对作为 done。只有被比较过的两项才会触发规范来源原则。 -/
def tested (log : List (A × A)) (m n : A) : Prop := (m,n) ∈ log

/-- 仍按同一规则的实际调用来模拟唯一发令。没有把选中项写入定义。 -/
def fullHat (V : ATI.FourScore.Reader) (k : Nat) (rule : (A → Rat) → A) :=
  score D pred V k (rule (score D pred V k))

def supported (calls : G → G → Prop) (V : ATI.FourScore.Reader) (k : Nat)
    (menu : A → Prop) (log : List (A × A)) (rel : A → A → Prop) (tag : Prop → Prop) :=
  Sourced (observedTape D) (plain (observedTape D)) calls menu (tested log) rel
    (score D pred V k) tag

theorem t19_present {V : ATI.FourScore.Reader} {p : AdvancePurpose M}
    {x : S} {c : A} {k : Nat} {rule : (A → Rat) → A}
    (calls : G → G → Prop) (log : List (A × A))
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (src : supported D pred calls V k (M.present x) log (p.advances x) id)
    (veto : supported D pred calls V k (M.present x) log (p.advances x) Not)
    (covered : ∀ m, M.present x m → m ≠ c → tested log m c)
    (dom : Conforms p x) (sel : M.selected x c)
    (issued : GeneralChoice.Uses rule (score D pred V k) c) :
    (∀ m n, M.present x m → M.present x n → tested log m n →
      (p.advances x m n ↔ expected D pred k n < expected D pred k m)) ∧
    GeneralChoice.Top (M.present x) (expected D pred k) c ∧
    fullHat D pred V k rule = expected D pred k c ∧
    (∀ m, M.present x m → 0 ≤ fullHat D pred V k rule - expected D pred k m) ∧
    (∀ C : Rat, ∀ m, M.present x m → C - expected D pred k c ≤ C - expected D pred k m) := by
  obtain ⟨order,top⟩ := t19_observed (observedTape D) calls (p := p) (x := x)
    (rows := tables D pred k) (done := tested log)
    fold units resp (fun m _ => good D pred k m) src veto covered dom sel
  have f : fullHat D pred V k rule = expected D pred k c := by
    unfold fullHat
    rw [← GeneralChoice.same_command issued]
    exact score_faithful D pred fold units resp k c
  have best : GeneralChoice.Top (M.present x) (expected D pred k) c := top
  refine ⟨order,best,f,?_,?_⟩
  · intro m hm
    rw [f]
    have := best.2 m hm
    grind only
  · intro C m hm
    have := best.2 m hm
    grind only

#print axioms exact_window
#print axioms common_past
#print axioms observed_step
#print axioms score_faithful
#print axioms t19_present
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound
