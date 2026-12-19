import T19PresentRound
import V3.T19ZeroFrontier

/-!
用本轮信息生成的有限预测，逐步读取同一张表。前沿由所有有效差异确定。
不需要向未来的真实轨道索取一条完成证明，也不使用预测记录的 finish。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound
open ATI.PStarWindow Coupling
open ForwardDefinition AdvanceDefinition LocalDecision
open ATI.FourScore.Empirical
noncomputable section
variable {S G E A O : Type} {M : PurposeStructure.Model S A O}
variable (D : Data S G E) (pred : A → Law (Row E)) (ms : List A)

def dates : List Nat :=
  ms.flatMap fun a => (pred a).rows.flatMap fun z => (trace D z.1).map D.time

theorem bounded {m : A} (hm : m ∈ ms) {k : Nat} (hk : peak (dates D pred ms) ≤ k) :
    expected D pred (k+1) m = expected D pred k m := by
  unfold expected mean Coupling.E T19Closure.avg T19Closure.weighted
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  have done (i : Nat) (h : k ≤ i) : through D i z.1 = trace D z.1 := by
    apply List.filter_eq_self.mpr
    intro e he
    have mem : D.time e ∈ dates D pred ms :=
      List.mem_flatMap.mpr ⟨m,hm,List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨e,he,rfl⟩⟩⟩
    exact decide_eq_true (Nat.le_trans ((peak_le _ _).mp hk _ mem) h)
  simp only [Function.comp_apply,credit,done (k+1) (Nat.le_succ k),done k (Nat.le_refl k)]

def delta (i : Nat) : Block A :=
  ⟨i+1,some (fun m => expected D pred (i+1) m - expected D pred i m)⟩

def blocks := (List.range (peak (dates D pred ms))).map (delta D pred)

def first := front (fun m => m ∈ ms) D.now (blocks D pred ms)

/-- 原 T19ZeroFrontier 的最早前沿，与所有未来步都保持预计差完全等价。 -/
theorem first_iff (H : Nat) :
    first D pred ms ≤ H ↔ D.now ≤ H ∧
      ∀ m n, m ∈ ms → n ∈ ms → ∀ i, H ≤ i →
        expected D pred (i+1) m - expected D pred (i+1) n =
        expected D pred i m - expected D pred i n := by
  rw [first,minimal]
  constructor
  · rintro ⟨now,q⟩
    refine ⟨now,?_⟩
    intro m n hm hn i hi
    by_cases inList : i < peak (dates D pred ms)
    · have mem : delta D pred i ∈ blocks D pred ms :=
        List.mem_map.mpr ⟨i,List.mem_range.mpr inList,rfl⟩
      have eq := q m n hm hn (delta D pred i) mem (show H < i+1 by omega)
      change expected D pred (i+1) m - expected D pred i m =
        expected D pred (i+1) n - expected D pred i n at eq
      grind only
    · have far : peak (dates D pred ms) ≤ i := by omega
      rw [bounded D pred ms hm far,bounded D pred ms hn far]
  · rintro ⟨now,q⟩
    refine ⟨now,?_⟩
    intro m n hm hn j hj beyond
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    change H < i+1 at beyond
    have eq := q m n hm hn i (by omega)
    change expected D pred (i+1) m - expected D pred i m =
      expected D pred (i+1) n - expected D pred i n
    grind only

/-- 既有棘轮只保留已经实际建立的下界 old。 -/
def endpoint (old : Nat) := max old (first D pred ms)

theorem end_spec (old H : Nat) :
    endpoint D pred ms old ≤ H ↔ old ≤ H ∧ first D pred ms ≤ H := by
  unfold endpoint
  omega

theorem now_le_end (old : Nat) : D.now ≤ endpoint D pred ms old :=
  ((first_iff D pred ms _).mp (Nat.le_max_right _ _)).1

theorem gap_stable {m n : A} (hm : m ∈ ms) (hn : n ∈ ms)
    (H : Nat) (bound : first D pred ms ≤ H) :
    expected D pred H m - expected D pred H n =
    expected D pred (first D pred ms) m - expected D pred (first D pred ms) n := by
  have h := ((first_iff D pred ms _).mp (Nat.le_refl _)).2 m n hm hn
  induction bound with
  | refl => rfl
  | step le ih => exact (h _ le).trans ih

theorem window_order {m n : A} (hm : m ∈ ms) (hn : n ∈ ms)
    (old H : Nat) (bound : first D pred ms ≤ H) :
    expected D pred (endpoint D pred ms old) n < expected D pred (endpoint D pred ms old) m ↔
    expected D pred H n < expected D pred H m := by
  have l := gap_stable D pred ms hm hn (endpoint D pred ms old) (Nat.le_max_right _ _)
  have h := gap_stable D pred ms hm hn H bound
  grind only

/-- 无任意缩短。若已有棘轮允许缩到 H 而新端点不允许，则确有一对手段丢失了某步差值。 -/
theorem shortened (old H : Nat) (prior : old ≤ H) (now : D.now ≤ H)
    (short : H < endpoint D pred ms old) :
    ∃ m n, m ∈ ms ∧ n ∈ ms ∧ ∃ i, H ≤ i ∧
        expected D pred (i+1) m - expected D pred (i+1) n ≠
        expected D pred i m - expected D pred i n := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_gt short
  refine (end_spec D pred ms old H).mpr ⟨prior,(first_iff D pred ms H).mpr ⟨now,?_⟩⟩
  intro m n hm hn i hi
  exact Classical.byContradiction (fun ne => no ⟨m,n,hm,hn,i,hi,ne⟩)

/-- 本轮模型按现有表征读出预测。没有独立的 represented，直接列出在场手段。
    测试日志只需覆盖每个在场挑战者与所选项的比较。 -/
def beliefs (M : PurposeStructure.Model S A O) (x : S) (decode : O → Law (Row E)) :=
  fun m => decode (M.predicts x m)

theorem t19_present_window {p : AdvancePurpose M} {x : S} {c : A}
    {V : ATI.FourScore.Reader} {rule : (A → Rat) → A}
    (decode : O → Law (Row E)) (old : Nat)
    (menu : ∀ m, M.present x m ↔ m ∈ ms)
    (calls : G → G → Prop) (log : List (A × A))
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (src : supported D (beliefs M x decode) calls V
      (endpoint D (beliefs M x decode) ms old) (M.present x) log (p.advances x) id)
    (veto : supported D (beliefs M x decode) calls V
      (endpoint D (beliefs M x decode) ms old) (M.present x) log (p.advances x) Not)
    (covered : ∀ m, M.present x m → m ≠ c → tested log m c)
    (dom : Conforms p x) (sel : M.selected x c)
    (issued : GeneralChoice.Uses rule (score D (beliefs M x decode) V
      (endpoint D (beliefs M x decode) ms old)) c) :
    let f := beliefs M x decode
    let B := endpoint D f ms old
    let F := fullHat D f V B rule
    D.now ≤ B ∧
    (∀ m n, M.present x m → M.present x n → tested log m n →
      (p.advances x m n ↔ expected D f B n < expected D f B m)) ∧
    GeneralChoice.Top (M.present x) (expected D f B) c ∧
    F = expected D f B c ∧
    (∀ m, M.present x m → 0 ≤ F - expected D f B m) ∧
    (∀ C : Rat, ∀ m, M.present x m → C - expected D f B c ≤ C - expected D f B m) ∧
    (∀ H, first D f ms ≤ H → ∀ m n, M.present x m → M.present x n →
      (expected D f B n < expected D f B m ↔ expected D f H n < expected D f H m)) ∧
    (∀ H, first D f ms ≤ H → GeneralChoice.Top (M.present x) (expected D f H) c) := by
  let f := beliefs M x decode
  obtain ⟨ord,top,cal,nn,least⟩ :=
    t19_present D f calls log fold units resp src veto covered dom sel issued
  refine ⟨now_le_end D f ms old,ord,top,cal,nn,least,?_,?_⟩
  · intro H lim m n hm hn
    exact window_order D f ms ((menu m).mp hm) ((menu n).mp hn) old H lim
  · intro H lim
    refine ⟨top.1,?_⟩
    intro m hm
    apply Rat.not_lt.mp
    intro better
    exact (Rat.not_lt.mpr (top.2 m hm))
      ((window_order D f ms ((menu m).mp hm) ((menu c).mp top.1) old H lim).mpr better)

#print axioms first_iff
#print axioms shortened
#print axioms t19_present_window
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound
