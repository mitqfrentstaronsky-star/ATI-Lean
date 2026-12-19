import Std

/-!
P* 的预期零点与反向约束。Lean 4.35.0-rc3 核验版。
文件本身只需 Std。与原工程的正式接口见 V3/T19ZeroDecision.lean。

固定一轮 t、一个菜单、同一份已经形成且仍有效的 D24 读数。
每个 Block 是同一不重叠划分中的一项，stop 是其右端。none 只表示
该区块尚无整组可比较读数。不能用它把某个手段未知的收益单独记成零。
窗口按完整区块求值。切口落在区块内部时若要读取其中一部分，须先统一细分。
-/
namespace ATI.PStarWindow

variable {A : Type}

structure Block (A : Type) where
  stop : Nat
  formed : Option (A → Rat)

def amount (j : Block A) (a : A) : Rat :=
  match j.formed with
  | none => 0
  | some q => q a

def part (j : Block A) (H : Nat) (a : A) : Rat :=
  if j.stop ≤ H then amount j a else 0

def sumTo (H : Nat) (a : A) : List (Block A) → Rat
  | [] => 0
  | j :: js => part j H a + sumTo H a js

def separates (menu : A → Prop) (j : Block A) : Prop :=
  ∃ a b, menu a ∧ menu b ∧ amount j a ≠ amount j b

theorem no_projection (menu : A → Prop) (k : Nat) :
    ¬ separates menu (⟨k, none⟩ : Block A) := by
  rintro ⟨a,b,_,_,h⟩
  exact h rfl

/-- 反推出存在真实的数值记录，排除把缺测行伪装成区分证据。 -/
theorem has_record {j : Block A} {a b : A} (h : amount j a ≠ amount j b) :
    ∃ q, j.formed = some q ∧ q a ≠ q b := by
  cases e : j.formed with
  | none => simp [amount,e] at h
  | some q => exact ⟨q,rfl,by simpa [amount,e] using h⟩

/-- 取较晚端点，不依赖 Mathlib。 -/
def later (a b : Nat) := if a ≤ b then b else a

theorem later_le (a b H : Nat) : later a b ≤ H ↔ a ≤ H ∧ b ≤ H := by
  unfold later
  split <;> omega

theorem le_later (a b : Nat) : a ≤ later a b := by
  unfold later
  split <;> omega

def peak : List Nat → Nat
  | [] => 0
  | h :: hs => later h (peak hs)

theorem peak_le (hs : List Nat) (H : Nat) :
    peak hs ≤ H ↔ ∀ k ∈ hs, k ≤ H := by
  induction hs with
  | nil => simp [peak]
  | cons t ts ih =>
    rw [peak,later_le,ih]
    constructor
    · rintro ⟨ht,hs⟩ k hk
      rcases List.mem_cons.mp hk with rfl | h
      · exact ht
      · exact hs _ h
    · intro h
      exact ⟨h t List.mem_cons_self,fun k hk => h k (List.mem_cons_of_mem _ hk)⟩

/- 菜单可以是谓词。有限记录给出有限端点。未要求主体能计算谓词的可判定性。 -/
open Classical in
noncomputable def front (menu : A → Prop) (t : Nat) : List (Block A) → Nat
  | [] => t
  | j :: js => later (if separates menu j then j.stop else t) (front menu t js)

theorem front_le (menu : A → Prop) (t H : Nat) (js : List (Block A)) :
    front menu t js ≤ H ↔
      t ≤ H ∧ ∀ j ∈ js, separates menu j → j.stop ≤ H := by
  induction js with
  | nil => simp [front]
  | cons j js ih =>
    rw [front,later_le,ih]
    constructor
    · rintro ⟨hh,ht,tail⟩
      refine ⟨ht,?_⟩
      intro k hk sk
      rcases List.mem_cons.mp hk with rfl | h
      · simpa only [ite_eq_left sk] using hh
      · exact tail k h sk
    · rintro ⟨ht,all⟩
      refine ⟨?_,ht,fun k hk sk => all k (List.mem_cons_of_mem _ hk) sk⟩
      by_cases s : separates menu j
      · rw [ite_eq_left s]
        exact all j List.mem_cons_self s
      · rw [ite_eq_right s]
        exact ht

/-- H 后，每个区块对本次这对手段的差额为零。
    相同的非零绝对量也满足这个条件。 -/
def Quiet (js : List (Block A)) (H : Nat) (a b : A) : Prop :=
  ∀ j ∈ js, H < j.stop → amount j a = amount j b

theorem minimal (menu : A → Prop) (t H : Nat) (js : List (Block A)) :
    front menu t js ≤ H ↔
      t ≤ H ∧ ∀ a b, menu a → menu b → Quiet js H a b := by
  rw [front_le]
  constructor
  · rintro ⟨ht,cover⟩
    refine ⟨ht,?_⟩
    intro a b ha hb j hj beyond
    exact Classical.byContradiction fun ne =>
      (Nat.not_le_of_gt beyond) (cover j hj ⟨a,b,ha,hb,ne⟩)
  · rintro ⟨ht,zero⟩
    refine ⟨ht,?_⟩
    rintro j hj ⟨a,b,ha,hb,ne⟩
    apply Classical.byContradiction
    intro bad
    exact ne (zero a b ha hb j hj (by omega))

/-- 反证的局部形式。一个已生效的区分足以排除更短的试探端点。
    即使它被另一项相反差异抵消，结论仍成立。 -/
theorem forced_end {menu : A → Prop} {t H : Nat} {js : List (Block A)}
    {j : Block A} (mem : j ∈ js) (s : separates menu j)
    (ok : front menu t js ≤ H) : j.stop ≤ H :=
  ((front_le menu t H js).mp ok).2 j mem s

theorem too_short {menu : A → Prop} {t H : Nat} {js : List (Block A)}
    (now : t ≤ H) (short : H < front menu t js) :
    ∃ j ∈ js, H < j.stop ∧ separates menu j := by
  apply Classical.byContradiction
  intro no
  apply (Nat.not_le_of_gt short)
  refine (front_le menu t H js).mpr ⟨now,?_⟩
  intro j hj sj
  exact Classical.byContradiction fun bad => no ⟨j,hj,by omega,sj⟩

/-- 数值只对同一时点的记录求和，没有随机截尾与交换期望的步骤。 -/
theorem invariant_diff {H K : Nat} {a b : A} {js : List (Block A)}
    (hq : Quiet js H a b) (kq : Quiet js K a b) :
    sumTo H a js - sumTo H b js = sumTo K a js - sumTo K b js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have tail := ih (fun i hi => hq i (List.mem_cons_of_mem _ hi))
      (fun i hi => kq i (List.mem_cons_of_mem _ hi))
    have row (L : Nat) (q : Quiet (j :: js) L a b) :
        part j L a - part j L b = amount j a - amount j b := by
      by_cases inL : j.stop ≤ L
      · simp only [part,ite_eq_left inL]
      · have eq := q j List.mem_cons_self (by omega)
        simp only [part,ite_eq_right inL]
        grind only
    have hh := row H hq
    have kk := row K kq
    simp only [sumTo]
    grind only

/-- 相邻分块的右端严格递增。依序把它们读为 (t,e₁], (e₁,e₂], ... 。
    共同历史部分 [gen,now] 的读数是 past。previous 也允许持有前的前沿。
    未来前沿没有进入同一轮的预测输入。 -/
def ordered (t : Nat) : List (Block A) → Prop
  | [] => True
  | j :: js => t < j.stop ∧ ordered j.stop js

structure Window (A : Type) where
  gen : Nat
  now : Nat
  started : gen ≤ now
  past : Rat
  rows : List (Block A)
  grid : ordered now rows
  previous : List Nat

namespace Window
variable (w : Window A) (menu : A → Prop)

noncomputable def b := front menu w.now w.rows
noncomputable def B := later (w.b menu) (peak w.previous)
/-- 仅对最终存在最后持有时点的情形。future 是直到该点的后续 b 值。 -/
noncomputable def tauR (future : List Nat) := later (w.B menu) (peak future)

theorem b_le_B : w.b menu ≤ w.B menu := le_later _ _
theorem B_le_tau (future : List Nat) : w.B menu ≤ w.tauR menu future :=
  le_later _ _

theorem tau_le_iff (future : List Nat) (H : Nat) :
    w.tauR menu future ≤ H ↔
      (w.b menu ≤ H ∧ ∀ k ∈ w.previous, k ≤ H) ∧ ∀ k ∈ future, k ≤ H := by
  unfold tauR B
  rw [later_le,later_le,peak_le,peak_le]

/-- 截止 H 的本轮表征量（缺测区块用共同零占位）。
    即便 H = τ_R，也仍是本轮读数，绝非事后实现量。 -/
def q (H : Nat) (a : A) := w.past + sumTo H a w.rows

theorem quiet {H : Nat} (ok : w.b menu ≤ H)
    {a b' : A} (ha : menu a) (hb : menu b') : Quiet w.rows H a b' :=
  ((minimal menu w.now H w.rows).mp ok).2 a b' ha hb

theorem windowDiff {H K : Nat} (h : w.b menu ≤ H) (k : w.b menu ≤ K)
    {a n : A} (ha : menu a) (hn : menu n) :
    w.q H a - w.q H n = w.q K a - w.q K n := by
  have eq := invariant_diff (w.quiet menu h ha hn) (w.quiet menu k ha hn)
  unfold q
  grind only

theorem at_terminal (future : List Nat) {a n : A} (ha : menu a) (hn : menu n) :
    w.q (w.B menu) a - w.q (w.B menu) n =
      w.q (w.tauR menu future) a - w.q (w.tauR menu future) n :=
  w.windowDiff menu (w.b_le_B menu)
    (Nat.le_trans (w.b_le_B menu) (w.B_le_tau menu future)) ha hn
end Window

/-! 真正比较过：逐项汇入同一个比较器，准许任意次两端等量消去。
    这里检验一次真实记录应满足的算术，不从表格的存在推断发生过调用。 -/
inductive Replay (H : Nat) (a b : A) : List (Block A) → Rat → Rat → Prop where
  | start (common : Rat) : Replay H a b [] common common
  | post {js x y} (j : Block A) (k : Rat) (tail : Replay H a b js x y) :
      Replay H a b (j :: js) (x + part j H a - k) (y + part j H b - k)

theorem conserved {H : Nat} {a b : A} {js : List (Block A)} {x y : Rat}
    (run : Replay H a b js x y) :
    x - y = sumTo H a js - sumTo H b js := by
  induction run with
  | start => simp only [sumTo]; grind only
  | post j k _ ih => simp only [sumTo]; grind only

/-- 规范算术有实现见证。此构造本身不证明某主体实际进行了比较。 -/
theorem canonical (H : Nat) (a b : A) (js : List (Block A)) :
    Replay H a b js (sumTo H a js) (sumTo H b js) := by
  induction js with
  | nil => exact .start 0
  | cons j js ih =>
    have p := Replay.post j 0 ih
    simp only [sumTo]
    have l : part j H a + sumTo H a js = sumTo H a js + part j H a - 0 := by grind only
    have r : part j H b + sumTo H b js = sumTo H b js + part j H b - 0 := by grind only
    rw [l,r]
    exact p

/-- 核心反向定理。若较短的实际定量比较平局，而任一完备窗口的本轮
    读数不同，则必有可指认的、实际形成的、H 后的非零区块。
    此定理不要求两边谁优于谁，也不使用 D7、选中项或 F。 -/
theorem omitted_of_tie {w : Window A} {H K : Nat} {a b : A} {x y : Rat}
    (run : Replay H a b w.rows x y) (tie : x = y)
    (cover : Quiet w.rows K a b) (gap : w.q K a ≠ w.q K b) :
    ∃ j ∈ w.rows, H < j.stop ∧ ∃ f, j.formed = some f ∧ f a ≠ f b := by
  apply Classical.byContradiction
  intro no
  have hz : Quiet w.rows H a b := by
    intro j hj beyond
    exact Classical.byContradiction fun ne =>
      no ⟨j,hj,beyond,has_record (j := j) (a := a) (b := b) ne⟩
  have eq := (conserved run).trans (invariant_diff hz cover)
  apply gap
  unfold Window.q
  grind only

theorem no_false_tie {w : Window A} {menu : A → Prop} {H K : Nat}
    {a b : A} {x y : Rat} (ha : menu a) (hb : menu b)
    (ok : w.b menu ≤ H) (cover : w.b menu ≤ K)
    (run : Replay H a b w.rows x y) (tie : x = y) :
    w.q K a = w.q K b := by
  apply Classical.byContradiction
  intro gap
  obtain ⟨j,hj,beyond,f,form,ne⟩ :=
    omitted_of_tie run tie (w.quiet menu cover ha hb) gap
  have s : separates menu j :=
    ⟨a,b,ha,hb,by simpa only [amount,form] using ne⟩
  have bound := forced_end (t := w.now) hj s ok
  exact (Nat.not_le_of_gt beyond) bound

end ATI.PStarWindow
