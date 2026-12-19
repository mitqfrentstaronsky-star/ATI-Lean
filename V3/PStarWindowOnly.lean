import Std

/-!
独立窗口引理。仅使用自然数端点和有限的记录列表。Lean 4 核验版。
不导入 T19，不定义目的量、评分、排序、选择或最优性。

把本轮已经形成且有效的局部非零差异记录的右端列成 ends。
未做比较不产生记录。已比较但没有差异的区块不产生这个意义下的端点。
给定时点 t，支撑必须在试探 H 之前确定，不能因手段或 H 而更改。
base 可为 t。记录列表只在该决策点使用同一个时间坐标。
-/
namespace ATI.WindowOnly

def lastOf (base : Nat) : List Nat → Nat
  | [] => base
  | j :: js => if lastOf base js ≤ j then j else lastOf base js

/-- 等价于在 H 后找不到已记录的非零差异。 -/
def Covers (base : Nat) (ends : List Nat) (H : Nat) : Prop :=
  base ≤ H ∧ ∀ j ∈ ends, j ≤ H

/-- 独立的上界要求。每个超出 base 的端点必须有记录到达。
    这只约束宣称的实际前沿，不约束用来计算的更长外部区间。 -/
def Reached (base : Nat) (ends : List Nat) (H : Nat) : Prop :=
  H ≤ base ∨ ∃ j ∈ ends, H ≤ j

def Exact (base : Nat) (ends : List Nat) (H : Nat) : Prop :=
  Covers base ends H ∧ Reached base ends H

variable {t H K : Nat} {xs ys : List Nat}

theorem sandwich (lo : Reached t xs H) (hi : Covers t xs K) : H ≤ K := by
  rcases lo with h | ⟨j,hj,h⟩
  · exact Nat.le_trans h hi.1
  · exact Nat.le_trans h (hi.2 j hj)

theorem unique (a : Exact t xs H) (b : Exact t xs K) : H = K :=
  Nat.le_antisymm (sandwich a.2 b.1) (sandwich b.2 a.1)

theorem exists_exact (t : Nat) (xs : List Nat) : Exact t xs (lastOf t xs) := by
  induction xs with
  | nil =>
    exact ⟨⟨Nat.le_refl _,fun _ hj => (List.not_mem_nil hj).elim⟩,.inl (Nat.le_refl _)⟩
  | cons j js ih =>
    obtain ⟨⟨base,each⟩,hit⟩ := ih
    rw [lastOf]
    split
    · rename_i h
      refine ⟨⟨Nat.le_trans base h,?_⟩,.inr ⟨j,List.mem_cons_self,Nat.le_refl _⟩⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | m
      · exact Nat.le_refl _
      · exact Nat.le_trans (each i m) h
    · rename_i h
      refine ⟨⟨base,?_⟩,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | m
        · omega
        · exact each i m
      · rcases hit with b | ⟨i,m,u⟩
        · exact .inl b
        · exact .inr ⟨i,List.mem_cons_of_mem _ m,u⟩

theorem exact_iff : Exact t xs H ↔ H = lastOf t xs := by
  constructor
  · intro h
    exact unique h (exists_exact t xs)
  · intro h
    rw [h]
    exact exists_exact t xs

theorem covers_iff : Covers t xs H ↔ lastOf t xs ≤ H := by
  have w := exists_exact t xs
  constructor
  · exact sandwich w.2
  · intro h
    exact ⟨Nat.le_trans w.1.1 h,fun j hj => Nat.le_trans (w.1.2 j hj) h⟩

/-- 短于前沿且不早于当前时点，必漏掉某个已经形成的区块。 -/
theorem lost_record (now : t ≤ H) (small : H < lastOf t xs) :
    ∃ j ∈ xs, H < j := by
  apply Classical.byContradiction
  intro no
  apply (Nat.not_le_of_gt small)
  apply covers_iff.mp
  refine ⟨now,?_⟩
  intro j mem
  exact Classical.byContradiction fun bad => no ⟨j,mem,by omega⟩

/-- 严格放大后覆盖仍在，却不可能有相应的端点来源。这是零点条件单独不足的反例族。 -/
theorem padded (big : lastOf t xs < H) : Covers t xs H ∧ ¬ Reached t xs H := by
  refine ⟨covers_iff.mpr (Nat.le_of_lt big),?_⟩
  intro hit
  exact (Nat.not_le_of_gt big) (sandwich hit (exists_exact t xs).1)

/-- 固定同一 t，两个候选共用同一支撑时，无法选出两个不同的真实端点。
    记录的存放顺序和重复次数可以不同。 -/
theorem consensus (same : ∀ j, j ∈ xs ↔ j ∈ ys)
    (a : Exact t xs H) (b : Exact t ys K) : H = K := by
  apply Nat.le_antisymm
  · exact sandwich a.2 ⟨b.1.1,fun j m => b.1.2 j ((same j).mp m)⟩
  · exact sandwich b.2 ⟨a.1.1,fun j m => a.1.2 j ((same j).mpr m)⟩

/-- 同一基准下前沿严格增长，当且仅当新记录集中有一项越过旧前沿。
    允许旧记录遗忘。若基准时点本身改变，不可直接套用本引理。 -/
theorem grows_iff :
    lastOf t xs < lastOf t ys ↔ ∃ j ∈ ys, lastOf t xs < j := by
  constructor
  · exact lost_record (exists_exact t xs).1.1
  · rintro ⟨j,hj,h⟩
    exact Nat.lt_of_lt_of_le h ((exists_exact t ys).1.2 j hj)

/-- 跨轮：已有历史界 B 遇到本轮真实 b。保留历史且覆盖当轮；
    若超过旧界，必须由本轮实际前沿支持。 -/
def Update (B b nextB : Nat) : Prop :=
  B ≤ nextB ∧ b ≤ nextB ∧ (B < nextB → nextB ≤ b)

theorem update_iff (B b nextB : Nat) :
    Update B b nextB ↔ nextB = (if B ≤ b then b else B) := by
  unfold Update
  split <;> omega

/-- histories 从较新到较旧排列，B0 为更早记录已达到的界。
    仅在确有最后持有时点且列表完整时，把最终值解释为 τ_R。 -/
inductive History (B0 : Nat) : List Nat → Nat → Prop where
  | initial : History B0 [] B0
  | push {bs B b nextB} : History B0 bs B → Update B b nextB →
      History B0 (b :: bs) nextB

theorem history_exact {B0 : Nat} (h : History B0 xs H) : H = lastOf B0 xs := by
  induction h with
  | initial => rfl
  | push _ step ih =>
    rw [lastOf,← ih]
    exact (update_iff _ _ _).mp step

theorem terminal_unique {B0 : Nat} (a : History B0 xs H) (b : History B0 xs K) :
    H = K :=
  (history_exact a).trans (history_exact b).symm

example : Covers 0 [400] 500 ∧ ¬ Reached 0 [400] 500 :=
  padded (by decide)
example : Update 600 400 600 := by
  rw [update_iff]
  decide

/-- 若先用试探端点删除远处的记录，再反算自己的前沿，
    同一份底层资料可以得到两个自洽解。必须固定记录再求边界。 -/
def cropped (H : Nat) : List Nat := if 400 ≤ H then [400] else []

theorem two_fixed_points :
    Exact 0 (cropped 0) 0 ∧ Exact 0 (cropped 400) 400 := by
  constructor <;> apply exact_iff.mpr <;> decide

#print axioms unique
#print axioms exists_exact
#print axioms padded
#print axioms consensus
#print axioms grows_iff
#print axioms terminal_unique
#print axioms two_fixed_points
end ATI.WindowOnly
