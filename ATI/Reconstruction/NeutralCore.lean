import ATI.Reconstruction.MeterCore
/-! # 显式带假设 m 的条件表征

假设 H_m 是一次查询。它可以指定待模拟的手段，但不报告“实际已选 m”。
这里提供 NoNews 的有限权重实现。相同事实信息对所有实际情形给出相同的
正证据因子。它可随查询变化，无需给选择 m 本身赋正概率。
若观察到真实选择，某些情形会被排除，此时属于新证据，另行更新。 -/
namespace ATI.Reconstruction.EstimateFix.Conditional
open ATI.Reconstruction.T19Closure
variable {Ω A : Type}

/-- 未归一化的证据总权重。 -/
def mass (w : List Ω) (p : Ω → Rat) := (w.map p).sum

def posterior (w : List Ω) (p : Ω → Rat) (L : A → Ω → Rat) (m : A) (i : Ω) :=
  p i * L m i / mass w (fun j => p j * L m j)

/-- H_m 出现在权重和读数两个位置，m 从未从条件算子中删去。 -/
def given (V : Meter) (w : List Ω) (p : Ω → Rat) (L : A → Ω → Rat)
    (X : A → Ω → Rat) (m : A) :=
  V.v (w.map fun i => (posterior w p L m i, X m i))

/-- 在有正先验质量的情形上，查询对所有可能事实给同一正权重。
零权重行无影响。这个条件不提全量、最优性、更新或条件期望。 -/
def Neutral (w : List Ω) (p : Ω → Rat) (L : A → Ω → Rat) :=
  ∀ m, ∃ k : Rat, 0 < k ∧ ∀ i ∈ w, p i ≠ 0 → L m i = k

theorem neutral_mass (w : List Ω) (p l : Ω → Rat) (k : Rat)
    (h : ∀ i ∈ w, p i ≠ 0 → l i = k) :
    mass w (fun i => p i * l i) = mass w p * k := by
  induction w with
  | nil => change (0:Rat) = 0*k; grind
  | cons i w ih =>
    have hi : p i * l i = p i * k := by
      by_cases hp : p i = 0
      · grind
      · rw [h i (by simp) hp]
    have tail := ih (fun j hj => h j (by simp [hj]))
    change p i * l i + mass w (fun j => p j * l j) = (p i + mass w p)*k
    grind

variable {w : List Ω} {p : Ω → Rat} {L : A → Ω → Rat}

theorem posterior_eq (hp : mass w p = 1) (hn : Neutral w p L)
    (m : A) (i : Ω) (hi : i ∈ w) : posterior w p L m i = p i := by
  obtain ⟨k,hk,h⟩ := hn m
  unfold posterior
  rw [neutral_mass w p (L m) k h,hp]
  have he : p i * L m i = p i * k := by
    by_cases hz : p i = 0
    · grind
    · rw [h i hi hz]
  rw [he]
  have h1 : (1:Rat)*k = k := by grind
  rw [h1]
  grind

/-- 统一条件估计。无新证据消去权重上的 m，保留物理读数的自由参数。 -/
theorem given_eq (hp : mass w p = 1) (hn : Neutral w p L)
    (V : Meter) (X : A → Ω → Rat) (m : A) :
    given V w p L X m = avg w p (X m) := by
  unfold given avg
  rw [lmc]
  apply congrArg weighted
  apply List.map_congr_left
  intro i hi
  rw [posterior_eq hp hn m i hi]
end ATI.Reconstruction.EstimateFix.Conditional
