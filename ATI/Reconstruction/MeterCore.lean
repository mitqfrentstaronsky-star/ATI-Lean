import Std
namespace ATI.Reconstruction.T19Closure

abbrev Rows := List (Rat × Rat)
def weighted (xs : Rows) : Rat := (xs.map fun z => z.1 * z.2).sum
def massAt (xs : Rows) (x : Rat) : Rat :=
  ((xs.filter fun z => z.2 == x).map Prod.fst).sum

/-- 对有限有理数行表的估计器。empty 给空表的值，certain 校准确定量，
scale 按概率缩放单行，append 合并行表，invariant 保持同分布重标记与拆分的估计。 -/
structure Meter where
  v : Rows → Rat
  empty : v [] = 0
  certain : ∀ x, v [(1,x)] = x
  scale : ∀ p x, v [(p,x)] = p * v [(1,x)]
  append : ∀ xs ys, v (xs ++ ys) = v xs + v ys
  invariant : ∀ xs ys, (∀ x, massAt xs x = massAt ys x) → v xs = v ys

/-- 单行由 scale 和 certain 化为 p·y，逐行用 append 拆开，最后由 empty 收尾。
因此估计器给出加权和。归一化时它就是期望。本推导无需另用 invariant。 -/
theorem lmc (V : Meter) (xs : Rows) : V.v xs = weighted xs := by
  induction xs with
  | nil => exact V.empty
  | cons z tail ih =>
    obtain ⟨p,x⟩ := z
    change V.v ([(p,x)] ++ tail) = p * x + weighted tail
    rw [V.append, V.scale, V.certain, ih]

variable {A Ω : Type}
def avg (w : List Ω) (p X : Ω → Rat) : Rat :=
  weighted (w.map fun i => (p i, X i))

theorem avg_sub (w : List Ω) (p X Y : Ω → Rat) :
    avg w p (fun i => X i - Y i) = avg w p X - avg w p Y := by
  induction w with
  | nil => change (0 : Rat) = 0 - 0; grind
  | cons i w ih =>
    change p i * (X i - Y i) + avg w p (fun j => X j - Y j) =
      p i * X i + avg w p X - (p i * Y i + avg w p Y)
    grind
end ATI.Reconstruction.T19Closure
