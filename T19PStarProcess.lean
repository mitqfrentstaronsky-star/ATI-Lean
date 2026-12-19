import V3.PStarWindowOnly
import ATI.Reconstruction.Facts

/-!
D8–D10 对哪一个目的取指标？本模块把一般目的和 P* 分开。
第一部分只用“P* 是可能目的”。第二部分实现有限窗口的 L-PCO 解释，
达成内容由累积过程给出，没有额外的手段成功测试、比较序或选中项。
-/
namespace ATI.Reconstruction.StarProcess
open ATI Magnitude WindowOnly
noncomputable section

variable {V E S G I X : Type} (C : Carrier V) (w : E → V)

/-- 按活动标选一部分物理事件。每个事件在分解的右侧恰好出现一次。 -/
theorem split_events (es : List E) (part : E → Bool) :
    total C w es = C.add (total C w (es.filter part))
      (total C w (es.filter (fun e => !(part e)))) := by
  induction es with
  | nil => exact (C.zero_add C.zero).symm
  | cons e es ih =>
    cases h : part e <;> simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true,total]
    · rw [ih,← C.add_assoc, C.add_comm (w e), C.add_assoc]
    · rw [ih, C.add_assoc]

/-- 在同一条历史和 P* 的计量窗口上，局部目标即使不可能，
    这部分事件的物理量仍在 P* 内。不需要把多个目的的 Q 相加。 -/
theorem local_failure (A : Facts.Frame S G I X) (star : G) (possible : Facts.Possible A star)
    (es : List E) (part : E → Bool) :
    Quantity.Q C w .failed (es.filter part) = C.zero ∧
    TargetHistory.Q C w A.history star es =
      C.add (total C w (es.filter part)) (total C w (es.filter fun e => !(part e))) := by
  refine ⟨rfl,?_⟩
  rw [TargetHistory.possible_quantity_full C w A.history star es
    (Facts.possible_has_target_occurrence A star possible)]
  exact split_events C w es part

/-- 有限 L-PCO 的一种具体实现。base 为本次范围已有的下界，ends 为纳入
    该范围的前沿记录。状态给出尚未走到的切口，目标为无待走切口。 -/
def process (base : Nat) (ends : List Nat) : TargetHistory.Frame Nat (Nat → Prop) Unit where
  actual := fun i j => (j = base ∨ j ∈ ends) ∧ i < j
  target := fun _ _ => False

theorem reached_iff (base : Nat) (ends : List Nat) (i : Nat) :
    (process base ends).actual i = (process base ends).target () ↔ Covers base ends i := by
  constructor
  · intro h
    have passed (j : Nat) (hj : j = base ∨ j ∈ ends) : j ≤ i := by
      apply Nat.le_of_not_gt
      intro late
      have bad : (process base ends).actual i j := ⟨hj,late⟩
      rw [h] at bad
      exact bad
    exact ⟨passed _ (Or.inl rfl),fun j hj => passed j (Or.inr hj)⟩
  · intro h
    funext j
    apply propext
    change ((j = base ∨ j ∈ ends) ∧ i < j) ↔ False
    refine ⟨?_,False.elim⟩
    rintro ⟨rfl | mem,late⟩
    · exact (Nat.not_lt_of_ge h.1) late
    · exact (Nat.not_lt_of_ge (h.2 _ mem)) late

theorem first_completion {base tau : Nat} {ends : List Nat} (history : History base ends tau)
    (i : Nat) :
    (process base ends).actual i = (process base ends).target () ↔ tau ≤ i := by
  rw [reached_iff,covers_iff,history_exact history]

/-- 达成判准与手段预测是否兑现无关。有限过程可以暂未完成且依然可能。 -/
theorem possible (base : Nat) (ends : List Nat) :
    TargetHistory.Possible (process base ends) () :=
  ⟨lastOf base ends,(reached_iff _ _ _).mpr (exists_exact base ends).1⟩

theorem not_yet {base i : Nat} {ends : List Nat} (early : i < lastOf base ends) :
    TargetHistory.Unachieved (process base ends) i () ∧
    TargetHistory.outcome (process base ends) () = .succeeded :=
  ⟨⟨possible _ _,fun hit => Nat.not_le_of_gt early
    (covers_iff.mp ((reached_iff _ _ _).mp hit))⟩,
    TargetHistory.possible_outcome _ _ (possible _ _)⟩

/-- 用于外部事实模型。需另证目标的确是这一过程。这里不要求已经
    到达终点、主体知道终点，或任何一个局部任务会成功。 -/
theorem possible_of_content (A : Facts.Frame S G Nat X) (star : G)
    (birth base : Nat) (ends : List Nat) (lower : birth ≤ base)
    (gen : ∀ i, birth ≤ i → A.afterGeneration star i)
    (content : ∀ i, birth ≤ i →
      (A.history.actual i = A.history.target star ↔ Covers base ends i)) :
    Facts.Possible A star := by
  have h := (exists_exact base ends).1
  have le := Nat.le_trans lower h.1
  exact ⟨_,gen _ le,(content _ le).mpr h⟩

/-- 统一的目标判准允许每个手段有不同的物理事件。 -/
theorem full (base : Nat) (ends : List Nat) (es : List E) :
    TargetHistory.Q C w (process base ends) () es = total C w es :=
  TargetHistory.possible_quantity_full C w _ _ _ (possible _ _)

#print axioms local_failure
#print axioms first_completion
#print axioms not_yet
#print axioms possible_of_content
#print axioms full
end
end ATI.Reconstruction.StarProcess
