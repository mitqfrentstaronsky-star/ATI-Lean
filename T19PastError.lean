import T19SameQuantity
import T19FailureExample

/-!
# 在相同生成时刻、计权和事件时间下，区分过去记录与事实过去

hist 是独立给出的事件表。它只用于事后核验，不出现在原决策的生成中。
比较两份记录时明确固定预测 f，不把记录诱发的重新预测算作共同平移。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.SameQuantity
open ForwardDefinition AdvanceDefinition LocalDecision Coupling
open ATI.FourScore.Origin T19Closure EstimateFix.Conditional
noncomputable section
variable {S G E A : Type}
abbrev Record (E : Type) := {l : List E // l.Nodup}
variable (D : Data S G E) (f : A → Law (Row E)) (hist : Record E)

def withPast : Data S G E := {D with observed := hist.val, unique := hist.property}
def discrepancy := pastMass (withPast D hist) - pastMass D

theorem gap_invariant (k : Nat) (hk : D.now ≤ k) (m n : A) :
    raw (withPast D hist) f k m - raw (withPast D hist) f k n =
    raw D f k m - raw D f k n :=
  (record_error_cancels D f (withPast D hist) rfl rfl rfl k hk m n).symm

/-- 共同记录平移不只保持给定 k 的比较，还保持最小前沿。 -/
theorem front_invariant (ms : List A) :
    frontAt (withPast D hist) f ms = frontAt D f ms := by
  have eq (H : Nat) : frontAt (withPast D hist) f ms ≤ H ↔ frontAt D f ms ≤ H := by
    rw [physical_front,physical_front]
    constructor
    · rintro ⟨hn,steady⟩
      refine ⟨hn,?_⟩
      intro m n hm hn' i hi
      have hi' : D.now ≤ i := Nat.le_trans hn hi
      rw [← gap_invariant D f hist _ (Nat.le_succ_of_le hi'),
          ← gap_invariant D f hist _ hi']
      exact steady m n hm hn' i hi
    · rintro ⟨hn,steady⟩
      refine ⟨hn,?_⟩
      intro m n hm hn' i hi
      have hi' := Nat.le_trans hn hi
      rw [gap_invariant D f hist _ (Nat.le_succ_of_le hi'),
          gap_invariant D f hist _ hi']
      exact steady m n hm hn' i hi
  exact Nat.le_antisymm ((eq _).mpr (Nat.le_refl _)) ((eq _).mp (Nat.le_refl _))

theorem window_invariant (ms : List A) (old : Nat) :
    endAt (withPast D hist) f ms old = endAt D f ms old := by
  unfold endAt
  rw [front_invariant]

variable (actual : Row E)

/-- 事实过去和记录过去分开时，事实误差多出一项共同偏移。 -/
theorem actual_error (k : Nat) (hk : D.now ≤ k) (c : A) :
    massAt (withPast D hist) k actual - raw D f k c = discrepancy D hist +
      (laterMass D k actual - mean (f c) (laterMass D k)) := by
  have e := error_future_only D f actual k hk c
  rw [split D k hk] at e
  rw [split (withPast D hist) k hk]
  have same : laterMass (withPast D hist) k actual = laterMass D k actual := rfl
  rw [same]
  unfold discrepancy
  grind only

theorem future_only_iff (k : Nat) (hk : D.now ≤ k) (c : A) :
    (massAt (withPast D hist) k actual - raw D f k c =
      laterMass D k actual - mean (f c) (laterMass D k)) ↔
    pastMass (withPast D hist) = pastMass D := by
  rw [actual_error D f hist actual k hk c]
  unfold discrepancy
  constructor <;> grind only

theorem error_bound (k : Nat) (hk : D.now ≤ k) (c : A) (a s δ : Rat)
    (pastBound : -δ ≤ discrepancy D hist ∧ discrepancy D hist ≤ δ)
    (range : ∀ i ∈ (f c).rows, a ≤ laterMass D k i.1 ∧ laterMass D k i.1 ≤ a + s)
    (admits : a ≤ laterMass D k actual ∧ laterMass D k actual ≤ a + s) :
    -(δ+s) ≤ massAt (withPast D hist) k actual - raw D f k c ∧
      massAt (withPast D hist) k actual - raw D f k c ≤ δ+s := by
  have r := mean_range (f c) (laterMass D k) a s range
  rw [actual_error D f hist actual k hk c]
  constructor <;> grind only

open FailureExample
/-- 沿用 9/6 例。过去多记了 1，预测和实际的后续均为 8。
    去掉这一笔后是 8/5，差仍为 3，事实误差为 -1。局部失败的 8 完整计入。 -/
theorem nine_six :
    let hist : Record Nat := ⟨[],by decide⟩
    let real := withPast d hist
    raw d FailureExample.f 2 true = 9 ∧ raw d FailureExample.f 2 false = 6 ∧
    raw real FailureExample.f 2 true = 8 ∧ raw real FailureExample.f 2 false = 5 ∧
    laterMass d 2 loseNine - mean (FailureExample.f true) (laterMass d 2) = 0 ∧
    massAt real 2 loseNine - raw d FailureExample.f 2 true = -1 ∧
    loseNine.status = .failed := by
  decide +kernel

/-- 若纠正记录也改变预测，原来的共同平移推论不适用。 -/
theorem reforecast :
    let real := withPast d ⟨[],by decide⟩
    let g := fun a : Bool => FailureExample.f (!a)
    raw d FailureExample.f 2 false < raw d FailureExample.f 2 true ∧ raw real g 2 true < raw real g 2 false := by
  decide +kernel

#print axioms window_invariant
#print axioms actual_error
#print axioms future_only_iff
#print axioms error_bound
#print axioms nine_six
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.SameQuantity
