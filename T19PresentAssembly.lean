import T19OutcomeBridge
import T19ScopeBridge

namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open T19Closure Coupling LocalDecision
open ATI.FourScore.Empirical
noncomputable section
variable {S G I P E A O : Type} {M : PurposeStructure.Model S A O}
variable (D : Data S G E) (ms : List A) (W : Meter) (x : S)
variable {gs : G → AdvancePurpose M} {read : S → O} {star : G}
  {J : ContentReflection.Reflection S G} {V : ATI.FourScore.Reader}

/-- 完整范围的命题需要在全范围有证据。此处明确检查实际的有向比较记录。
    局部模型本身不需要全局满足态。TargetMatch 只在回接目标身份时进入。 -/
theorem t19_link (R : OpenHistory.OpenRoot S G I P E)
    (target : OpenHistory.TargetMatch R x gs read star J)
    (decode : O → Law (Row E)) (old : Nat)
    (menu : ∀ m, M.present x m ↔ m ∈ ms)
    (calls : G → G → Prop) (log : List (A × A))
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (src : supported D (beliefs M x decode) calls V
      (endpoint D (beliefs M x decode) ms old) (M.present x) log ((gs star).advances x) id)
    (veto : supported D (beliefs M x decode) calls V
      (endpoint D (beliefs M x decode) ms old) (M.present x) log ((gs star).advances x) Not)
    (checked : ∀ m n, m ∈ ms → n ∈ ms → tested log m n) :
    let pred := beliefs M x decode
    let H := endpoint D pred ms old
    let r := view D pred W x (M.present x) H
    EquivalentOn (M.present x) (SourceV (gs star) read x)
       (adjusted D pred W x (M.present x) H R) ∧
    (OpenHistory.OpenGoal R x r gs read star ↔
      ∀ m n, M.present x m → M.present x n →
        (expected D pred H n < expected D pred H m ↔ raw D pred H n < raw D pred H m)) ∧
    ((∀ m n, M.present x m → M.present x n → loss D pred H m = loss D pred H n) →
      OpenHistory.OpenGoal R x r gs read star) := by
  let pred := beliefs M x decode
  let H := endpoint D pred ms old
  have compare (m n : A) (hm : M.present x m) (hn : M.present x n) :
      (gs star).advances x m n ↔ expected D pred H n < expected D pred H m := by
    have ord := ranked (observedTape D) (plain (observedTape D)) calls
      (local_accurate _ (fun _ => 0)) (menu := M.present x) (done := tested log)
      (rel := (gs star).advances x) (score := score D pred V H)
      src veto hm hn (checked m n ((menu m).mp hm) ((menu n).mp hn))
    rw [score_faithful D pred fold units resp,score_faithful D pred fold units resp] at ord
    exact ord
  have pair := bridge D pred W x H R target (now_le_end D pred ms old) compare
  exact ⟨pair.1,pair.2,fun same =>
    pair.2.mpr (equal_loss_order D pred (M.present x) H same)⟩

/-- 接回原类型的 BoundEquivalenceGoal。这里只是兼容性入口，新的决策层不用这个类型。
    共同损失可以非零。全成功为它的充分条件。 -/
theorem t19_bound_now (R : RootReadout S G I P E)
    (target : OpenHistory.TargetMatch (OpenHistory.forget R) x gs read star J)
    (decode : O → Law (Row E)) (old : Nat)
    (menu : ∀ m, M.present x m ↔ m ∈ ms)
    (calls : G → G → Prop) (log : List (A × A))
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (src : supported D (beliefs M x decode) calls V
      (endpoint D (beliefs M x decode) ms old) (M.present x) log ((gs star).advances x) id)
    (veto : supported D (beliefs M x decode) calls V
      (endpoint D (beliefs M x decode) ms old) (M.present x) log ((gs star).advances x) Not)
    (checked : ∀ m n, m ∈ ms → n ∈ ms → tested log m n)
    (common : ∀ m n, M.present x m → M.present x n →
       loss D (beliefs M x decode) (endpoint D (beliefs M x decode) ms old) m =
       loss D (beliefs M x decode) (endpoint D (beliefs M x decode) ms old) n) :
    let pred := beliefs M x decode
    let H := endpoint D pred ms old
    BoundEquivalenceGoal R (view D pred W x (M.present x) H) gs read x star :=
  (t19_link D ms W x (OpenHistory.forget R) target decode old menu calls log fold units resp
    src veto checked).2.2 common

#print axioms t19_link
#print axioms t19_bound_now
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound
