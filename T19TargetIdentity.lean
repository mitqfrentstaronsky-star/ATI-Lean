import T19PStarDecision

/-!
# 目标身份从联合闭包导出

`TargetMatch` 原有两条：
* content：反思得出的 P* 目标内容 ≡ 满额（amountTarget）；
* own：主体持有目的的目标内容 ≡ 反思得出的 P* 目标内容。

P* 按定义就是联合闭包（`joint R`）。于是：
1. content 是定理：联合闭包 ⟺ 满额（`joint_amount`，由联合闭包本身证出）。
2. 中间的反思内容 J 可以去掉：TargetMatch ⟺ “主体持有目的的内容 ≡ 联合闭包”。
3. 剩下的只是“主体持有的就是 P*”这一句本身，即持有 P* 的意思。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.OpenHistory.Identity
open ForwardDefinition AdvanceDefinition
noncomputable section
variable {S G I P E A O : Type} {M : PurposeStructure.Model S A O}
variable (R : OpenRoot S G I P E) (x : S)
variable {gs : G → AdvancePurpose M} {read : S → O} {star : G}

/-- 规范的反思：P* 的目标内容按定义是联合闭包。其余字段不参与目标身份。 -/
def canon : ContentReflection.Reflection S G where
  targetContent := fun _ => joint R
  recognizes := fun _ _ => True
  step := fun _ _ => True

/-- 只要反思把 P* 的内容定为联合闭包，content 就是定理。 -/
theorem content_of_def {J : ContentReflection.Reflection S G}
    (hdef : J.targetContent star = joint R) :
    Normative.Equivalent (J.targetContent star) (amountTarget R) := by
  intro y
  rw [hdef]
  exact joint_amount R y

/-- 在 P* 的定义下，目标身份恰好等于“持有的目的就是联合闭包”。 -/
theorem match_iff_held {J : ContentReflection.Reflection S G}
    (hdef : J.targetContent star = joint R) :
    TargetMatch R x gs read star J ↔
      Normative.Equivalent (Self.contentOf gs read x star) (joint R) := by
  constructor
  · intro h y
    have e := h.own y
    rw [hdef] at e
    exact e
  · intro held
    refine ⟨content_of_def R hdef,?_⟩
    intro y
    rw [hdef]
    exact held y

/-- 不需要任何外加的反思内容：持有联合闭包即给出 TargetMatch。 -/
theorem match_of_held
    (held : Normative.Equivalent (Self.contentOf gs read x star) (joint R)) :
    TargetMatch R x gs read star (canon R) :=
  (match_iff_held R x (J := canon R) rfl).mpr held

/-- 目标判据直接由联合闭包读出：达到持有目的的目标 ⟺ 剩余量为 0。 -/
theorem target_of_held
    (held : Normative.Equivalent (Self.contentOf gs read x star) (joint R)) (y : S) :
    (gs star).purpose.target (read y) ↔ leftU R y = 0 :=
  target_iff R x (match_of_held R x held) y

/-- 反过来，任何满足 TargetMatch 的反思都蕴含“持有的是联合闭包”。
    所以去掉 J 不丢失任何信息。 -/
theorem held_of_match {J : ContentReflection.Reflection S G}
    (h : TargetMatch R x gs read star J) :
    Normative.Equivalent (Self.contentOf gs read x star) (joint R) := by
  intro y
  exact ((h.own y).trans (h.content y)).trans (joint_amount R y).symm

#print axioms content_of_def
#print axioms match_iff_held
#print axioms match_of_held
#print axioms target_of_held
#print axioms held_of_match
end
end ATI.Reconstruction.HistoricalReversal.Process.OpenHistory.Identity

namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open LocalDecision T19Closure Coupling
open ATI.FourScore.Empirical
noncomputable section
variable {S G I X E A O Z : Type} {M : PurposeStructure.Model S A O}
variable {V : ATI.FourScore.Reader} {x : S}
variable (D : Data S G E) (ms : List A) (old : Nat)
  (calls : G → G → Prop) (log : List (A × A))
variable {gs : G → AdvancePurpose M} {read : S → O} {star : G}

/-- t19_star_open 的目标身份前提换成“持有的目的就是联合闭包”。不再出现反思内容 J。 -/
theorem t19_star_held (W : Meter) (R : OpenHistory.OpenRoot S G I X E)
    (held : Normative.Equivalent (Self.contentOf gs read x star) (OpenHistory.joint R))
    (decode : O → Law (Row E)) (menu : ∀ m, M.present x m ↔ m ∈ ms)
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (src : source D (beliefs M x decode) ms old calls log V (M.present x)
      ((gs star).advances x) id)
    (veto : source D (beliefs M x decode) ms old calls log V (M.present x)
      ((gs star).advances x) Not)
    (checked : ∀ m n, m ∈ ms → n ∈ ms → tested log m n) :
    let pred := beliefs M x decode
    let B := endAt D pred ms old
    OpenHistory.OpenGoal R x (view D pred W x (M.present x) B) gs read star :=
  t19_star_open D ms old calls log W R (OpenHistory.Identity.match_of_held R x held)
    decode menu fold units resp src veto checked

#print axioms t19_star_held
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar
