import T19SignalBalance

/-!
# SE-prob 的固定模型片段

表与结果在原四条件的有限非负有理域。两种信号均开放时可以任取内部概率 p。
用概率质量等式约束更新器，数值审查只取 p = 1/2。没有规定读数器的期望公式。
这里没有模拟遭外部证伪后的跨模型修订、信念强度变化或目的放弃。
-/
namespace ATI.FourScore.Signal
open Origin Empirical Revision
variable {V : Reader}

/-- D22 的两格联合表用 joint 给出。D25 在有正概率的信号上用乘法核对。
    未使用 D25 已写入条件期望的那一部分。 -/
structure Model where
  post : Rat → Profile → Profile → Bool → Profile
  update : ∀ p, 0 < p → p < 1 → ∀ X Y, Simple X → Simple Y →
    ∀ s z, post p X Y s z * prob p s = joint p X Y s z

theorem condition (M : Model) {p : Rat} (lo : 0 < p) (hi : p < 1)
    {X Y : Profile} (hx : Simple X) (hy : Simple Y) (s : Bool) :
    M.post p X Y s = posterior p X Y s := by
  have nz := Rat.ne_of_gt (open_support lo hi s).1
  funext z
  unfold posterior
  rw [← M.update p lo hi X Y hx hy s z,Rat.mul_div_cancel nz]

/-- 归一化、开放支持、边际表与两侧条件表都由构造或贝叶斯更新推出。 -/
theorem signal_law (M : Model) {p : Rat} (lo : 0 < p) (hi : p < 1)
    {X Y : Profile} (hx : Simple X) (hy : Simple Y) :
    prob p false + prob p true = 1 ∧
    (∀ s, 0 < prob p s ∧ prob p s < 1) ∧
    (∀ z, joint p X Y false z + joint p X Y true z = mixP p X Y z) ∧
    M.post p X Y false = X ∧ M.post p X Y true = Y := by
  refine ⟨?_,open_support lo hi,marginal p X Y,?_,?_⟩
  · change 1-p+p = 1; grind only
  · rw [condition M lo hi hx hy,bayes lo hi]; rfl
  · rw [condition M lo hi hx hy,bayes lo hi]; rfl

def canonical : Model where
  post := posterior
  update _ lo hi _ _ _ _ s _ := Rat.div_mul_cancel (Rat.ne_of_gt (open_support lo hi s).1)

/-- 对同一轮已审定的两份点读数，排除在所有开放信号下已知会出现的同向合计修正。
    字段分别处理信号后全部结算和还需重估的情形。这是 O-FC 的拟议适用范围。
    D24 的物理评价对象由 PStar.sheetAt 接入，实际使用由决策定理的发令条件约束。 -/
structure SEProb (V : Reader) (M : Model) : Prop where
  settled : ∀ a b : Rat, 0 ≤ a → a ≤ b → ∀ z : Rat, b-a < z →
    Balanced (totalChange V (atom a) (atom b) a b z)
  pending : ∀ X Y, Simple X → Simple Y →
    let u := V.run (M.post (1/2) X Y false)
    let v := V.run (M.post (1/2) X Y true)
    u ≤ v → ∀ z : Rat, v-u < z → Balanced (totalChange V X Y u v z)

theorem audit {M : Model} (h : SEProb V M) : Test V := by
  intro X Y u v rep
  cases rep with
  | settled _ _ ha _ => exact h.settled _ _ ha
  | pending X Y hx hy =>
    have t := h.pending X Y hx hy
    simp only [condition M (by decide +kernel : (0:Rat) < 1/2)
      (by decide +kernel) hx hy] at t
    exact t

theorem realize (M : Model) (h : Test V) : SEProb V M where
  settled a b ha le := h (.settled a b ha (Rat.le_trans ha le)) le
  pending X Y hx hy := by
    simp only [condition M (by decide +kernel : (0:Rat) < 1/2)
      (by decide +kernel) hx hy]
    exact h (.pending X Y hx hy)

theorem seprob_iff (M : Model) :
    SEProb V M ↔ Fold.Fold V ∧ UnitChange V ∧ Fold.ProbabilityMatters V :=
  ⟨fun h => three (audit h),fun t => realize M (test_iff_three.mpr t)⟩

theorem seprob_expected {M : Model} (h : SEProb V M) (xs : Entries) (g : Good xs) :
    V.run (profile xs) = weighted xs := Signal.expected (audit h) xs g

/-- 同一个概率模型可以有两种数值读法。只有一个通过这里的修正检验。 -/
theorem same_model (M : Model) :
    SEProb Witness.expected M ∧ ¬SEProb maxReader M :=
  ⟨realize M compatible,fun h => max_fails_open.2.2 (audit h)⟩

#print axioms signal_law
#print axioms seprob_iff
#print axioms seprob_expected
#print axioms same_model
end ATI.FourScore.Signal
