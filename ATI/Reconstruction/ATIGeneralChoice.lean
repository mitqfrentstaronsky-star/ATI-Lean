/- T19 阅读指引 · D7 的两层要求。在给定评分上，Uses 追踪生成命令的调用，Top 描述无可行项严格胜过它。前者用于 L-FIX，后者用于选择结论。 -/
import Std

/-! # 一般目的的支配与规则引用
固定一次比较的可行表征集 Γ 和评分 v。目的内容如何形成 v 留给具体理论。
这里用有理分数，允许平局。此模块不导入目的量、概率、窗口或 P*。 -/
namespace ATI.Reconstruction.GeneralChoice
variable {A : Type} {Γ : A → Prop} {v : A → Rat} {a c : A}
  {G : (A → Rat) → A}

def Top (Γ : A → Prop) (v : A → Rat) (a : A) :=
  Γ a ∧ ∀ b, Γ b → v b ≤ v a

/-- 单次选择满足 D7 的序约束。单看行为不能反推出规则曾被调用。 -/
def Governed (Γ : A → Prop) (v : A → Rat) (a : A) :=
  Γ a ∧ ¬ ∃ b, Γ b ∧ v a < v b

theorem governed_iff_top : Governed Γ v a ↔ Top Γ v a := by
  unfold Governed Top
  grind

/-- T-DOM。每个情境可以有自己的可行集和评分。 -/
theorem dominates_iff {S : Type} (rep : S → A → Prop) (score : S → A → Rat)
    (π : S → A) :
    (∀ s, Governed (rep s) (score s) (π s)) ↔ ∀ s, Top (rep s) (score s) (π s) :=
  forall_congr' fun _ => governed_iff_top

/-- 规范最优项可以任取。实际受支配的选择与它同分。 -/
theorem actual_optimal (ha : Governed Γ v a) (hc : Top Γ v c) :
    Top Γ v a ∧ v a = v c := by
  have h := governed_iff_top.mp ha
  have p := h.2 c hc.1
  have q := hc.2 a h.1
  exact ⟨h, by grind⟩

/-- 实际调用给定选择器，包括同一平局处理。该记录不要求输出本身最优。 -/
inductive Uses (G : (A → Rat) → A) (v : A → Rat) : A → Prop
  | applyScore (w : A → Rat) (formed : w = v) : Uses G v (G w)

theorem same_command (h : Uses G v a) : a = G v := by
  cases h with
  | applyScore w hw => rw [hw]

/-- 先替换命令，再读取任何固定动力学的输出。无需证明评分与读数同序。 -/
theorem same_output {Y : Type} (run : A → Y) (h : Uses G v a) :
    run a = run (G v) := congrArg run (same_command h)

/-- 支配包含两个可分开检验的要求。引用用于识别命令，序约束用于证明最优。 -/
theorem dominance (use : Uses G v a) (order : Governed Γ v a) :
    a = G v ∧ Top Γ v a ∧ Top Γ v (G v) := by
  have ha := governed_iff_top.mp order
  exact ⟨same_command use, ha, (same_command use) ▸ ha⟩
end ATI.Reconstruction.GeneralChoice
