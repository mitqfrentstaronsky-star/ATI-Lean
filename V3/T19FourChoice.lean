import V3.T19FourScore
import V3.T19LocalAuthority

/-!
# 从本轮评分到选择

V 是已指定的评分程序。display 读取决策模型本轮提供的预测。
ModelLaw 只核对目的量取值的概率质量。计算评分时不读取赢家或比较日志。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.FourChoice
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan
noncomputable section

variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (x : S) (r : PreviewRound S E B X A)
variable {V : ATI.FourScore.Reader} {display : O → T19Closure.Rows}
variable {flags : Flags E A}

/-- 数值型目的直接调用 V。实际输入是主体在 s 对 m 给出的预测表。 -/
def evaluated (goal : PurposeStructure.Purpose M) (read : O → T19Closure.Rows)
    (V : ATI.FourScore.Reader) : Value.Valued M where
  purpose := goal
  value := fun s m => V.run (ATI.FourScore.profile (read (M.predicts s m)))

theorem good_table (d : Law (Chain E)) (f : Chain E → Rat)
    (nn : ∀ C, 0 ≤ f C) : ATI.FourScore.Good (Joint.table d f) := by
  constructor
  · unfold ATI.FourScore.mass Joint.table
    rw [List.map_map]
    exact d.norm
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact ⟨d.pos w hw,nn w.1⟩

/-- 允许失败行。这里没有用 resolved_full。 -/
theorem amount_nn (status : Flags E A) (a : A) (C : Chain E) :
    0 ≤ d10 r status a C := by
  rw [d10_read]
  cases status a C with
  | failed => exact Rat.le_refl
  | succeeded => exact accumulated_nonneg _ _ _ C.positive

/-- 只把 D10 的每行读数代入既有定义。 -/
theorem table_prior (status : Flags E A) (a : A) :
    ATI.FourScore.weighted (Joint.table (records r a) (d10 r status a)) =
      prior r status a := by
  have eq : d10 r status a = fun C => match status a C with
      | .failed => 0
      | .succeeded => Joint.endRead r C := funext (d10_read r status a)
  rw [eq] <;> rfl

/-- 主体自己的分布与 D10 的读数分布已对齐时，原单位评分被四项条件唯一确定。 -/
theorem score_eq (h : ATI.FourScore.Four V)
    (law : Subdivision.ModelLaw (M := M) x r display flags)
    {a : A} (ha : M.present x a) :
    V.run (ATI.FourScore.profile (display (M.predicts x a))) = prior r flags a := by
  have e : ATI.FourScore.profile (display (M.predicts x a)) =
      ATI.FourScore.profile (Joint.table (records r a) (d10 r flags a)) :=
    funext (law a ha)
  rw [e,ATI.FourScore.unique_value h _ (good_table _ _ (amount_nn r flags a)),
      table_prior]

/-- 原评分表作为实参给出。atInput 核对数值与本轮程序输出一致。仅凭此等式无法证明调用曾经发生。
    对不在菜单中的手段不作任何限制。 -/
theorem actual_choice (h : ATI.FourScore.Four V)
    (law : Subdivision.ModelLaw (M := M) x r display flags)
    (g : Value.Valued M)
    (atInput : ∀ m, M.present x m →
      g.value x m = V.run (ATI.FourScore.profile (display (M.predicts x m))))
    (dom : AdvanceDefinition.Conforms g.general x) {c : A} (sel : M.selected x c) :
    (∀ m, M.present x m → g.value x m = prior r flags m) ∧
      Value.Represents g.general x (prior r flags) ∧
      GeneralChoice.Top (M.present x) (prior r flags) c := by
  have eq (m : A) (hm : M.present x m) : g.value x m = prior r flags m :=
    (atInput m hm).trans (score_eq x r h law hm)
  have rep : Value.Represents g.general x (prior r flags) := by
    intro a b ha hb
    change (g.value x b < g.value x a ↔ prior r flags b < prior r flags a)
    rw [eq a ha,eq b hb]
  exact ⟨eq,rep,((Value.conforms_iff rep).mp dom).2 c sel⟩

/-- 直接构造的数值目的自动满足输入连接。D7 只用于发令的最后一步。 -/
theorem built_choice (h : ATI.FourScore.Four V)
    (law : Subdivision.ModelLaw (M := M) x r display flags)
    (goal : PurposeStructure.Purpose M)
    (dom : AdvanceDefinition.Conforms (evaluated goal display V).general x)
    {c : A} (sel : M.selected x c) :
    GeneralChoice.Top (M.present x) (prior r flags) c :=
  (actual_choice x r h law (evaluated goal display V) (fun _ _ => rfl) dom sel).2.2

/-- 已有一般目的的接口。bind 只把推进关系接到主体实际采用的 V。
    不预设 V 的数值或任何候选的相对名次。 -/
theorem own_order (h : ATI.FourScore.Four V)
    (law : Subdivision.ModelLaw (M := M) x r display flags)
    {g : AdvancePurpose M}
    (bind : Value.Represents g x
      (fun a => V.run (ATI.FourScore.profile (display (M.predicts x a))))) :
    Value.Represents g x (prior r flags) := by
  intro a b ha hb
  rw [← score_eq x r h law ha,← score_eq x r h law hb]
  exact bind a b ha hb

/-- 只有扩展到完整 P* 窗口结论时才接回项目既有的已闭合记录解释、
    共同前缀、计量区块及其关于余量的定理。没有断言所选项余量等于零。 -/
theorem t19_window_four (R : RootReadout S G I P E) (w : ATI.PStarWindow.Window A)
    (gs : G → AdvancePurpose M) (read : S → O) (star : G)
    (ad : AdoptedJoint R gs read x star)
    (h : ATI.FourScore.Four V)
    (law : Subdivision.ModelLaw (M := M) x r display resolved)
    (bind : Value.Represents (gs star) x
      (fun a => V.run (ATI.FourScore.profile (display (M.predicts x a)))))
    (base : ∀ a, M.present x a → mean (records r a) (fun C => Q C r.start) = w.past)
    (meas : Measured (M := M) x r w)
    (dom : AdvanceDefinition.Conforms (gs star) x) {c : A} (sel : M.selected x c) :
    R.N.ought R.x (jointContent R) ∧
    BoundEquivalenceGoal R r gs read x star ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    GeneralChoice.Top (M.present x) (Joint.total r) c ∧
    (∀ K, w.b (M.present x) ≤ K → GeneralChoice.Top (M.present x) (w.q K) c) ∧
    (∀ m, M.present x m → forecastRemaining R r c ≤ forecastRemaining R r m) := by
  have rep := own_order x r h law bind
  have top := ((Value.conforms_iff rep).mp dom).2 c sel
  have total (m : A) : prior r resolved m = Joint.total r m := by
    apply prior_eq
    intro z _ _ bad
    rw [resolved_full] at bad
    contradiction
  have window (m : A) (hm : M.present x m) :
      w.q (w.B (M.present x)) m = prior r resolved m :=
    (total_eq x r w meas hm (base m hm)).trans (total m).symm
  have gain (a b : A) (ha : M.present x a) (hb : M.present x b) :
      prior r resolved a - prior r resolved b = ascent R r a - ascent R r b := by
    have e := window_diff R x r w meas (w.b_le_B (M.present x)) ha hb
    rw [window a ha,window b hb] at e
    exact e
  have goal : BoundEquivalenceGoal R r gs read x star := by
    apply (adopted_equivalence_iff R r gs read x star ad).mpr
    intro a b ha hb
    rw [rep a b ha hb]
    have e := gain a b ha hb
    rw [ascent_eq,ascent_eq] at e
    grind only
  refine ⟨Identity.source R,goal,top,⟨top.1,?_⟩,?_,?_⟩
  · intro m hm
    rw [← total m,← total c]
    exact top.2 m hm
  · intro K cover
    refine ⟨top.1,?_⟩
    intro m hm
    have e := w.windowDiff (M.present x) cover (w.b_le_B (M.present x)) hm top.1
    rw [window m hm,window c top.1] at e
    have le := top.2 m hm
    grind only
  · intro m hm
    have e := gain m c hm top.1
    unfold ascent at e
    have le := top.2 m hm
    grind only

#print axioms score_eq
#print axioms actual_choice
#print axioms built_choice
#print axioms own_order
#print axioms t19_window_four
end
end ATI.Reconstruction.HistoricalReversal.Process.FourChoice
