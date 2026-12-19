import V3.HistoricalReversal
import ATI.Reconstruction.D7Action

/-! # P* : O(U 尽可能下降直至 0) — 定义阶段

沿用 HistoricalReversal 的 SR/D16、联合规范、实际历史和前瞻物理读数。
本模块只补定义和待证命题的类型；不输入保序性，不新增公理，不修改原仓。

旧 Normative.Claim 仅有 State → Prop。完整前瞻规范还要表达手段之间的
规范推进方向；不能把后者当成终端条件已经蕴含的结论。
-/
namespace ATI.Reconstruction.HistoricalReversal.ForwardDefinition
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
noncomputable section
variable {S G I P E B X Act : Type}

/-- 完整目的规范的两项内容：事实实现条件，以及同轮前瞻推进关系。
    better m n 表示 m 相对于 n 是严格较好的规范推进。
    这里不规定 better 从何而来；本模块最终要证明的正是两个构造的等价。 -/
structure ForwardNorm (S Act : Type) where
  completion : Normative.Claim S
  better : Act → Act → Prop

/-- 同一决策轮内、同一表征域中的完整规范等价。
    不是仅比较事实终点，也不要求两个评分使用相同数值编码。 -/
def EquivalentOn (represented : Act → Prop)
    (J K : ForwardNorm S Act) : Prop :=
  Normative.Equivalent J.completion K.completion ∧
  ∀ m n, represented m → represented n → (J.better m n ↔ K.better m n)

/-- 已形成的可行手段表中，不存在规范上严格更好的手段。
    这是“尽可能”的局部合规语义，不是实际发令或实际成功的定义。 -/
def LocalCompliance (N : ForwardNorm S Act) (represented : Act → Prop)
    (m : Act) : Prop :=
  represented m ∧ ¬ ∃ n, represented n ∧ N.better n m

/-- 完整事实历史中的联合实现要求。原有 Eligible 包含后来持有的
    事实可能根目的；不把未发生的试评结果加入事实历史。 -/
def jointContent (R : RootReadout S G I P E) : Normative.Claim S :=
  HistoricalRoots.JointRealization R.A
    (HistoricalClosure.achievementSpan R.context) R.stateAt R.horizon

/-- 记录已生成目的的独立接纳及联合内容身份。
    不把“生成能力”定义成已经完成接纳，也不宣称接纳已证明支配。 -/
def IndependentJointAdoption (R : RootReadout S G I P E)
    (content : G → Normative.Claim S) (y : S) (star : G) : Prop :=
  R.A.root y star ∧ Normative.Equivalent (content star) (jointContent R)

/-- 原联合目的的前瞻形式。sourceBetter 是原目的的推进关系，
    必须在之后从 SR、D16(ii) 与联合结构中识别，不以 U 的排序定义它。
    此处也不把各旧独立根目的行动约束再次合取。 -/
def jointV (R : RootReadout S G I P E)
    (sourceBetter : Act → Act → Prop) : ForwardNorm S Act where
  completion := jointContent R
  better := sourceBetter

/-- 原 D7 关系的读取接口：可供之后将 jointV 与实际持有的目的连接。
    不声称任意 Goal 或任意 dom 就是 P*。 -/
def sourceDirection {Out : Type} {goal : D7Action.Goal Out}
    {decision : D7Action.Decision Act Out}
    (dom : D7Action.PurposeDominance goal decision) : Act → Act → Prop :=
  dom.advances

/-- 实际历史中的推进，由原物理规范分项给出，不按任意 V 反构 O。 -/
def historicalBetter (R : RootReadout S G I P E) (a b : S) : Prop :=
  GoalOrder.incl id (factor R) b a ∧ ¬ GoalOrder.incl id (factor R) a b

/-- 同一轮的原物理读数。R 固定事实规范对象；i,n 固定此次比较的切片。
    不要求所有试评有相同事件、相同模拟全量或相同结果。
    i,n 相同本身不证明物理窗口/计量语义一致；该核对留在原模型层。 -/
structure PreviewRound (S E B X Act : Type) where
  meter : Meter
  background : Law B
  base : B → S
  kernel : B → Act → Law X
  history : Act → B → X → Chain E
  start : Nat
  length : Nat
  represented : Act → Prop

/-- 同一个现实起点上的预计未实现量。复用 balanceAt，不重新估计事实 F。
    这是有符号前瞻读数；不定义为候选历史自身的 U，也不截断在 0。 -/
def forecastRemaining (R : RootReadout S G I P E)
    (r : PreviewRound S E B X Act) (m : Act) : Rat :=
  balanceAt R r.meter r.background r.base r.kernel r.history r.start r.length m

/-- V 的候选构造：O(U 尽可能下降直至 0)。
    “直至 0”是事实终端；“尽可能下降”比较同轮的前瞻余量。
    不要求一次手段达到 0，也不因主体表征了未发生的结果就扩大事实全量。
    这是待证等价式右侧的定义，不是对 jointV 的定义性改写。 -/
def descentV (R : RootReadout S G I P E)
    (r : PreviewRound S E B X Act) : ForwardNorm S Act where
  completion := fun y => rootRemaining R y = 0
  better := fun m n => forecastRemaining R r m < forecastRemaining R r n

/-- 原有 joint_zero 对应的终端子命题。 -/
def TerminalGoal (R : RootReadout S G I P E) : Prop :=
  Normative.Equivalent (jointContent R) (fun y => rootRemaining R y = 0)

/-- 真正待证的前瞻子命题：不能仅从 TerminalGoal 读取此结论。 -/
def DirectionGoal (R : RootReadout S G I P E)
    (r : PreviewRound S E B X Act) (sourceBetter : Act → Act → Prop) : Prop :=
  ∀ m n, r.represented m → r.represented n →
    (sourceBetter m n ↔ forecastRemaining R r m < forecastRemaining R r n)

/-- 最终等价性命题的精确类型。这里只声明要证明什么，未证明或假设它。 -/
def EquivalenceGoal (R : RootReadout S G I P E)
    (r : PreviewRound S E B X Act) (sourceBetter : Act → Act → Prop) : Prop :=
  EquivalentOn r.represented (jointV R sourceBetter) (descentV R r)

end
end ATI.Reconstruction.HistoricalReversal.ForwardDefinition
