import V3.HistoricalReversalDefinitions
import ATI.Reconstruction.PurposeStructure

/-! # Historical Reversal — advance 的关系与约束（定义阶段）

不改原有 PurposeStructure / D7Action / HistoricalReversal。
原 PurposeStructure.directs 只是必要条件约束。这里把一般目的自己的
advance 关系放入完整手段约束中，并让前瞻规范读取同一个关系。
不将 advance 定义为 U 的排序；这正是下一阶段等价性证明的内容。
-/
namespace ATI.Reconstruction.HistoricalReversal.AdvanceDefinition
open ForwardDefinition
noncomputable section
variable {S G I P E B X Act Out : Type}

/-- 一般目的的完整决策内容：原目标/必要条件与该目的的推进关系。
    advances x m n 表示在状态 x，m 相对 n 是严格较好的推进。
    此处不规定数值尺度，也不要求任意两个手段都可比较。 -/
structure AdvancePurpose (M : PurposeStructure.Model S Act Out) where
  purpose : PurposeStructure.Purpose M
  advances : S → Act → Act → Prop

variable {M : PurposeStructure.Model S Act Out}

/-- 原 D7(a) 必要条件 + D7 的严格推进约束。
    只比较已表征的手段，沿用 D7Action.strict_direction 的比较域。
    不宣称主体已经实际采用此约束，也不宣称实际执行必成功。 -/
def Permits (P : AdvancePurpose M) (x : S) (m : Act) : Prop :=
  M.present x m ∧ P.purpose.directs x m ∧
    ¬ ∃ n, M.present x n ∧ P.advances x n m

/-- 对实际选中手段的规范约束。这里只表示合规，不以合规定义因果支配。 -/
def Conforms (P : AdvancePurpose M) (x : S) : Prop :=
  ∀ m, M.selected x m → Permits P x m

/-- 在同一实际状态，将原目的的必要条件投影到原 D7Action 接口。 -/
def d7Goal (P : AdvancePurpose M) (x : S) : D7Action.Goal Out where
  target := P.purpose.target
  condition := P.purpose.condition x
  necessary := P.purpose.necessary x

/-- 两个原有决策接口描述同一轮表征和同一实际发令。
    这是待核对的接口关系，不是从同名字段自动推出的事实。 -/
def SameDecision (x : S) (D : D7Action.Decision Act Out) : Prop :=
  (∀ m, M.present x m ↔ D.represented m) ∧
  (∀ m, M.present x m → M.predicts x m = D.predicted m) ∧
  (∀ m, M.selected x m ↔ D.selected = m)

/-- 原 D7 支配实例与目的自身的 advance 是否为同一关系。
    此关系供后续核查旧接口，不作为新等价性定理的预设。 -/
def SameAdvance (P : AdvancePurpose M) (x : S)
    (D : D7Action.Decision Act Out)
    (dom : D7Action.PurposeDominance (d7Goal P x) D) : Prop :=
  ∀ m n, M.present x m → M.present x n →
    (dom.advances m n ↔ P.advances x m n)

/-- 事实目标读取和前瞻推进来自同一个目的。
    actualRead 只读取实际状态；Out 是表征的语义域，不是事实分支。 -/
def SourceV (P : AdvancePurpose M) (actualRead : S → Out) (x : S) :
    ForwardNorm S Act where
  completion := fun y => P.purpose.target (actualRead y)
  better := P.advances x

/-- 已生成的独立根目的与联合内容的身份关系。
    仅刻画接纳，不预设 advance 已经等价于未实现量排序。 -/
def AdoptedJoint (R : NoTruncation.RootReadout S G I P E)
    (purposes : G → AdvancePurpose M) (actualRead : S → Out)
    (x : S) (star : G) : Prop :=
  R.A.root x star ∧
  Normative.Equivalent (SourceV (purposes star) actualRead x).completion (jointContent R)

/-- 物理试评与规范试评的表征域是否相同。
    不要求它们与事实历史有相同的事件集合。 -/
def SamePreviewDomain (x : S) (r : PreviewRound S E B X Act) : Prop :=
  ∀ m, M.present x m ↔ r.represented m

/-- P* 的源推进关系与 O(U 尽可能下降直至 0) 的候选关系。
    这是待证命题的类型，而不是 AdvancePurpose 的字段。 -/
def AdvanceEquivalenceGoal (R : NoTruncation.RootReadout S G I P E)
    (r : PreviewRound S E B X Act) (P : AdvancePurpose M) (x : S) : Prop :=
  ∀ m n, M.present x m → M.present x n →
    (P.advances x m n ↔ (descentV R r).better m n)

/-- 在同一个已接纳目的上提出完整规范等价性问题。
    SourceV 不再接受游离的 sourceBetter。 -/
def BoundEquivalenceGoal (R : NoTruncation.RootReadout S G I P E)
    (r : PreviewRound S E B X Act) (purposes : G → AdvancePurpose M)
    (actualRead : S → Out) (x : S) (star : G) : Prop :=
  EquivalentOn (M.present x) (SourceV (purposes star) actualRead x) (descentV R r)

end
end ATI.Reconstruction.HistoricalReversal.AdvanceDefinition
