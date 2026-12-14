# ATI：P* 弱支配审计与事前规范性形式化指导

交付对象：Astra-6 / Lean 工程维护者。依据：Paper II（现行版）及 ATI_Full_Source.txt。配套文件：`WeakDominanceFoundation.lean`。本次仅推进第一阶目的系统，不改物理本体论，不引入第二根规范。

## 1. 目标与禁止事项

证明纯粹弱 P*（只要求最终实际历史达到它自身的 Full Amount）不能凭该要求提供实质性的事前选择约束。先证明其 D7(a)、D7(b) 均无排除作用，再核对 L-DEFR 对真正目的支配功能的要求。不要把“排除弱读法”等同于“已唯一推出最大化”。

- 6 和 9 是选择前的两个条件表征，不是两个实际世界；各自可以被描述为完整的终端结果。实际只发生一个结果。
- 不固定跨手段的共同 F，不引入实现比例、实现程度、嵌套前缀或新的量值充分性公理。
- 不定义 `advances := fun hi lo => q lo < q hi` 来宣称已从 D7 得到数值方向；不从已有 Argmax/SEPClause/F3 结论反推新的 Argmax。
- 不以事后实际发生、χ=1 或 Q=M 推出事前规范已被遵守；不将 ought 当作事实实现。
- 不在旧 D7 的单次决策结构体中强制非空严格关系。普通目的的平局、不可比、唯一可用手段必须保留。

## 2. 原工程接口及依据

| 文件或论文位置 | 现有内容 | 本次用途 |
| --- | --- | --- |
| `D7Action.lean`（导出约 5066–5237 行） | `Goal.necessary`, `Decision`, `Destroys`, `PurposeDominance`, `predicted_achievement_prevents_destruction` | 直接推导必要条件不能排除普遍达成的弱目标 |
| `TargetContentAudit.lean`（约 13555–13625） | `encodedCompletion`, `completion_accepts_six/nine`, `no_equivalence_to_six_rejecting_goal` | 保留 6/9 反例；端点等价不是方向等价 |
| `PurposeStructure.lean`（约 11066–11175） | `governance_iff_selected_preserve_condition`, `reexpress`, `Equivalent` | 原接口仅保持条件；不得声称已编码因果支配 |
| `DecisionTimePossibility.lean`（约 5250 起） | `DecisionEvent`, `DecisionRootFamily`, `PostChoiceHistory`, `ObjectivePossibleAt` | 区分事前信息、合法性描述、事后记录；不把客观可行描述当成实际历史 |
| Paper II D7、L-DEFR（约 176–240 行） | 必要条件；建模、预测、行动方向；允许平局、不完备 | 审核规范约束是否确实参与决策 |
| Paper II D21、L-FTC（约 912–938 行） | 条件所指不具有实际关系性存在；目标须实际实现 | 排除把条件全量当事实量、把认知当达成 |
| Paper II T19（约 468–500 行）、L-PCO（约 821–850 行） | 根目的的规范推导；后验条件 | 区分历史全量等价、目的采用及事前支配；勿循环引用下游方向 |

源代码中 `Goal.necessary` 只表达 target 蕴含 condition。该条件不必是最强必要条件，也不要求充要。所以下述证明对任意合法选取的必要条件成立。

## 3. 第一阶段：已提供的 Lean 参考实现

### 3.1 固定选择前数据

`PreChoice` 仅含 `represented` 和 `predicted`，不含 `selected`、`actual`。同一份事前数据与同一个目的及比较关系可用于不同的选择记录。仅有这样的类型设计还不保证输入没有通过闭包偷读事后变量；需要在工程的状态/决策事件接口验证其来源。

`PureWeakTarget G C := ∀ m, C.represented m → G.target (C.predicted m)`。

此式是纯弱目标在完整终端条件描述上的表达，不是 L-PCO 的结论，更不声称所有真实目的都被所有手段达成。实际结果与预测结果分开。

### 3.2 D7(a)：必要条件不能产生排除

对任意被表征手段 m，弱目标在其预测结果中成立。由 `Goal.necessary` 得到该结果满足全部已经编码的必要条件。直接复用 `D7Action.predicted_achievement_prevents_destruction`。

定理：`weak_no_prerequisite_exclusion`、`universal_target_no_destruction`。

特别地，若“立即终止”是该决策中被表征的合法手段，而且纯弱目标把该终端描述也视为完整，则不能把继续存在作为这个目标自身的必要条件。停止测试是一个逻辑模型，不主张任何实际主体都具有立即终止或继续积累的能力。

### 3.3 D7(b)：弱预测不产生严格约束

只说“目标总是成立”还不足以证明任意 `advances` 为空，因为它是原结构中的自由字段。`CompletionOnly` 明确表达被审计的纯弱解释：严格比较只取决于是否各自完成；相同完成状态不能产生严格比较。此项是弱语义的前提，不是从 D7 或 D10 推出的新公理。

利用每个被表征手段均完成，得到 `weak_no_comparison`。

### 3.4 合并：事前容许集合没有改变

`Admits` 同时表达 represented、condition 和不存在严格优先的手段。定理：

```
weak_admits_iff_represented : Admits G C advances m ↔ C.represented m
```

`weak_no_constraint_effect` 得出不存在被该目的排除的表征手段。

`weakD7AnySelection` 更强：保持 G、C 和 advances 不变，为任意 represented 的 m 构造旧 `PurposeDominance` 证书，实际结果作为独立参数传入。证书能被构造不代表真实持有目的。

`weak_constraint_channel_inert`：若决策机制通过容许集合这一通道接收目的约束，弱目的加入前后通道输入外延相同，因此输出相同（固定其余输入）。这是一个有明确机制前提的条件定理，而非对任意物理系统的因果结论。可以作为后续 L-DEFR 实现的基础。

## 4. 反例及验收要求

| 测试 | 必须得到的结果 |
| --- | --- |
| `sixNineBothAdmitted` | 旧全量目标容许 6、9；禁止删改此反例 |
| `stop_no_justified_prerequisite_rejection` / `stop_admitted` | 在停止可行且其终端表征完成弱目标的条件下，任何由该目标推出的必要条件均不能排除停止；纯弱选择亦不能排除它 |
| `weakD7AnySelection` | 同一事前数据可为任一表征选择生成旧 D7 证书；揭示现有接口不足 |
| `threshold_rejects_zero` / `threshold_accepts_six/nine` | 非空规范约束仍不推出最大化；阈值反例保留 |
| 普通车站目的（第二阶段） | 不因实际路线 5 公里大于 2 公里而强制绕远 |
| 平局、不可比、单一合法手段（第二阶段） | 不误判为没有目的 |
| 预测与实际不一致（第二阶段） | 仍可事前遵守规范但事实未实现；不得推 ought ⇒ χ=1 |

## 5. 第二阶段：真正的 L-DEFR 审计，而非补公理

在现有 `PurposeStructure.Model` 与 `D7Action.Decision` 之间建立选择前读入、预测、行动方向的接口。首先查清 `present`、`predicts`、`selected` 是否实际连接，以及 `Governs` 是否仅为事后外延检查（当前源码明确说明是后者）。形式化目的所提供的具体输入如何传递到决策规则。可以先处理仅通过容许集合约束的机制；第一阶段已经证明该机制下纯弱约束不改变输入。

必须区分：

1. 机制读取或计算了一个目的表征；
2. 目的为选择提供可检验的规范约束；
3. 该约束在当前决策中实际上排除了某个手段。

第 3 项不是每次决策的必要条件；第 1 项不能独立证明第 2 项。现有 L-DEFR/D7 并未明确给出可推导的跨情境非空见证。若形式化需要新增关于目的规范作用的定义条款，应当提交给作者论证，不得把待证命题直接作为 `PreChoiceAdvancement.nonvacuous` 或新 axiom 使用，然后宣称从原文推出。

具体下一目标：从同一目的的事前规范约束、实际实现要求及 L-DEFR 的机制定义，判断是否能排除「在全部相关情境中都不产生任何规范约束」的目的解释。若不能从当前接口导出，给出反模型或缺失前提，而不是改名后重复结论。即使能排除，也不要推出某一情境必须有严格比较。

## 6. 第三阶段：T19 的独立方向证明义务

保留 T19 第 4 步的历史全量等价，以及 D16(ii) 的目的采用。检查其规范命题是否只由实际历史闭合谓词构成；若是，`TargetContentAudit` 已给出反例。不能以规范语句的语法或单一历史闭合事实冒充事前约束。

D21 的本体论只排除赋予未实现条件所指以事实量；它不排除以认知估计对多个条件作比较，故二难写法 A 应明确限于把条件全量当作事实量的解释。纯弱的认识论版本由第一阶段审计，而不是由 D21 单独排除。

重新审查 T19 的目的集合：实际 `Ppos` 与决策时主体所表征的可能目的不可自动等同；T19 的联合实现范围不能因所选行动而回填。可使用 `DecisionTimePossibility` 的事件索引做对照，但不能无证明地把客观可行性等同 D8 的事实可能性。对 P* 与其他可能目的的关系，区分 D11 不互斥与 D12 竞争，不假定任何可行目的都要求被同时选择。

尚需独立证明为什么一个真正由 T19 生成的根目的排除 6（在 9 可行且预测准确等适当条件下）。非空性只排除完全空的解释；阈值反例仍在。禁止在这一步引用依赖方向桥接的 `PolicyValueFidelity.improvement_advances`、`SEPClause.ought_use_judgment`、F3 或 T19-FP-Prior 作为独立依据。任何候选证明都需列出实际依赖。

概率与期望暂缓：先跑通确定性 6/9。再研究估计算子的表示与 D24 的一致条件；禁止从 L-PCO 推出每个候选条件下 χ=1。最后才连接实际 D7 选择规则。

## 7. 集成及验证

将 `WeakDominanceFoundation.lean` 放入 `ATI/Reconstruction/`。在 `ATI/Reconstruction.lean` 中加入：

```lean
import ATI.Reconstruction.WeakDominanceFoundation
```

保留 `WeakDominanceAudit.lean` 与 `TargetContentAudit.lean`（如已导入旧审计，请勿覆盖）。新模块只依赖 `ATI.Reconstruction.D7Action`，无需旧审计文件已进入工程。先在仓库指定工具链及依赖齐备的环境执行：

```bash
lake env lean ATI/Reconstruction/WeakDominanceFoundation.lean
lake build
```

构建后临时添加 `#print axioms` 检查 `weak_admits_iff_represented`、`weakD7AnySelection`、`weak_constraint_channel_inert` 和三个阈值/停止测试；区分 Lean 标准逻辑公理（如 propext）与任何新增领域公理。文本扫描只是辅助，不代替内核检查。不要用 `sorry`、`admit` 或临时 axiom 修补失败。

请回报：编译器/Mathlib 版本，逐模块和全工程结果，改动 diff，逐条失败原因，实际依赖，哪些为条件定理/反模型/定义展开，是否真正证明 L-DEFR 的非空规范性。若第二阶段失败，保留第一阶段已验证结果。

## 8. 本次交付边界

参考代码依据当前导出源码编写；名称与相关类型已静态核对。当前环境没有 Lean/Lake，未内核验证，未改动原仓库，也没有修改论文正式文本。第一阶段仅审计纯弱读法、旧接口的约束空性，并给出一个受限机制下的无作用证明。L-DEFR 的一般性非空结论及强支配唯一性仍待证。没有加入新的根规范、数值排序或共同事实 F。
