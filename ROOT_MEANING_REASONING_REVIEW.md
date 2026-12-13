# 根目的解释、信念和推理

## target_agrees

`PurposeT19.RootMeaning.target_agrees` 是通用解释接口的证明义务。
`PurposeModel.meaning` 已在一个具体模型中实现该字段，但该模型直接共用
StandingModel 的目标内容，不是任意主体表征正确性的证明。

`PurposeMeaningAudit.purpose_fields_do_not_ensure_root_agreement` 给出反例：
旧 Purpose 的全部字段成立，仍不足以得到历史根目的目标对应。
因此不能删除该前提后期待原接口自动证明它。

待用户确认的改法：根目的直接引用同一个事实达成目标，另存可错的信念。
这会消除重复目标的对齐义务；不会把信念正确性一起定义成真。

## destroys

`numeric_excludes_root_destroyer` 是条件性排除定理。
`PurposeMeaningAudit.target_failure_does_not_prove_destruction` 证明，
目标失败可以与必要条件成立同时发生。
`existing_witness_has_no_predicted_root_destroyer` 证明当前 PurposeModel
实例的所有预测都满足必要条件，因此该实例不能提供排除所需的 destroyer。

需要具体行动的预测内容和具体根目的条件才能证明破坏；
不能仅由量较小、目标失败或主体相信它失败来推出。

## 信念和推理

新增 `BeliefReasoning`，提供原子命题、合取、蕴含、否定（蕴含假）、
信念列表、有限推导和有证明记录的信念更新。
推理规则为取前提、合取引入/消去、蕴含消去；不声称完备逻辑系统。
不假定信念全真、不假定主体推出所有可推出结论。

已证明：如果所用前提为真，这些推理规则保真；记录推理会将结论加入信念；
存在内容为假的信念模型。

`derived_prerequisite_violation_excludes_selection` 将正确证据支持的
推导接到原有 D7 必要条件排除定理。它仍是条件定理：
所用证据必须逐项验证，不能用“主体相信”代替。
此轮没有声称已推出实际 6/9 的排除。

新推理模块尚未绑定到 `PurposeDirectedSelection.Policy.evaluate` 的运行实现。
它提供有记录的推理与排除桥，不是整个主体认知架构的完成证明。
