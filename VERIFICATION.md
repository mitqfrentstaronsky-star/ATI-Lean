# 历史验证记录

> 以下是 2026-09-28 的构建记录，包含现已删除的旧 Paper II 桥。当前验证请运行 `lake build`，并参见 [PAPER_II_CURRENT_SOURCE_AUDIT.md](PAPER_II_CURRENT_SOURCE_AUDIT.md)。

2026-09-28，Lean 4.19.0，commit `6caaee842e94`，无外部 Lean 包依赖。

```sh
python3 -u verify.py --lean-bin /tmp/ati-toolchains/lean-4.19.0-linux/bin
```

最新运行退出码 0，完整输出见 `verification-2026-09-28.log`。9 月 27 日记录保留在原日志，不代表当前语义解释。

- 扫描 70 个 Lean 文件，当前与历史合计 456 个 theorem 声明。
- 275 项无公理依赖；181 项仅使用标准基础 propext、Classical.choice、Quot.sound 的部分或全部。
- 默认与 Legacy 构建、六项入口隔离检查、所有定理依赖检查及来源扫描全部通过。
- 两份论文哈希保持不变，没有修改原稿。

## 关键语义更正

`IntegrationAudit.universal_generation_conflicts_with_lifecycle` 已证明旧无条件有效根生成规则与 O0、忠实达成内容、时间一致性及达成后退出规则冲突。因此，旧 DirectGeneration／ContentConvergence 的条件推导虽然仍经内核接受，不能当作完整相容生命周期模型中的一般收敛证明。

作者澄清持续规范与活动可分离后，`StandingNorms.System` 统一规范、生命周期和反思响应；`StandingModel.system` 给出完整非空有限接口实例。另有重复违反／新任务响应实例。具体结果与剩余范围见 `INTEGRATION_STATUS.md`。

新增审计覆盖全部派生内容的分类、G 的自含闭包、数值 M 内容、显式表征移除后的策略执行、达成后规范保留但任务退出、再次违反由新 token 修复。完整量为 3。一般 T19-FP 的新规范层迁移尚未完成，实例不冒充完整物理 ATI 或暴君检测模型。

456 是代码定理数量，不是论文定理数量。结构字段和源规则仍须按其明确语义理解；内核接受不独自保证全部接口相容。本轮已对主要新接口提供共同实例，修正了此前隐藏的不相容。

新增 9／6 前瞻测试七个定理通过：显式选择前比较规则排除 6，即使选择 6 后事实成功。数值闭包本身对两条完成路径都成立，另新增 ProspectiveBridge 六个定理：持续 T19 规范接入显式 O5/T19-EM 规则及 M 校准后排除 6，合规选择只能是 9；共同接口实例非空。未声称前瞻规则由旧事后闭包单独推出。见 `PROSPECTIVE_CHOICE_AUDIT.md`。

目标内容审计新增七项证明通过，未添加择优规则。该审计仅定位现有编码的表达范围，不构成完整论文反例；规范传递已存在，D7 的评价—实际行动支配尚未完整实现。

D7Action 九项定理全部通过：一般目标必要条件约束接入 Facts 忠实接口，诊断目标可排除 6，旧闭包目标仍允许 6；保持必要条件不蕴涵实际达成。未添加数值择优规则，未宣称已实现完整 L-DEFR。

ChoiceFeedbackAudit 八项联立反馈片段定理通过。旧测试未检验规范—选择闭环，不能外推为完整理论允许选 6。新检查仍是缩减接口，定位候选选择改变联合目标内容的问题，未宣称已实例化完整 T19/StandingNorms/L-DEFR 闭环。

FixedPurposeSemantics 七项证明通过：区分完整目标判据与历史记录扩展；固定 T19 派生目标接到 D7 手段约束。尚未证明固定目标排除 6；旧候选反馈实验不再用于评判作者要求的 P* 自我预测。

完整目的主干重构新增十八项定理通过。PurposeStructure 保留目标与支配；PurposeT19 复用闭包目标证明并传递根族支配关系；PurposeModel 与既有 System、规范及实际选中项共同实例化。未引入择优规则，未声称 9／6 排除已完成。设计见 PURPOSE_REFACTOR.md。

自引用与认知分层新增十三项定理通过。先引用同一目的，区分条件 token 的存在与所指动作的发生。已知违反固定目的时可先排除实际选择再分类事实路径；具体 P* 对 6 的违反判断尚未证明。范围见 NINE_SIX_SELF_REFERENCE.md。
