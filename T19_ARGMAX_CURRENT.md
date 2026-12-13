> 2026-11-27 弱支配复核：当前独立方向证明仍未完成。旧 SE-p、概率及 Argmax 定理保留为带显式条件的结果，不能用于反向证明这些条件。新增弱解释审计与决策程序连接见 `ATI/Reconstruction/WeakDominanceFoundation.lean`、`PreChoiceMechanism.lean`、`WeakDominanceRegression.lean`。验证结果见 `WEAK_DOMINANCE_VERIFICATION.md`。

# T19 与 Argmax：当前准确范围

本次从 PurposeT19.numericPurpose 的真实闭包数据构造了
PurposeT19Argmax.fromNumeric，不再把 GoalProgress.Representation 整体作为输入。
构造复用 UniverseWindow、原事件枚举、原权重、present 与既有闭包等价定理。

numeric_target_iff_argmax 证明：当前表征中存在一个满足同一固定目标的结果时，
该目标成立 iff 对固定窗口已计入事件的累计量不存在更大的已表征结果。
比较量是事件过滤后的累计量，不是自行假定的任意候选路径总 M。

保留条件：HistoricalClosure.Context、RootMeaning 的全状态目标对应、有限无重复
完整事件枚举、严格正权重，以及已表征完整实现的存在。要推出实际选择最大性，
仍须实际支配与 TerminalDecision.Rule；要断言预测结果实际发生，还须预测正确性。

numeric_target_iff_calibrated_argmax 将结果传给外部比较量，但明确要求每一个已
表征候选的比较量等于此固定窗口量。这个校准条件不是由同一 Outcome 类型自动推出。

对此前表述的更正：
- 可达性本身不等价于 Argmax；等价的是目标满足与固定窗口量最大性。
- UniqueClosure 只证明事件域及完成映射相同时目标等价，未证明所有闭包必然相同。
- NoExtraOutcomeOntology 的域成员条件未证明不存在不同闭包。
- NineSixDecisionTest 仍以 fixedTarget（amount = 9）定义目标；其进度量为 1/0，
  不是 9/6 的物理 M。它未构造同场景的 T19 来源，不能作为完整 9/6 结论。

当前新增结果是一般符号定理。具体 9/6 的完整场景与候选总 M 校准尚未完成。


## 2026-11-27：SE-p 扩展后的端到端组合

新增 `SEPProspectiveJudgment.lean`、`NormativePurpose.lean` 和
`T19ProspectiveAssembly.lean`，已接入 `ATI/Reconstruction.lean`。

主定理 `t19_to_adopted_prospective_norm` 调用真实的
`PurposeT19.numeric_target_derived` 与 `T19.derivation_sound`，随后构造
`NormativePurpose.ofRequired`，通过完成的反思采纳取得运作中的目的，
再使用用户批准的 SE-p 前瞻判断条款推出最大评价的规范要求。

具体保留的前提：T19 原有历史上下文、完整有限根列表、正事件量、源规范规则
及最高规范；目标识别与已完成采纳；用户批准的 SE-p 条款。读者是
`PurposeT19Argmax.fromNumeric` 的实际构造，不另行输入 `pstar_order_iff`。

`SEPClause` 要求使用目的专属数值评价器的判断；该评价器以预计实现量的严格
大小生成推进比较。这是已获用户批准的扩展语义，不是从旧 T19 无条件导出的
数值排序。新条款是显式结构参数，不是 Lean 全局 axiom。

规范结论不等于事实遵守。`compliant_t19_reader_excludes_lower` 在实际遵守
评价判断时才推出较低者不能被选择。未由此构造完整物理 SE-Rp-open、证明
所有预测正确或证明任意有限理性主体总能选到客观最优。

前瞻值是有限自然数权重的加权分子；正规化期望的排序需要共同正分母。
保留原 T19 固定窗口表示的适用范围，未证明任意候选过程都满足该表示。

验证：使用安装的 Lean 4.19.0，在独立 `/tmp/ati-t19-prospective-clean`
输出目录从源码重编该链的全部 31 个模块，通过。两条组合定理的公理依赖
仅为 `propext`、`Classical.choice`、`Quot.sound`。
全项目 `lake build` 未通过：项目工具链是 4.35.0-rc3，配置要求 Mathlib，
而根 manifest 仍为空依赖旧版格式，Mathlib.olean 也不存在。
未覆盖或降级项目配置，不能将局部完整依赖链通过称为全仓库通过。
