# 弱支配重构与验证

依据 Downloads 中 `Formalization_Guide.md`、`WeakDominanceFoundation.lean` 与 `ATI_WeakDominance_Formalization.zip`。压缩包中两文件与独立文件逐字节一致。论文未修改。

## 改动与证明范围

1. `WeakDominanceFoundation.lean`：按提供的参考实现接入。`PureWeakTarget` 和 `CompletionOnly` 是被审计的弱解释的显式前提，不是由 D7 推出的普遍目的属性。所得结论是每个表征手段均被容许、任意表征选择均可获旧 D7 证书，以及仅接收容许集合的机制不受该弱约束影响。
2. `PreChoiceMechanism.lean`：把容许集合接到实际选择函数；从程序满足其输入契约推导 D7 证书。`Selector.sound` 是程序正确性契约，`Executes` 是记录与程序的连接条件，不是对所有物理主体的新公理。`contextAt`/`goalAt` 复用原 `PurposeStructure` 数据；未证明调用者的状态不存在事后信息。
3. `WeakDominanceRegression.lean`：保留并扩展停止、6/9、阈值测试，加入车站不强制绕远、无严格比较、单一手段、事前符合但实际失败。
4. 新反模型 `old_interface_allows_globally_inert_purpose`：原 `PurposeStructure.Purpose` 与 `Governs` 可以同时成立，而所有状态下都没有任何表征手段被排除。因此，当前接口不能推出一般性的非空规范作用。没有为此追加非空性字段。
5. 旧 SE-p、概率与 Argmax 模块保留；它们的显式方向条件不能用于本轮独立方向证明。没有证明弱解释被排除就唯一得到最大化。阈值仍是反例。

## 依赖与结果分类

- D7(a) 的不排除：`Goal.necessary` 加 `PureWeakTarget`，直接演绎。
- D7(b) 的不排除：另需弱解释的 `CompletionOnly`，条件定理。
- 约束通道无影响：容许集合外延相同，再用函数同余；只针对该通道。
- 程序产生 D7 证书：`Selector.sound` 与存在容许手段；不保证预测正确。
- 接回原 `Governs`：另需 `Executes`，明确暴露记录与程序连接。
- 普遍非空作用不可由原接口推出：具体反模型。
- T19 独立数值方向：未证，本次不新增方向前提。

## 构建与审计维护

工具链：仓库 `lean-toolchain` 指定 Lean 4.35.0-rc3。
Mathlib 固定提交：`300d0e535721bc098547106fc297d8ba2a63f6bb`。

原 `Audit.lean` 引用了缺失源码及已撤去的历史实验，原文完整保存在 `Historical/Audit_before_weak_dominance.lean.txt`。恢复 `ATI.Legacy` 入口仅导入当前仍存在的旧模块；新 `Audit.lean` 审计这些模块全部定理。没有从缓存还原已删除实验，也不声称它们重新通过。

`verify.py` 继续检查论文原哈希、源码占位符、所有当前定理公理依赖；新增导入源码存在性与全模块覆盖检查。`Historical/` 中的旧快照不属于当前库；明确区别于 `ATI.Legacy` 中仍维护的源码。

## 本轮执行状态

三个新增模块均已使用 Lean 4.35.0-rc3 通过独立内核检查。共审计 32 项（28 条定理和 4 个关键定义），其中 25 项无公理依赖，7 项只使用标准逻辑公理。全仓库验证退出码 0。Linux 构建副本与桌面工程的现行 Lean 源码、验证脚本、工具链及依赖清单逐字节一致。默认入口和 ATI.Legacy 均通过。114 个 Lean 文件完成源码覆盖检查，845 条定理完成公理审计（454 条无公理依赖，391 条只使用标准基础公理）。两篇论文原哈希一致。日志见 weak-dominance-build.log。首次构建发现旧模块 NineSixDecisionTest、FactResponsiveProspective、PStarCompatibleModel 的定义展开问题，以及 FirstOrderPolicy 的 Mathlib 导入和简化问题。修复保留原定理陈述。
