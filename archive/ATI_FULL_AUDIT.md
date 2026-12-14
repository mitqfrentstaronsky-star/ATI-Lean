# ATI.lean 全量审计（2026-10-02）

> **当前状态（2026-10-19）：T19(4) 已通过，T19 在 Lean 中由相互衔接的定理集承载。**

## 审计入口与范围

- 根入口是 `ATI.lean`；它只导入 `ATI.PaperI` 和 `ATI.Reconstruction`。
- `ATI.PaperI` 导入 Paper I 的当前模块；`ATI.Reconstruction` 导入当前 Paper II 重建模块，包括 `RootUpdateProspective` 与 `PStarCompatibleModel`。
- 清理前 `ATI/` 下有 112 个 `.lean` 文件；删除 9 个未导入旧模块后剩 103 个。审计同时扫描了所有 `ATI/**/*.lean`，不只扫描根入口的传递依赖。

## 证明完整性扫描

源码声明扫描结果：

- 没有实际的 `axiom`、`opaque` 或 `constant` 声明。
- 没有 `sorry` 或 `admit`。
- 扫描到的 `axiom` 文字只出现在注释中。
- 根入口没有导入 `ATI.Legacy`、旧 `AgentModels`、旧 `T19Assembly` 或旧 `T19Finite` 聚合树。

因此，当前根入口不存在通过用户自定义公理或占位证明偷偷完成结论的情况。

代表性定理的 `#print axioms` 结果还显示 Lean 基础逻辑依赖：

- `ProspectiveDominance.three_stage_prospective_realization`：`propext`；
- `T19.t19_after_completed_independent_reflection`：`propext`、`Classical.choice`、`Quot.sound`；
- `PStarCompatibleModel.derived_pstar_and_compatible_root`：`propext`、`Classical.choice`、`Quot.sound`。

这些是 Lean 的基础逻辑公理，不是 ATI 新增的公理，也没有被隐藏在定理声明中。

## Paper I

Paper I 当前由 `ATI.PaperI` 及其 Paper I 子模块承载。`ReaderIntegrated` 是当前集成读者接口；M、事件、网络历史、切分和有限测度分别由对应模块定义。Paper I 的度数增长旧方向没有被当作 Paper II 的前提。

## Paper II 当前主线

当前可追踪的主链是：

```text
T19 factual target
→ finite historical root closure
→ P* factual content
→ completed reflection
→ D7 target-directed constraint
→ conditional Q evaluation
→ F3 pairwise exclusion
→ set-theoretic ArgMax
```

关键文件：

- `T19.lean`：从有限事实可能根目的和闭包规则导出事实内容；完成独立反思后导出并持有 P*。
- `D7Action.lean`：D7 现在区分必要条件约束和严格目标方向约束，不把期望值或 ArgMax 写进 D7 定义。
- `ProspectiveDominance.lean`：从 D7 目标排序得到 F3，再得到 ArgMax；没有反向把 ArgMax 当作前提。
- `RootUpdateProspective.lean`：冲突根目的被排除；兼容的不同根目的可以保留；联合历史闭包与 P* 事实内容建立等价桥。
- `PStarCompatibleModel.lean`：在同一实际历史中，T19 导出的 P* 与另一个事实可能且不冲突的根目的同时保留，并分别在后续时间实现。

## 已证明的目的更新语义

已证明：

```text
RootUpdate + old root + incompatibility
→ old root is removed
→ root set is not stable
```

也已构造并证明兼容实例：

```text
Possible(p) ∧ Possible(q) ∧ ¬Incompatible(p,q)
→ p、q 可同时保留
```

这符合论文原意。事实可能性是单目的可实现性；它不等于目的之间的冲突。不同根目的只有在额外得到 `incompatible` 证明时才会被更新删除。

## 2026-10-02 时点的显式语义前提（历史记录）

以下是 2026-10-02 审计时明确标注的接口条件。关于 T19(4) 内容桥与适用性的项目已由后续定理集解决；其余项目是否仍适用，应以更新后的对应模块为准：

1. D7 的严格目标排序约束已经作为修订后的 D7 定义编码；具体 P* 决策实例仍须给出其完整条件评价与一般目的排序的一致性。这是实例条件，不是 D7 定义的缺口。
2. L-MC 目前在 Lean 中是有限整数权重版本，尚未完成任意实概率的 C1–C3 全证明。
3. `PStarCompatibleModel` 是有限 T19/D16 根更新实例，不是完整物理 SR-open/D7/概率 6/9 系统。
4. T19-FP B4 的“非全局等价且非局部等价 ⇒ 规范冲突”仍是显式分类桥，不应从内容不等价直接推出。
5. 条件预测到后验事实的接线仍要求共同结果域、时间窗口和模型校准；不能把未实现分支当作第二条现实历史。

## 旧接口状态

按 `ATI.lean` 的传递导入图核对后，9 个未被当前入口使用的旧模块已删除：`Agent`、`AgentCoverage`、`AgentModels`、`Examples`、`Legacy`、`NormativeReflection`、`T19Assembly`、`T19Finite`、`T19FiniteTests`。仍由当前模块引用的底层定义予以保留；它们不是游离旧树。

## 编译状态

`PStarCompatibleModel` 在本轮新增证明前已成功通过 `lake build`。随后环境变为只读，Lean 无法写入 `.olean/.ilean` 编译产物；因此还要用只读类型检查核对最终源码。全库重新构建仍受文件系统权限限制。可写环境应执行：

```bash
lake build
```

本轮只读检查已直接执行 `lake env lean ATI.lean`，退出码为 0。当前根入口可以完整解析。代表性 P* 模块也单独通过只读类型检查。

## 语义审计结果

- `N.ought` 没有被定义为事实；T19 定理不会把义务自动偷换成达成事实。
- `Facts.Possible` 是同一实际历史中、生成之后存在目标出现的事实可能性，不是反事实世界集合。
- `FiniteClosureContent.all_achieved_iff_full_amount` 在共同实际窗口、有限枚举和正权重下证明闭包目标与完整事实总量等价。
- `PStarCompatibleModel` 中的两个根目的共享一条实际历史；它们不是两个现实世界，也不是把“不同”直接判成“冲突”。决策点是 `.unsettled`，根目的在后续时间才出现；`terminal_achieves_pstar` 与 `terminal_achieves_compatible_root` 进一步证明终端状态确实实现两者。
- D7 的 `strict_direction` 是定义内容；F3 使用它排除严格较差手段，ArgMax 只在逐对排除后出现。
- 概率层当前是有限共同分母的整数权重形式；它没有冒充已经完成的任意实概率测度理论。
