# 有限前沿前提审计

对照 ZIP 原始声明、模块证明和 Lean 构建日志。四个模块和三个非空性见证均通过 Lean 验证。

| 审计项 | 判断 | 依据与边界 |
|---|---|---|
| 调用集有限 | 推出的 | `Records.inv` 是 `Set Block`，`Block` 无有限类型限制。`records_finite` 通过 `formed_mem` 把记录像包含在按事件并起来的纤维中，再由 `events_finite` 与 `fiber_finite` 得到有限像。`inv_finite` 用 `rec_injOn` 将有限性传回调用集。四个字段都是前提。 |
| 记录对应 | 前提 | `Block` 是任意类型，可以取有有限端点的区间作为对象。`endT : Block → ℕ` 提供终点，代码没有要求连续性或不重叠。一次解析计算能否承担整个区间的评价，由调用对象与记录的建模决定。调用集包含已形成、仍保留且涉及当前候选手段的评价对象，范围不局限于本次比较实际使用的对象。代码没有把一条规律展开为任意多个调用；`rec_injOn` 要求不同已调用对象有不同记录。 |
| 严格零 | 推出的 | `zero_beyond` 显式要求 `b ∈ R.inv` 与 `Hstar … < endT b`。其结论是提供的差函数 `D m n b = 0`，范围为已调用对象。未调用区块上不存在已形成的期望差。比较中按共同零差处理，并不声称某个已形成的期望差等于零。 |
| 最小性 | 推出的 | `minimal` 保持 `R`、`D` 和 `endT` 固定，给出较短终点遗漏的一个支持对象。若将 `windowDiff` 解释为真实窗口差，还需调用区块构成适当划分及价值可加性；当前签名没有这些物理解释条件。 |
| H_rank 与 H* | 推出的区别 | `ATIFrontierLaw` 不导入有限前沿模块。`rankFrontier` 取首个满足尾部界分离的证书位置，`rankFrontier_min` 只证明更早位置没有该证书。`rankFrontier_spec` 保持「正差」谓词，例 B 另证明负号恒定。首个证书位置给出实际排序最早稳定位置的上界。例 B 中证书位置为 3，部分和从截断 1 起即为负。例 C 的声明是任意截断后都有平局与正差两类截断。 |
| 塔高 | 前提与推出的结论 | `depth_bound` 从每个可行策略的资源初值及逐层严格递减推出 `hbound`，可直接供 `exists_least_sufficient` 使用。该定理接受任何来源的深度界。实际打开层数有限的 `levels_finite` 另需层到事件的单射、事件归属和事件有限性。 |
| 最优可取到 | 推出的 | `best_exists` 在可行集有限、非空条件下给出可行见证，并证明其价值不低于每个可行策略。文件没有从 P3 与深度界独立推出可行集有限。 |
| 周期 | 前提与推出的结论 | `eventually_periodic` 接收 `[Finite σ]`，并推出正周期。`cycle_fixed` 给出重复该周期步数的不动点；`fixed_of_strict` 在固定评分和每次状态变化严格提值的条件下取得单步不动点。状态逐个有限不构成类型有限的证明。 |
| 实现事件 | 推出的有限标签结论 | `Reached` 是存在自然数标签；`AtInfinity` 定义为每个标签均未达到。因此 `atInfinity_iff_never` 是该定义的展开。两条 `RealizationRelevant` 结果只处理按到达概率区分手段。模块没有形式化 ATI 的不可实现分类或目的自我否定，也没有证明它们和无实现事件等价。 |
| 元计算 | 有问题，语义未接通 | `Sufficient`、`best_exists`、`fixed_of_strict` 接收外给评价；`height_le`、`depth_bound` 只计资源递减。`S` 和 `windowDiff` 对外给差值求和，`prReach` 只计到达概率。四个模块均未生成求解活动的执行时间、成本或后续选择，也未证明这些影响已计入同一个 D24 评价。 |

## 修复与验证

按补充授权将字段 `rec` 改为 `record`，保留类型、含义及 `rec_injOn` 名字。同步更新非空性实例。现有 Mathlib 导入保持原样。证书前沿的说明只改注释。三项非空性实例均通过，其中 `Records` 实例的调用集非空、存在非零差，并验证了 H* = 2。

整库和完整公理审计均通过。此前受阻的 6 个定理全部完成公理检查，结果只包含允许的标准公理。元计算与共同 D24 评价的衔接仍超出本次修复范围。

## RatchetFinite 补充审计

| 项 | 判断 | 形式化范围 |
|---|---|---|
| 完成段 | 推出的 | `Completes` 定义为时间段内的事件集有限，`completes_bounded` 推出其有自然数上界，`not_completes_of_cofinal` 排除共尾事件集。D7 和推论 1.4.2 对评价对象须有可完成实现的论证在此体现为 `Holding.endT : Block → ℕ`。 |
| 有限持有 | 前提 | `Holding.decisions_finite` 可由 `PolicyFinite.decisions_finite_of_bounded` 提供：每个决策至少一个 Ebit 单位，且所有有限决策子集的 Ebit 受同一上界约束。持有终止及该上界的物理来源仍须另行论证。非空时 `tauR_attained` 给出取得最大前沿的决策。 |
| 推进端点 | 语义对应 | `Step.push` 使用自然数端点；类型没有附带相应时间段的 `Completes` 见证。 `frontier_finite_regardless` 从有限决策集推出各给定策略推进目标有共同上界。 |
| 最优策略 | 推出的逐决策选择 | `optimal_strategy_exists` 在每个候选集有限且非空时，构造逐决策最大化给定 `V d` 的策略。整条策略的最优由 `PolicyFinite.best_policy_exists` 给出：信息状态有限、每处选项有限且非空时，存在最大化给定整策略价值的策略。两条结论各自使用不同的价值函数。 |
