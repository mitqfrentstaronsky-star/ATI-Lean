# 目的结构与时点修订

## D7 的 condition

`PurposeStructure.Purpose.condition x outcome` 对应 D7(a) 的
`C(s_target)`：在决策状态 x 下，目标实现所预设的条件。
`necessary` 表示目标蕴含该条件，不是 L-NS。
保留旧接口，避免把历史构成性混入行动预设条件。

## L-NS

`PurposeLifecycle.L_NS_constituent_cannot_be_erased` 复用历史身份定理：
从给定实际实现记录中删除一个已经发生的事件，会改变该实现记录。
它不声称删除该事件后，任何别的过程都不能达到同名目标。
这与 Paper II 2.3 对构成性而非跨历史必需性的解释一致。

## 三组件

`PurposeFunctionalRole.Realization` 明确给出建模输出 construct、解码 decode、
与预测接口的一致性、实际选择 select，以及激活期间的行动支配。
`three_components_linked` 证明被选表示来自建模输出，并满足目标预设条件。
这是有限、确定选择的功能实现接口，不是物理耦合图的因果实现证明。
接口字段是实现者的证明义务，不声称从旧 Purpose 自动构造出实现。

## 可能、未达成、已达成

`Episode` 固定目的、产生时间与实际历史。
`Possible` 是 D8 全历史中存在目标实现时刻；不是主体的可达判断。
`AchievedBy now` 表示从本次目的产生以来，已有一次实际实现发生。
`Pending now` 表示全历史会实现，但到 now 尚未实现。
已证明分类、达成后保持已达成，以及“未来成功但当前仍未达成”的实例。

注意：`AchievedBy` 是本次目的是否已经完成的记录，不等于原 D8 的
“当前状态恰好等于目标状态”。原 `TargetHistory.Achieved` 的瞬时判据仍保留。
维护型目标或重新开启目的，需要另一个目的窗口，不能悄悄当作同一次完成。

## 未达成期间的支配

按用户本轮明确要求，`AutonomousPursuit.unfinished_governs` 写明：
仍持有该自主目的且尚未达成，便保有行动支配。
这是明确采用的 D7 目的持有规则，不是由未来成功事实推出的结论。
不要求主体预知未来成功；不把已放弃的目的继续算作持有。
被调用的下级目的仍需原有调用条件，不能用这条自主规则覆盖 D7(b)。

## 目的量与峰值

`factualQuantity` 是 D10 回顾性记账，不可能目的对应零。
`windowQuantity` 是本次实现窗口内的累计量，完成后截止在实际终点。
`achieved_quantity_is_fixed` 证明已完成窗口的量固定。
`window_peak_iff_achieved` 复用已有 `GoalProgress.Representation`，
证明该表示下窗口量达到完整值 iff 本次目的已经达成。
该定理显式保留目标—数量表示义务及实际首次完成终点；
没有把任意目的定义成数值最大化，也没有证明所有目的必然成功。
