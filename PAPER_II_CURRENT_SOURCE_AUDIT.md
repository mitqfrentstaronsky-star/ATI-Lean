# Paper II 前瞻层：现行来源与 Lean 范围

来源：桌面 `ATI_Formalization.docx`；`Core document/Paper2 Goal Theory - Model Advanced No.1 (高阶目的论第一章节）.docx`。现行 Paper II 已同步修订 D7 与 L-DEFR：D7 区分必要前提约束和一般目标排序下的选定手段约束，不写期望值或 ArgMax；L-DEFR 描述其功能实现。D24 后分别列出 F3 和集合论 ArgMax 推论，并将执行噪声另作说明。此前桌面根目录的旧版 Paper II、D25a/D26(O5) 接口及对应审计记录不再作为当前来源。

## 现行论文主线

T19/T19-FP 给出指向唯一实际历史中事实 M 的根目的 P*。D21–D24 建立认知层的行动条件模型及 `Qprior,t(P* | m) = E_A,t^m[Q(P*)]`；L-MC 在确定情形校准、表征不变性与混合一致性条件下推出期望形式。T19-FP-Prior 的证明步骤 4 再用 D7/L-DEFR 的功能支配：在完整、事实可修正的同一 P* 评价下，实际选择若保留一个已知严格较差的可行手段，就不是由 P* 支配。逐对排除后才得到集合论 ArgMax。现行 D26 定义 SR-prob 的事实可修正概率能力与条件 Qprior 评价，不把期望最优直接写入 O5 字段。

## 当前 Lean 已有

- `ProspectiveDominance.ConditionalModel` 对每个手段给出有限条件结果；`prospectiveValue` 是共同分母的加权 Q 分子。
- `D7Action.PurposeDominance` 是修订后 D7 的完整决策点接口：同时要求不破坏 `C(s_target)` 与遵守一般目的的严格目标排序。`D7Action.Respects`、`PurposeStructure`、`PurposeFunctionalRole`、`PurposeDirectedSelection` 均明确标为必要前提或行动输出的局部片段，不能再冒充完整 D7。
- `PureQEvaluator` 在有限整数权重表示中证明加权和的唯一性。它尚未完整实现论文对任意实概率的 C1–C3 表述。
- `evaluator_representation` 是阶段 A：把每个行动的条件结果标成同一个后验事实 `Q(P*)` 后，纯 Q 评价等于条件加权 Q；它没有选择结论。
- `TargetDirectedSelection.ofD7` 从修订后的完整 D7 决策接口投影出一般目的的严格目标排序约束，不出现 Q、期望值或 ArgMax。`D7Selection.pstar_order_iff` 再把完整的 P* 条件 Q 比较接到这一抽象排序；`f3_from_revised_d7` 从两者推出 F3，随后 `d7_selection_is_argmax` 得到集合论结论。
- `three_stage_prospective_realization` 将阶段 A、F3 与集合论最大元合成一个条件定理，没有预设 ArgMax。`higher_selection_likelihood_does_not_exclude_six` 是对被替换的弱措辞的回归见证。`SelectionAndExecution` 区分选定手段与物理执行；`nine_selected_can_fail_in_execution` 给出选 9、执行 6 的抽象例子。
- `every_dominated_sixNine_choice_selects_nine` 不预设实际选择，证明任意满足逐对排除条件的 6/9 选择只能是 9。
- `ProspectivePhysicalM.IndexedFrame` 固定共同起止时间索引，并要求区间位于每个被表征历史的有效范围内。`indexedConditionalModel` 现显式接收达成指示量，按 D10 计算条件 `Q=χ·M`；`indexed_expectedQ_eq_expectedM_if_achieved` 只在所列结果全部达成时推出 `E[Q]=E[M]`。未实现的条件历史只应被读作认知描述；唯一实际历史需要在具体系统实例中另行指定。
- `FactResponsiveProspective` 证明有限正支持在正似然更新下保持，并保留固定 P* 字段；这些是 O-FC/L-OS/D25 的片段，不是完整的 L-NCP 或贝叶斯收敛定理。
- `RootUpdateProspective.t19_reflection_updates_conflicting_root` 直接调用有限 T19：在完成的独立反思中导出 P*，并在反思前确有冲突根目的时证明其被排除、根目的集合发生变化。`held_pstar_updates_root_set` 给出 P* 原已持有时的保留与排除；没有旧冲突根目的时不声称必然变化。
- `RootUpdateProspective.compatible_distinct_root_survives_completed_review` 给出抽象 D16 模型中的具体边界见证：完成反思、两个不同目标的根目的并存、无已识别冲突、更新后根集合稳定。因此抽象更新约束不能推出「所有不同根目的都须删除」。此测试模型的 `.good` 不是由 T19 导出的 P*，故不宣称已构造完整 SR-open 的 P* 兼容根目的实例。
- `PStarCompatibleModel.derived_pstar_and_compatible_root` 将该边界推进到有限 T19 实例：同一实际历史、完整可能根目的列表、正事件权重、T19 导出的 `.good` 闭包内容，以及 `.otherPossible` 的不同事实目标；完成独立反思后两者同时成为根目的，且 `incompatible = False`。`both_roots_unmet_at_reflection` 与 `both_targets_occur_later_on_one_history` 分别给出决策点未达成和后续同一历史中的达成。该模块仍明确不是完整物理 SR-open/D7 实例；它证明的是 T19/D16 根更新层的兼容存续，而不是兼容目的必然具有 P* 等价性。
- `all_possible_historical_roots_ought_iff_pstar` 用已证的有限历史闭包等价把「所有选定的事实可能历史根目的达成」与 P* 事实闭包的义务内容互换，并不推出事实达成。`historicalPossibleRootsBridge` 把同一固定窗口的目标等价用于行动索引的认知模型；`normalized_conditional_Q_agrees` 证明共同正分母下两种表示的条件期望相同，`forward_equivalence_from_revised_d7` 再经完整 D7 约束运输前瞻选择结论。

## 尚未完成的语义证明

1. D7 的规范内容就是目的支配选择：`D7Action.PurposeDominance.strict_direction` 已按修订定义编码，不需要再从物理耦合“证明 D7”。具体实例仍需给出其目的排序以及 `D7Selection.pstar_order_iff`，说明该 P* 实例的严格排序由同一事实 Q 的完整条件评价表示；这属于实例化 D7，不是 D7 定义的缺口。Lean 已从这一定义和实例桥证明 F3。
2. 在一般实概率有限分布上，从 C1–C3 严格证明 L-MC，包括表征不变性，而非只使用整数加权递推。
3. 将 `FirstOrderChoice.posteriorQ` 与已有后验事实 D10 的 `Q(P*)` 接成同一已派生根目的及唯一实际历史；当前是显式校准字段。
4. 具体构造一个完整 SR-prob 6/9 系统，验证上述语义字段及当前证据约束。抽象 6/9 算术模型不等于这个完整实例。
5. Paper II 的 T19-FP 将「既不全局等价，也不在每个子窗口局部等价」的元目的列为真正的非 P* 对手；Lean 的 `MetaRivalClassification.nonEquivalentConflicts` 仍显式要求由这一分类推出规范冲突。`different_root_orders_can_share_a_d7_selection` 是行动排序层的边界反例：不同排序仍可共同约束一次选择。它不是完整 SR-open 反模型，但足以显示单凭排序不等价不能调用 O1 排除；局部等效的子目的可以保留。论文的 T19-FP step B4 仍需独立论证。
6. 从事实历史闭包的等价到主体的每个条件预测，还需同一结果域、同一窗口量度以及主体模型对该等价的正确表示；`SameProspectiveTarget` 将这些列为可检查的前瞻桥接条件，并不声称任意有限主体自动拥有它们。模型形成或事实收敛属于后续层次。

以上缺口是形式化范围，不应由旧版 D26(O5) 或预先设定的 ArgMax 补上。
