# 准确模拟是否足以接通 Argmax

SimulationSufficiencyAudit.lean 构造了局部反例：同一个交付目标、同一结果域、
两个已表征行动、准确的条件后果、唯一选中并实际发生的行动。两种行动都交付成功，
总交互量分别为 6、9。选择 6 满足 PurposeStructure.Governs 与 TerminalDecision.Rule，
但不最大化总量。未选候选仅作为条件描述存在。

这是上述桥接条件不足的证明，不是完整 ATI/T19 或 P1 的反例。没有实例化完整
T19 来源、反思闭包或物理本体论。不能据此断言完整 P* 允许选 6。

no_exact_total_progress_representation 进一步证明：对该目标，不存在同时保留
目标语义且将进度量校准为 6/9 总量的 GoalProgress.Representation。
理由是该表示强制所有成功结果具有相同量，而两种成功实现的总量不同。

此前 T19SimulationCalibration.ExactSimulation 的含义比通常的“条件预测准确”强：
它预先使用固定 R 的事件列表，要求完成映射、权重一致，并将候选量定义为该列表的
过滤和。定理正确，但不能把这些字段宣称为由唯一实际历史或无额外反事实世界推出。

PurposeT19Argmax.fromNumeric 对既定窗口的构造仍成立。尚需针对真实 P* 证明：
比较的路径总量确实计量同一个目标的完成进度。准确预测本身不能补出这个条件。
