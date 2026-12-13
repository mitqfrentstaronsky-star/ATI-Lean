# 主要证明链

| 链条 | 用到的条件 | 得到的结论 |
|---|---|---|
| PaperI.History → PaperI.FiniteMeasure | 同一事件记录、完整无重复枚举、同一权重 | 两份枚举量相同 |
| Facts → D16 → Lifecycle / HistoricalRoots → HistoricalClosure → T19 | 事实根条件、生命周期条件、有限根族与事件枚举、SourceRules | 根目的联合达到与固定窗口全量的关系，以及相应规范义务 |
| D16 / Lifecycle → D16WindowCoverage → WindowCoverage | 持续根持有、实际合规、生命周期规则、实际事件位置 | 范围内的实际事件由根窗口覆盖；根窗口并集显式限制到共同跨度 |
| T19 → T19Chain §2b → FullAmountChain / PStarRealizationDegree → 策略选择 | 同一 T19 窗口的事件计量；阶段桥还用单调阶段与达成终点；策略另需 DegreeAdvancement、可调整性和合规 | 同一事实全量接到前瞻评分，最终策略支持落在最大评分手段 |
| D7Action → WeakDominanceFoundation → PreChoiceMechanism → NonVacuity | 纯弱读法加 CompletionOnly；D7NV 另要求非空性和事前标准 | 纯弱读法不排除手段，选择后改标准的反例被识别；固定阈值仍可能通过 |
| TemporalFact → ModelToken → PredictionCut → HistoricalFrontier | 事实索引、模型符号和前沿输入 | 表征截点的界限，供窗口终点与反思模块使用 |
| FrontierNonAnticipation → ReflectionMeans / ReflectiveOptimization | 前沿限制、条件估计及各定理的可行性和正确性条件 | 反思作为手段的比较与有条件的选择证书 |

索引共列出 998 条现行声明，其中包含两个私有辅助定理。verify.py 对其余 996 条公开定理逐条执行公理审计，私有辅助定理由模块编译检查。

新版 SameRule 在表征层连接评分与同一窗口计量。当前可见的 t19_end_to_end 没有调用该桥，仍不能把任意输入评分自动解释为窗口 M。
