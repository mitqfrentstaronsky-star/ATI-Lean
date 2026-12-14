# D7-NV 与恢复模块

D7-NV 要求至少在一个可表征情境中排除一个表征手段。评价标准还必须经由选择前数据给出，同一份数据对应同一标准。选择前数据的实际来源仍需由具体模型说明。

弱读法的排除依赖完成状态是其唯一严格比较依据。固定阈值仍能同时通过两项要求并容许 6 和 9。实际量阈值反例在相同选择前数据上改变标准，因此无法通过第二项要求。

Lean 4.35.0-rc3 全仓库验证退出码 0。现行 133 个 Lean 文件、941 条定理纳入验证。500 条无公理依赖，441 条只依赖标准逻辑公理。桌面现行 Lean 文件与 Linux 构建副本逐字节一致。日志见 nonvacuity-build.log。

从 11 月 26 日快照恢复 28 个文件。18 个进入现行入口，10 个保存在 Historical/2026-11-26。后者依赖缺失的旧 T19、反思注册或策略接口，未纳入现行构建。进入现行入口的文件只有 FiniteProbabilityQ 和 ReflectiveOptimization 修改了 Mathlib 导入，声明和证明保留。论文原稿哈希一致。

- `ConcretePStarAgent` — 历史快照
- `ConservativeReflection` — 现行入口
- `DynamicPStarGeneration` — 历史快照
- `FiniteProbabilityQ` — 现行入口
- `FirstOrderPolicyD7` — 现行入口
- `FirstOrderPolicyT19` — 历史快照
- `FrontierNonAnticipation` — 现行入口
- `FrontierSafeCertificate` — 现行入口
- `FrontierSafeProspectiveEvaluation` — 现行入口
- `GeneratedPStarClosure` — 历史快照
- `HistoricalFrontier` — 现行入口
- `ImprovementNecessity` — 历史快照
- `ModelToken` — 现行入口
- `PStarActualRepresentationTime` — 历史快照
- `PStarFactQuantity` — 现行入口
- `PStarFrontierEndpoint` — 现行入口
- `PStarFrontierModel` — 现行入口
- `PredictionCut` — 现行入口
- `ProspectivePStar` — 现行入口
- `ReflectionCertificates` — 现行入口
- `ReflectionFrontierBridge` — 现行入口
- `ReflectionMeans` — 现行入口
- `ReflectiveOptimization` — 现行入口
- `RepresentedPStarOutcome` — 历史快照
- `SharedEvaluationContext` — 历史快照
- `SingletonFactualIndicator` — 历史快照
- `SingletonNumericPurposeIndicator` — 历史快照
- `TemporalFact` — 现行入口
