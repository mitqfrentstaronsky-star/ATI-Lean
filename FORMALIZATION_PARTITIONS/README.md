# Lean 四分区

分区入口位于 ATI/Partitions/。原模块路径继续可用。跨层文件按主要用途纳入入口，事实子定理在索引单列。旧接口经 ATI.Legacy 访问。历史快照位于 Historical/，其中部分依赖与现行工程不兼容。

| 分区 | 现行定理 |
|---|---:|
| [Paper I](PaperIFoundation.md) | 185 |
| [Paper II 事实与非前瞻规范](PaperIIFactual.md) | 248 |
| [Paper II 前瞻](PaperIIProspective.md) | 685 |
| [其他](Other.md) | 126 |

[主要证明链、前提和结论](PROOF_CHAINS.md)

## 阅读顺序

Paper I 的事件、历史与计量 → Paper II 的实际达成、生命周期、D16 与 T19 → 前瞻表征、计量、D7 与策略。其他分区提供共用工具。

T19 事实层使用 SourceRules 与实际窗口数据。新版 T19Chain 直接把同一 T19 窗口的全量传给候选评分，策略部分仍使用 DegreeAdvancement、策略可调整性和最终策略条件。第 2 区也包含不涉及前瞻的规范推导。

## 跨分区直接导入

箭头由导入者指向依赖者，表示模块导入关系。定理自身条件见源码签名。

### 其他 → Paper I

- ATI.Reconstruction.GoalProgress → ATI.PaperI.FiniteMeasure

### 其他 → Paper II 事实与非前瞻规范

- ATI.Reconstruction.MinimalArgmax → ATI.Reconstruction.Models

### 其他 → Paper II 前瞻

- ATI.Reconstruction.GoalProgress → ATI.Reconstruction.TerminalDecision
- ATI.Reconstruction.WeightNormalization → ATI.Reconstruction.FullInformationAudit

### Paper I → 其他

- ATI.PaperI.FiniteMeasure → ATI.Magnitude
- ATI.PaperI.NullEquivalence → ATI.Interaction
- ATI.PaperI.ReaderIntegrated → ATI.Interaction
- ATI.PaperI.ReaderIntegrated → ATI.Models
- ATI.PaperI.SystemBoundary → ATI.Interaction
- ATI.PaperI.SystemBoundary → ATI.Magnitude

### Paper II 事实与非前瞻规范 → 其他

- ATI.Reconstruction.Facts → ATI.TargetHistory
- ATI.Reconstruction.PurposeLifecycle → ATI.Reconstruction.GoalProgress

### Paper II 事实与非前瞻规范 → Paper I

- ATI.Reconstruction.PhysicalQuantityBridge → ATI.PaperI.ManifestationChain
- ATI.Reconstruction.PurposeLifecycle → ATI.PaperI.History
- ATI.Reconstruction.WindowCoverage → ATI.PaperI.FiniteMeasure

### Paper II 事实与非前瞻规范 → Paper II 前瞻

- ATI.Reconstruction.PStarFrontierEndpoint → ATI.Reconstruction.HistoricalFrontier
- ATI.Reconstruction.PurposeLifecycle → ATI.Reconstruction.PurposeStructure

### Paper II 前瞻 → 其他

- ATI.Reconstruction.EvidenceUpdate → ATI.Reconstruction.WeightNormalization
- ATI.Reconstruction.NineSixDecisionTest → ATI.Reconstruction.GoalProgress
- ATI.Reconstruction.NineSixDecisionTest → ATI.Reconstruction.NumericClosure
- ATI.Reconstruction.ProspectiveDominance → ATI.Reconstruction.WeightNormalization
- ATI.Reconstruction.PurposeT19Argmax → ATI.Reconstruction.GoalProgress
- ATI.Reconstruction.SEPProspectiveJudgment → ATI.Reconstruction.GoalProgress
- ATI.Reconstruction.SimulationSufficiencyAudit → ATI.Reconstruction.GoalProgress
- ATI.Reconstruction.T19SimulationCalibration → ATI.Reconstruction.GoalProgress

### Paper II 前瞻 → Paper I

- ATI.Reconstruction.ProspectivePhysicalM → ATI.PaperI.ReaderIntegrated
- ATI.Reconstruction.ProspectivePhysicalM → ATI.PaperI.ManifestationChain

### Paper II 前瞻 → Paper II 事实与非前瞻规范

- ATI.Reconstruction.D7Action → ATI.Reconstruction.Facts
- ATI.Reconstruction.GeneratedPStarClosure → ATI.Reconstruction.FactualPurposeQuantity
- ATI.Reconstruction.NineSixDecisionTest → ATI.Reconstruction.Models
- ATI.Reconstruction.NormativePurpose → ATI.Reconstruction.ContentReflection
- ATI.Reconstruction.PStarFrontierModel → ATI.Reconstruction.PStarFrontierEndpoint
- ATI.Reconstruction.ProspectiveChoice → ATI.Reconstruction.FiniteClosureContent
- ATI.Reconstruction.ProspectiveChoice → ATI.Reconstruction.Models
- ATI.Reconstruction.ProspectivePStar → ATI.Reconstruction.PStarFactQuantity
- ATI.Reconstruction.PurposeModel → ATI.Reconstruction.StandingModel
- ATI.Reconstruction.PurposeStructure → ATI.Reconstruction.Normative
- ATI.Reconstruction.PurposeT19 → ATI.Reconstruction.StandingNorms
- ATI.Reconstruction.ReflectionFrontierBridge → ATI.Reconstruction.PStarFrontierEndpoint
- ATI.Reconstruction.RootUpdateProspective → ATI.Reconstruction.FixedPoint
- ATI.Reconstruction.RootUpdateProspective → ATI.Reconstruction.Models
- ATI.Reconstruction.SEPProspectiveJudgment → ATI.Reconstruction.Models
- ATI.Reconstruction.SEPProspectiveJudgment → ATI.Reconstruction.ContentReflection
- ATI.Reconstruction.SimulationSufficiencyAudit → ATI.Reconstruction.Models
- ATI.Reconstruction.T19Chain → ATI.Reconstruction.T19
- ATI.Reconstruction.T19Chain → ATI.Reconstruction.D16
- ATI.Reconstruction.T19Chain → ATI.Reconstruction.DirectGeneration
- ATI.Reconstruction.TargetContentAudit → ATI.Reconstruction.StandingModel
