# ATI 形式化总表

状态含义：`已证明` 表示有 Lean 定理；`条件化` 表示定理依赖显式结构前提；`接口` 表示只有证书或类型；`待补` 表示尚未完成论文语义。

| 论文内容 | 当前文件 | 状态 |
|---|---|---|
| D1 显现函数、事件显现桥 | `ATI/PaperI/ReaderIntegrated.lean`, `ATI/PaperI/ManifestationChain.lean` | Bool 定义及事件级状态差异模型；后者依赖显式状态转移与历史完整性前提 |
| A1、A2 | `ATI/PaperI/ReaderIntegrated.lean` | A1 在交互谓词定义下已证；A2 是明确的状态转移公理接口，显现必须是转移，等价条件只用于已发生的转移 |
| D2 关系性存在 | `ATI/Interaction.lean`, `ATI/PaperI/ManifestationChain.lean` | 已统一为内部或边界事件；每个事件有复合整体；完整历史条件下与整体显现等价 |
| ExO 本体前提 | `ATI/Interaction.lean` | 弱化为类型域 |
| 可构造/不可构造分类 | `ATI/Interaction.lean` | 一致性判断接口；非显现不推出可构造 |
| 纯形式对象、空历史、M=0 | `ATI/PaperI/ReaderIntegrated.lean`, `ATI/PaperI/ManifestationChain.lean` | 历史事件可为内部或边界；完整历史条件下由 ¬ExR 推出空历史、零 M |
| Definition 0.6 / Theorem 0.2 | `ATI/PaperI/NullEquivalence.lean` | 完整有限事件世界中由事件决定的状态转移历史证明；一般物理实现仍待补 |
| L-SEN | `ATI/Interaction.lean`, `ATI/PaperI/Mereology.lean` | 真子系统与同层端点的 typing／mereology 条件；一般图论不禁自环 |
| L-IH | `ATI/PaperI/History.lean` | 已证明（记录层） |
| D4 / L-IPT | `ATI/PaperI/Causality.lean` | 已证明（给定偏序） |
| D5、T2、T7、Lemma 1.6 | `ATI/Magnitude.lean`, `ATI/PaperI/FiniteMeasure.lean` | 已证明 |
| D6 | `ATI/Magnitude.lean` | 条件化 |
| L-IBM | `ATI/PaperI/SystemBoundary.lean` | 无重叠端点条件下推出内部／边界二分，有限完整系统历史的 M 分解已证；历史相关性与权重仍为前提 |
| 显现→整体历史→M→D6 | `ATI/PaperI/ManifestationChain.lean` | 有限历史条件链已证明；A2、正权重及因果兼容线性序列为显式前提 |
| A–B 复合系统 | `ATI/Interaction.lean`, `ATI/PaperI/ManifestationChain.lean` | 每个事件在系统域中有复合整体；内部相互作用使整体 ExR 与 M 为正的有限模型已证 |
| T6、T12 端点计数 | `ATI/PaperI/NetworkHistory.lean` | 同一事件在两个端点各出现一次，端点贡献合计两倍已证；所有复合系统的总 M 不适用该式 |
| T7–T11、T12a | `ATI/Magnitude.lean`, `ATI/PaperI/ReaderIntegrated.lean` | 有限历史及 typing 条件下已证；物理实现仍为前提 |
| T20–T23 | `ATI/PaperI/NetworkHistory.lean` | 两系统同一事件历史下的边界量、共同前缀与冻结；目的相关 T24 待 Paper II |
| T25–T29 | `ATI/PaperI/NetworkHistory.lean`, `ATI/PaperI/NetworkCuts.lean`, `ATI/PaperI/NetworkRounds.lean` | 桥节点边界量与链图删点已证；竞争需要目的语义；原文 T29 向任意网络推广的实际增长率结论被连通图中“高次数节点本轮无事件、低次数节点本轮有正事件”的 Lean 模型反驳 |
| T-DEG / T-INEQ | `ATI/PaperI/NetworkRounds.lean` | 每边每轮至多一次且实际权重受限时的上界已证；所有邻边同轮激活且同权重时的等式和严格度数排序已证 |
| T-ART | `ATI/PaperI/NetworkCuts.lean` | 实际删点图的不同剩余分量已证，链图实例已证 |
| T-CON / Menger | `ATI/PaperI/NetworkCuts.lean` | 具体删点图、顶点割与最小割条件下的韧性定理已证；链图的最小顶点割大小为 1 已证；原文 Menger 的“任意顶点对”措辞过强，需先修正量词与相邻端点条件才能证明路径数等式 |
| T-COMP-GEN | — | 原裸 Prop 证书已删除；需排他调度和目的依赖语义 |
| Paper II 目的与反事实 | `ATI/Reconstruction/` | 定义和局部模型，核心定理待补 |

全项目当前 `lake build` 通过。

修正前废弃的端点式 `ExR`、自等式式 T20/T21、裸图论证书，以及允许从已删除顶点出发的旧删点路径模型均已移除。技术谓词 `HasEndpointInteraction` 只记录端点交互，不代表系统级 `ExR`。
