# 2026 年 12 月 19 日整理说明

本次整理以合并包的 303 个构建模块为基线。清理后有 297 个 Lean 模块，全部纳入 Lake 默认构建。原始压缩包中的另 51 个历史快照位于 `Historical/` 和 `SignalHistory/`，没有纳入发布树。

## 退出构建的旧接口

| 模块 | 原有角色 | 保留的证明入口 |
| --- | --- | --- |
| `ATI.Purpose`、`ATI.Dominance`、`ATI.Reflection` | 早期目的签名、控制器及把根地位作为输入的 `T19Interface` | [D7Action](../ATI/Reconstruction/D7Action.lean)、[D16](../ATI/Reconstruction/D16.lean)、[T19](../ATI/Reconstruction/T19.lean) |
| `ATI.RootCoverage`、`ATI.FiniteClosure` | 只在旧根覆盖实验内使用的有限历史闭包 | [HistoricalClosure](../ATI/Reconstruction/HistoricalClosure.lean)、[T19Chain](../ATI/Reconstruction/T19Chain.lean) |
| `ATI.Legacy` | 旧接口的聚合导入 | [ATI](../ATI.lean) 和 [Audit](../Audit.lean) |

[ATI.Models](../ATI/Models.lean) 同时承载旧控制器和 Paper I 的自然数计量实例。仅删除旧控制器、相关见证与旧有限闭包示例。保留自然数与非全序计量、不同历史等量、失败事件、调用支持、重叠覆盖和目标历史见证。基础审计对被移除的关键名字执行负向检查。

## 保留边界

* 继续保留原有的 49 个 T19 复核入口和两个模型审计入口。部分早期模块提供后续证明使用的类型、桥接或反例。例如 PaperBridge 经由 ConditionalT19 引入所需的窗口和投影定义。
* [T19SignalAudit](../T19SignalAudit.lean) 检查直接路线。仅凭文件间的导入关系，无法认定关于窗口或排序的较强前提已被使用。该审计沿证明项检查指定依赖。
* 保留弱支配反例、窗口截断、非空性和未覆盖比较的边界。旧审阅记录、过时验证入口、历史日志、论文草稿和构建缓存均不参与发布。
* [论文对照表](paper-ii.tsv) 按 Paper II 第七轮记录 13 个模块、75 条定理、2 个定义和 2 个类型。复核覆盖了较早清单已有的 68 项，并补入来源封闭、信号与同一计量等 24 项。原本缺少单独公理输出的 5 条定理已加入 ReconstructionAudit。
