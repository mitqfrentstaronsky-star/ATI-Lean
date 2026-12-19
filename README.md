# Axiomatized Theory of Interaction · Lean 4

This repository contains the Lean formalization of the foundations of ATI and the finite decision results for Paper II. The main entry points are [ATI](ATI.lean), [the T19 signal argument](T19SignalDecision.lean) and [the paper bridge](PaperBridge.lean).

The formalization accompanies ATI Papers I–III. For the joint system in Paper II, see [Full amount and maximality](FULL_AMOUNT_FIRST.md). To build and run all checks with Git, Elan and Python 3.11+, use `python3 verify.py`.

## 从哪里读起

[T19SignalDecision.lean](T19SignalDecision.lean) 中的 `t19_signal_fact` 给出了单次决策的主要结论。记 `q_B(m)` 为主体模型中手段 `m` 在共同窗口上的预计实现量，`c` 为选中项。在该定理列出的条件下，

$$
\widehat F=q_B(c),\qquad
\widehat F-q_B(m)\ge 0\quad(m\in\Gamma).
$$

因此，选中项使预计未实现量达到最小值 0。定理还给出前沿之后的最优性和共同过去误差的分解。实际执行结果仍可以偏离预计。

| 问题 | 证明入口 | 条件或边界 |
| --- | --- | --- |
| 何种事件与量度构成实现历史 | [Paper I](ATI/PaperI.lean)、[ReaderIntegrated](ATI/PaperI/ReaderIntegrated.lean) | 依赖给定历史和量度条件 |
| 怎样从反思与闭包进入根目的 | [T19](ATI/Reconstruction/T19.lean)、[T19Chain](ATI/Reconstruction/T19Chain.lean)、[ATIT19Main](ATI/Reconstruction/ATIT19Main.lean) | `t19_end_to_end` 显式使用生成、同一规则、全量估计、余量和正值等条件 |
| 目的内容如何与联合闭包对接 | [T19TargetIdentity](T19TargetIdentity.lean) | 见 `content_of_def`、`match_iff_held` 及 `t19_star_held` |
| 读数为什么等于期望 | [T19SignalBalance](T19SignalBalance.lean)、[T19SEProb](T19SEProb.lean) | 有限非负有理表，含信号揭晓后已结算和仍待估计的两种修正检验 |
| 已完成的比较如何生效 | [SourceClosure](SourceClosure.lean)、[T19ComparisonPaths](T19ComparisonPaths.lean) | P-SRC 的许可与否决方向分别显式列出。未完成比较保留自由度 |
| 失败和过去误差怎样计入 | [T19PStarProcess](T19PStarProcess.lean)、[T19PastError](T19PastError.lean)、[T19BalancedPositive](T19BalancedPositive.lean) | 局部失败仍能留下事件。最后一个模块把误差见证限于正概率行 |
| 如何对接论文中的同一计量规则 | [PaperBridge](PaperBridge.lean) | 由逐行事件匹配推出 `same_rule_chi`、`same_rule`、`paper_prior`、`paper_window` |

### 三个不同的结论

* `signal_paths` 使用 P-SRC 的否决来源和通向选中项的有向比较路径。每条非平凡边要求两项在场、确实比较过，而且前项没有被判为严格优于后项。
* `t19_signal_fact` 使用 D7、直接比较覆盖和同一规则发令等条件。数值最大化只需要否决方向。比较覆盖不足时，见 `no_max_without_coverage` 和 `coverage_iff`。
* `t19_signal_held` 给出联合闭包的双向等价。它还要求持有内容与联合闭包等价、两种来源及全域比较。不能把这些条件从单次最优性中反推出来。

[信号审计](T19SignalAudit.lean) 分别检查直接证明所需和排除的依赖。Paper II 第七轮也提到了 [加性表征](ATI/Reconstruction/ATILMCAdditive.lean)，因此保留这个条件结果供对照。信号路线不导入该模块。Lean 的核验范围是给定定义与前提下的推导。P-SRC 的规范依据，以及信号检验能否完整表达论文的认识论要求，仍需在理论层面说明。

## 复验

准备 Git、Elan 和 Python 3.11 或以上版本。在仓库根目录运行下列命令。工具链由 [lean-toolchain](lean-toolchain) 固定，Mathlib 及其传递依赖由 [lake-manifest.json](lake-manifest.json) 锁定。

```sh
python3 verify.py
```

Windows 可使用 `python verify.py`。首次运行需要联网获取依赖。已备齐依赖缓存时可用 `python verify.py --cached`。仅需构建时运行 `lake build`。在 Bash 中也可用 `bash verify_ati_signal.sh`。

验证程序检查源码占位符、执行完整默认构建、四组算例、全仓定理的公理依赖、论文引用和独立内核重放。T19 入口在移除 Mathlib 搜索路径的环境中重放，随后单独重放 PaperBridge 和 ATIT19Main。只允许 `propext`、`Classical.choice`、`Quot.sound`。摘要位于 `.lake/verification/summary.log`。

## 论文引用与清理范围

[引用清单](audit/paper-ii.tsv) 记录 Paper II 第七轮的源文件行号、模块名和完整声明名。核对的 TeX 文件 SHA-256 为 `7d173b8bc86bc002881894d32f497a124792e0c5a4e9e5403b6a167f0b36a860`。验证器逐项核对清单与 Lean 环境，论文正文不随此版本分发。[ReconstructionAudit](ReconstructionAudit.lean) 逐项输出清单所列定理的公理依赖。

[本次核验结果](audit/verification.md) 列出了构建、公理和重放计数。[整理说明](audit/cleanup.md) 记录哪些旧接口已经移除，以及仍保留哪些相互独立的边界结果。
