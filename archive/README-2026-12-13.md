# ATI Lean — Formalization

Lean version: **v4.35.0-rc3** (pinned in `lean-toolchain`).

With Elan and Git installed, run the following from the repository root:

```sh
lake exe cache get
lake build
lake env lean ReconstructionAudit.lean
grep -rn "sorry" ATI/ --include='*.lean'
```

`ReconstructionAudit.lean` prints the axiom dependencies of each cited theorem included in the audit. The release-candidate checks are recorded under `release-verification/`. The `grep` command returns status 1 when it finds no matches.

## Project notes

> 2026-11-27 弱支配复核：当前独立方向证明仍未完成。旧 SE-p、概率及 Argmax 定理保留为带显式条件的结果，不能用于反向证明这些条件。新增弱解释审计与决策程序连接见 `ATI/Reconstruction/WeakDominanceFoundation.lean`、`PreChoiceMechanism.lean`、`WeakDominanceRegression.lean`。验证结果见 `WEAK_DOMINANCE_VERIFICATION.md`。

> Paper II 当前依据：桌面 `ATI_Formalization.docx` 与 `Core document/Paper2 Goal Theory - Model Advanced No.1 (高阶目的论第一章节）.docx`。形式化范围及缺口见 [PAPER_II_CURRENT_SOURCE_AUDIT.md](PAPER_II_CURRENT_SOURCE_AUDIT.md)。旧 D25a/D26(O5) 接口已删除。

> **当前 T19 状态（2026-10-19）：**T19(4) 的内容桥与适用性已经由当前 T19 定理集证明通过。证明过程见 [GOAL_PROGRESS_PROOF.md](GOAL_PROGRESS_PROOF.md)。

> 最新目的结构重构：见 [PURPOSE_REFACTOR.md](PURPOSE_REFACTOR.md)。数值闭包现在可携带原目的的行动支配结构；未宣称已解决 9／6 选择。

# ATI Lean：规范层重建

> **2026-09-28 整合更正：**旧无条件有效根生成规则与生命周期的冲突已被 Lean 证明。它已由“持续规范＋按需任务／有来源的继续执行策略”接口取代，并已有完整非空有限实例。旧一般收敛解释须迁移，不能沿用。最新状态见 [INTEGRATION_STATUS.md](INTEGRATION_STATUS.md)。


原稿未修改。本轮修正的是形式化与论文的对应关系，而不是为了通过编译而修改论文。

结论：旧代码并非全部无关。Q 的成功／失败分支、正增量累计等确有原稿对应；但旧的 root-only 演算没有编码 D16(iv) 的独立“应当”，其有限历史实验不能冒充论文 T19 的规范证明。这个定位现已撤回。

## 当前入口

`import ATI` 进入 `ATI.PaperI`、`ATI.Reconstruction` 及其所需的量度／目标历史片段。实际目的结构通过 `Reconstruction.Facts` 的显式构成条件接入，不预设行动候选空间。旧实验完整保存在原路径，经 `import ATI.Legacy` 单独导入和审计；旧 `Dominance`、`Agent` 的政策解释也不再是默认规范层的依赖。

2026-09-27 复核：Paper I 主干包含内部图的部分—整体类型限制、事件历史及历史同一性、因果偏序／前向锥／相对历史切片。新增 `PaperI.FiniteMeasure` 将有限事件记录接到累计 M：无重复完整枚举的总量与枚举顺序无关，加入正量新事件使总量严格增加；重复列出同一事件会多算。有限可枚举性及事件量度仍是显式条件，不预设独立事件的全局时间顺序。已修复 `Mereology.vertex_ne_whole` 的依赖类型替换编译错误，并完成全量复核。

新规范层区分：

```text
规范要求 O(φ)          ≠ 当前事实 φ(x)
有效规范结论           ≠ 主体已经承认
反思／生成能力         ≠ 已完成反思采纳
已完成采纳后的有效目的 → 构成条件下的实际作用
```

特别是 D16(iv) 编成：

\[
O_x\bigl(\lambda y.\ \forall p,\operatorname{Root}(y,p)
\Rightarrow\operatorname{Possible}_{H}(p)\bigr).
\]

这里 H 是给定的完整实际目标历史；主干可能性还限制到各目的诞生时及之后，Possible 不是“已识别为可能”。这条规范不直接断言当前 x 符合规范，也不是要求持有所有可能目的。

`ought` 暂为显式语义接口：没有偷偷添加 `Oφ → φ`，没有预设整个标准道义逻辑，也没有放入 `O(P*)`。表达对象是配置条件，不是已经在当前状态求值后的一个真假值。

## 本轮真正完成的部分

- 独立编码应当层，并证明“应当根均可能”与“应当不保留不可能根”的内容等价。
- 把反思前／后的状态分开；在明确提供的目的构成条件下，完成采纳才推出后态的真实目的。若它还具有独立约束地位，才推出根地位，并排除真正冲突的根。构成条件仍是显式接口，不是完整物理实现的证明。
- 用非空局部模型验证：规范不蕴含事实符合、能力不蕴含当下采纳、可能不蕴含必须持有、失败 Q=0 不蕴含 M=0 或目的从未存在。
- 检验未完成反思的状态不能冒充“已完成反思的固定点”。已符合规范的根配置可保留，不强行制造一个冲突根。
- 分离历史实验与当前默认入口，同时继续编译并审计历史代码。

这些模型不是完整 ATI 模型，模型中的 `good` 也不是已经证明具有 M(U) 内容的 P*。

## T19 定理集当前状态

当前 T19 尝试见 [T19_CURRENT_ATTEMPT.md](T19_CURRENT_ATTEMPT.md)。按作者澄清，根族包括未来持有的事实可能根，W 为这些根诞生至达成窗口的并，窗口内计入全部宇宙交互。本轮假定根族和事件有限。

已证明联合达成与完整累计 M(U) 等价，并从最高独立规范及作者确认的 D7/D16 推理规则导出具体 M(U) 义务。在目标表征、承认和完成独立反思条件下，进一步得到 P* 的后态根地位及不兼容根的排除。`T19Cases` 分类处理 P* 是否已在历史根族中，并证明加入等价总要求的幂等性。

上述文字记录的是早期有限重建过程。后续 T19 定理集已经完成 T19(4) 所需的内容桥与适用性证明；当前状态为 **T19(4) 已通过**。证明仍不把“应当”偷换成当前成功，也不把未实现分支改成第二条现实历史。旧 root-only 演算只保留为历史实验。

## 文件与复核

- [本轮逐项对照与纠错](RECONSTRUCTION_REVIEW.md)
- [额外行动域的来源与移除](ACTION_SPACE_REVIEW.md)
- [当前源文映射](SOURCE_MAP.md)
- [证明状态和下一步依赖](FORMALIZATION_STATUS.md)
- [实际验证记录](VERIFICATION.md)
- [实际目的接口](ATI/Reconstruction/Facts.lean)、[规范接口](ATI/Reconstruction/Normative.lean)、[D16 与反思](ATI/Reconstruction/D16.lean)、[回归见证](ATI/Reconstruction/Models.lean)

工具链由 `lean-toolchain` 固定（当前为 Lean 4.35.0-rc3）；Mathlib 的提交由 `lakefile.toml` 与 `lake-manifest.json` 固定。首次使用先运行 `lake update`、`lake exe cache get`。

```sh
python3 verify.py
```

验证器检查默认入口隔离、当前及历史构建、所有定理内核依赖、占位扫描与两份原稿指纹。内核接受只保证形式推导，不独自保证其忠实表达了论文。

旧说明的原样主体留在 `Historical/`；这些快照的语义定位和计数不能当成当前状态。

新增自指及直接生成证明见 [SELF_CLOSURE_AUDIT.md](SELF_CLOSURE_AUDIT.md)：D16(ii) 从总规范生成唯一根 G；证明 G 可能并以 `[G]` 接入 T19，取得 G 与 P* 的目标内容等价。简化算子的多个不动点不是完整 ATI 的多个规范不动点。

最新 D16(ii) 解释采用 `DirectGeneration.Rule`：有效的独立规范结论直接生成具有对应内容的根目的；不再另列承认／完成转移为入目的前提。原有物理历史和量度接口继续显式。

T19-FP 的终局二分证明与动态范围问题见 [T19_FP_CURRENT_ATTEMPT.md](T19_FP_CURRENT_ATTEMPT.md)。

当前 T19-FP 已接通有限条件下的固定配置内容唯一性及再生成导致的不稳定性，固定点仅检验保留根；历史记录保持不变。尚未证明任意初态的收敛。

按作者明确的内容收敛含义，`ContentConvergence` 已证明：在持续符合操作性 O0 与 D16(ii) 的有效反思序列中，从第一次完成反思起，当前保留根的联合规范内容稳定为 P*。允许具体目的变化；不声称物理执行时间上界。
