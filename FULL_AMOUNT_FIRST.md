# 全量、未实现量与最大值

[ATIFullAmountFirst](ATI/Reconstruction/ATIFullAmountFirst.lean) 对应 Paper II 的 D10a、L-FIX 和 L-JS。这里记录联立系统的结论，事前评价和选择的证明入口见 [T19SignalDecision](T19SignalDecision.lean)。

设可行手段组成有限集 Γ，选中项为 c，预计实现量为 q，所有手段共用一个全量估计 e。

| 条件 | 内容 |
| --- | --- |
| 可行性 | c ∈ Γ |
| J1 | 对每个 m ∈ Γ，e − q(c) ≤ e − q(m) |
| J2 | q(c) = e |

消去 J1 两边的 e 得到 q(m) ≤ q(c)。代入 J2 得到 J3，即 e − q(m) ≥ 0。因此 e 等于最大预计实现量。这里的 J1 是明确的输入。单次决策定理从信号检验、否决来源、比较覆盖与发令等条件另行推出选中项最优。

## 定理索引

| 名称 | 含义 |
| --- | --- |
| `jointSystem_of_j1_j2`、`solution_branchFull` | J1、J2 和可行性给出完整联立系统，解满足逐分支覆盖 |
| `solution_eq_max`、`solution_chosen_max` | 全量估计是最大值，选中项达到最大值 |
| `solves_of_max`、`exists_solution`、`estimate_unique`、`means_not_unique_example` | 有限非空集合有解，全量估计唯一，选中的手段可以不唯一 |
| `indexed_j1_selects_nothing` | 若每项都用自身的 q(m) 作减法基准，差额恒为零 |
| `impossible_selects_nothing` | 全部 q 为零时，每个在场项都可与零全量构成解 |
| `realized_add_unrealized`、`unrealized_antitone`、`unrealized_nonneg`、`unrealized_end` | 窗口内的分解、单调性、非负条件与末端表达式 |
| `containsAll_of_picksMinUnrealized`、`world_estimate_eq_max_of_optimal`、`world_pick_max_of_optimal` | 在世界模型中，由余量最小化等条件推出覆盖、全量与所选项最优 |

共同全量的证明见 [ATICommonFullAmount](ATI/Reconstruction/ATICommonFullAmount.lean)。逐行事件匹配见 [PaperBridge](PaperBridge.lean)。同一计量规则的前提仍在相应定理中明示。
