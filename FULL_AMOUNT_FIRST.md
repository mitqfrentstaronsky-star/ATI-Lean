# 全量逐分支定义 → L-FIX 证共同 → 联立系统得最大（ATIFullAmountFirst，2026-12-13）

对应 Paper II：Definition 10a 末段 “The full amount on a branch” 与 Proposition L-JS。

## 2026-12-14 改为从 T19 推
J1（最优性：P* 按期望未实现量评价，持有 P* 则不放过更小者，D7/T19 (3)）+ L-FIX (ii)（现实性：一个 e）+ J2（饱和）⇒ J3 与最大值；逐分支定义成为解的性质，不再是前提。
| Lean 名 | 内容 |
|---|---|
| `jointSystem_of_j1_j2` | J1 ∧ J2 ⇒ 联立系统（J3 为推论） |
| `solution_branchFull` | 解的 e 满足逐分支定义 |
| `indexed_j1_selects_nothing` | 无 L-FIX (ii) 时 J1 选不出任何东西 |
| `PicksMinUnrealized`, `containsAll_of_picksMinUnrealized` | 世界模型：G 选期望未实现量最小者 ⇒ 原前提 FullAmountContainsAll（D10Remainder）成立 |
| `world_estimate_eq_max_of_optimal`, `world_pick_max_of_optimal` | 由此 E(F) 在每个手段处等于可行手段期望 M 的最大值，所选手段最大 |

## 原次序（逐分支定义作前提，仍保留为定理）
1. `BranchFull Γ q Fm`（D10a，逐分支）：每个可行手段 m 的分支上，全量 Fm m 涵盖该分支目的量，q m ≤ Fm m。
2. `Common Γ Fm e`（L-FIX (ii)）：各分支的 Fm 是同一个数 e。世界模型中即 `expectedF_common`。
3. `j3_of_branch`：1 + 2 ⇒ J3。
4. `jointSystem_of_branch` + `solution_eq_max`：再加 J2（饱和）⇒ 联立系统成立，且 e = Γ.sup' q；最大只出现在定理结论里。

## 其余定理
| Lean 名 | 内容 |
|---|---|
| `solution_chosen_max`, `estimate_eq_max_of_branch` | 所选手段最大；整条链一句话 |
| `indexed_covers_and_saturates`, `indexed_not_common` | 没有 L-FIX (ii) 时 Fm = q 处处满足定义、每个手段都饱和；两手段不同时它们不是一个数 |
| `solves_of_max`, `exists_solution`, `estimate_unique`, `means_not_unique_example` | 最大手段是解；解存在；估计唯一；最优手段可不唯一 |
| `below_max_excluded` | 低于某可行手段的试选对任何 e 无解 |
| `lt_estimate_iff`, `estimate_pos_iff` | t < e ⟺ ∃ m ∈ Γ, t < q m；e > 0 ⟺ 某 q m > 0 |
| `impossible_selects_nothing`, `impossible_not_pos` | 全部 q = 0 时每个手段都是 e = 0 的解；L-POS 排除 |
| `example_69` | 6/9 例：选 9 是解；选 6 无解；Fm = q 不是一个数 |
| `containsAll_iff_branchFull`, `world_common`, `world_jointSystem`, `world_estimate_eq_max`, `world_repPossible_iff` | 世界模型：FullAmountContainsAll 就是逐分支定义；由它与 expectedF_common 得 E(F) 在每个手段处等于可行手段期望 M 的最大值；E(F) > 0 ⟺ 某可行手段期望 M > 0 |

## 未实现量随时间、解为何是 F
| Lean 名 | 内容 |
|---|---|
| `unrealizedAt`, `realized_add_unrealized` | 分支 m 在 t 的未实现量 F_m − Q_m(t)；已实现 + 未实现 = F_m |
| `unrealized_antitone` | Q_m 不减（T15）⇒ 未实现量不增 |
| `unrealized_nonneg` | F_m 覆盖该分支目的量 ⇒ 未实现量不为负 |
| `unrealized_end` | 窗口末且各 F_m 为一个数 e ⇒ 未实现量 = e − q m |
| `below_not_covering`, `above_all_not_attained`, `clauses_unique` | 低于某 q 不覆盖；高于所有 q 无分支达到；覆盖 + 一个数 + 所选分支达到 ⇒ e 是最大值 |

## 核对
- Lean v4.35.0-rc3，Mathlib 按本仓库 lake-manifest 修订从源码编译。
- 全仓库 `lake build`：2246 个任务，0 错误。
- `lake env lean ReconstructionAudit.lean` 通过：365 项公理检查中，271 项只依赖 propext、Classical.choice、Quot.sound，94 项无公理依赖。审计无 sorryAx。新模块 35 条在文件末尾。
- 日志：build-audit-logs/fullamountfirst-*.log。
