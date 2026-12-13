# 历史快照：规范层重建前的原稿映射

本映射部分过度认定了实验演算与论文的对应关系，不能继续作为当前映射。修正见上级目录 `SOURCE_MAP.md` 与 `RECONSTRUCTION_REVIEW.md`。

来源为桌面原稿及 2026-09-26 的作者澄清，不采用历史修订稿。

| Lean 项 | 原稿位置／对齐来源 | 状态与限制 |
| --- | --- | --- |
| `purpose_requires_fidelity` | Paper II §2.1 D7；本次作者对“忠实追求是构成条件”的澄清 | 已在 Dominance 的选择／角色解释下证明；政策忠实性的具体内容仍需细化 |
| `purpose_is_represented` | D7 主导期待；L-DEFR 表征角色 | 当前有效持有，不是过去目的的事后 Q 归属；不能用它否定去表征后的实现历史 |
| `root_is_purpose` | D17c 根调用目的 | Dominance 中为构成关系；Agent.calling 已直接使用同一有效根定义 |
| `incompatibility_excludes_joint_fidelity` | 本次关于真正不兼容根要求的澄清 | 已从共同实际政策选择和政策不兼容语义推导；任意具体 K 的不兼容仍需证据 |
| `PurposeBearing` | D7 后的 SE 注释；选择形成要求 | 仅定义存在有效目的的测试，不宣称已完整定义 A3/SE |
| `T19Interface.establishes` | T19、D16(ii)、L-SIP | 显式条件假设，T19 尚未在 Lean 中重证 |
| `star_preserved_on_reach` | T19-FP 的可重新推导性；本次稳定性讨论 | 条件保持型不变性，不是无条件吸引性或有限时间收敛 |
| 小模型 | 新增验证辅助 | 只验证局部接口可满足与结论边界；不是论文的物理模型 |

## 第二阶段对应

| 模块／定理 | 原稿位置 | 证明状态及边界 |
| --- | --- | --- |
| Dominance 角色、无选择／无评价排除 | D7、L-DEFR、选择形成注释 | 已证此角色解释的结果；未证明物理组织如何满足角色谓词 |
| Interaction 的事件类型限制与 ExR | Paper I §1.1–1.2、D0.1/D2 | 类型条件显式提供，未从任意图论推出；仅不嵌套不能冒充完整无重叠 |
| Carrier、total | Paper I 原始项 (iv)、D5 | 定义原稿的零扩充偏序交换加法结构，不预设全序或实数 |
| cumulative_strict_until / history_values_comparable | L-NSS、T2 | 已证离散历史前缀链及有限窗口版本，不包含无限求和 |
| total_flatten / total_perm | L-NAS、Lemma 1.6 的有限加法部分 | 已证所给同一事件列表的分块与重排不改变总量；不声称历史身份不变 |
| cumulative_order_iff_index_order | D6 | 已证历史索引层面的诱导序，不涉及完整时空几何 |
| TargetHistory 分类 | D8；T13 的分层分类解释 | Ppos 分为 Pach/Punach；不能把包含关系抹掉后声称四个集合互斥 |
| impossible_quantity_zero | D9/D10、T14 | 已接到“完整实际历史中从未到达”的谓词，不是“已知道不可能” |
| successful_finite_window_strict | T15 的累计量部分 | 固定事后成功标记和实际窗口；不意味着此前已知道成功 |
| Supported / finite root chain | D17a–c、L-CC | 有限根授权由归纳结构表达；不是任意调用图都会自动终止 |
| failed_target_keeps_authorized_status | D17b、T14 注释 | 授权条件不依赖工具目标是否达成；尚未把授权单独等同完整 D7 |
| successful_roots_cover | L-RGC 的依赖展开 | 事件治理、调用继承、根成功、实现包含为显式前提；待接到真实因果结构 |
| successful_root_history_closure | C-RGC.1 的有限历史累计描述 | 覆盖总量＝终端累计 M，支配同一时段前缀；未推出规范采纳 P* |

## 第三阶段对应

| 模块／定理 | 原稿位置 | 证明状态及边界 |
| --- | --- | --- |
| Agent.Gate / Instrumental | D7(b)、D17a–c、L-DEFR | 调用门来自同一已选政策；工具角色要求表征／建模／评价／因果支配和有效调用者，不要求工具目标成功 |
| operative_has_same_agent_root | L-CC | 同一实际角色模型内的有限根链，不再只是在独立抽象调用图上验证 |
| impossible_instrumental_keeps_role_with_zero_Q | T14 与 D17b | 目标确实从未到达、工具作用有效、没有独立根地位、Q=0 可共同成立 |
| RootPossibilityConformant | D16(iv)、O0 | 对事实可达性的规范符合性，不替换成认识判定，也不独自定义 SR |
| Ready / Closed / CompletedReview | D16(ii)、L-SIP、O2 | 有效根结论、承认与实际采纳分开；未把所有事实推论变成目的 |
| fromClosedReflection | T19 的规范生效端 | 构造旧接口；具体 M 内容的 derive 仍待证明，不是 T19 已完成 |
| fixed_review_cannot_keep_incompatible_root | T19-FP 的反思稳定部分 | 实际完成的反思若固定，不能保留与已采纳根相冲突的根；不含全部非等价根的唯一性 |
| completed_reviews_capture_root | 本次作者关于认知升级的讨论 | 实际反思和保持条件显式；具体有限模型已证明这些条件，而非普遍无条件收敛 |
| removing_representation_preserves_policy_not_purpose | Appendix A 的内容／表征／实现区分 | 局部去表征见证；不声称整个暴君实验的环境最优性已证 |
| actual_successful_root_windows_cover | L-RGC 的动态版本 | 各事件使用当时主体状态和同一实际历史；仍需事件治理／继承／实现包含桥梁 |

事件列表用于有限累计时按事件发生项计数。完整实际历史还需给出唯一事件身份和无重复见证；多根覆盖过滤不会额外重复计数，不等于自动保证输入历史列表没有重复身份。

## 第四阶段：有限窗口的精确证明

| 模块／定理 | 原稿位置／形式化解释 | 证明状态及边界 |
| --- | --- | --- |
| RealizedBy / FirstHit / completion_schedule_exists | D8、D10 的生成后实际实现；新增离散索引细化 | 首次实现存在性已证；不是当前 Pach 状态，也不是主体的预测能力 |
| closingCut / jointRealized_iff_closingCut_le | C-RGC.1 的一个有限首次闭包解释 | 从有限根族首次实现索引构造 T；未证明任意原稿跨度 W 都是这个 T |
| jointRealized_iff_massTarget / jointRealized_iff_terminalValue | T15、L-NSS 与目的闭包的局部数量描述 | 双向等价已证，保留同一历史与首次闭包窗口参数；不是跨未来 argmax |
| Deduces / deduction_sound | D16(ii) 等价替换；显式有限合取规范演算 | 推理及目标真值保持性已证；不是完整 D7/D16 规范语义已证 |
| derive_finite_mass_norm | T19 的一个有限、带历史参数的版本 | 不再接受具体 M 结论的自由 derive 前提；不是全部 SR 上的 T19 |
| finite_mass_norm_becomes_root | D16(ii)、L-SIP 的完成采纳解释 | 以实际承认、完成采纳为可见前提；谓词目标与完整状态／行动语义待连接 |
| T19FiniteTests | 新增非空性、演算一致性与推广边界验证 | 正性、首次终点、历史上下文、有限性不可悄悄删除；不是完整 ATI 的反例 |

本局部等价本身只用严格增长，因此尚不能独自证明 M(U) 是唯一根内容；D10/L-IPT/实际根覆盖的物理量连接仍需完成。见 `T19_FINITE_PROOF.md`。

## T19 连接审计

`T19Assembly` 对照 D7/L-DEFR、D16(ii)、C-RGC.1 与 T19 第 (4)–(6) 步检查当前证明路线。

- `held_roots_have_joint_faithfulness` 和 `derive_joint_requirement`：由同一主体的实际根地位取得共同政策见证及联合要求，不以实际成功替代忠实性。
- `ActionContentBridge`：等价替换路线尚需的政策内容对应；不是原稿的新公理，也不是已证明的 M(U) 内容。
- `assemble_with_pending_bridge`：条件性组装到实际根及不兼容排除；不可据此声称 T19 已完成。
- `root_only_derivation_cannot_force_conflict`：现有 root-only 演算在固定框架下的限制；不是完整 SR 反思及认识升级的不可能性定理。
- `Boundary.trace_equivalence_cannot_supply_valid_derivation`：实际记录上的等价不足以充当完整目的替换证据；不是完整 ATI 的反例。

源对应和缺口说明见 `T19_ASSEMBLY_AUDIT.md`。

## 原稿指纹

```text
Paper I.docx
3305a17bedd0063103ff456c113def5ba9441633050ff37260e126185feda2b0

Paper II.docx
0357c2879cfeb61d5c42b52e8467f2272146778576df713db9878397348adfd2
```

## 明确不做的替换

- 不将目的地位退化成口头声称。
- 不将忠实追求等同于事实成功，不将失败 Q=0 改写为无目的。
- 不把目标不可能的条件性工具目的当成额外独立根规范。
- 不把 T19 的闭合结构提前换成跨可能未来的效用优化。
- 不将事实上不可能偷换成仅已识别为不可能。
- 不以全局矛盾或空适用域取得看似成立的结论。
