from pathlib import Path
import re, collections
keys=['PaperIFoundation','PaperIIFactual','PaperIIProspective','Other']
labels=dict(zip(keys,['Paper I','Paper II 事实与非前瞻规范','Paper II 前瞻','其他']))
r=Path('.')
def imports(p):return re.findall(r'^import\s+(\S+)',p.read_text(),re.M)
files={'.'.join(p.with_suffix('').parts):p for p in [*r.glob('*.lean'),*r.glob('ATI/**/*.lean')]}
owners={m:k for k in keys for m in imports(r/'ATI/Partitions'/f'{k}.lean')}
for m in files:
 if m.startswith('ATI.PaperI.'):owners[m]=keys[0]
 owners.setdefault(m,keys[3])
fact={
'T19Chain':'ratCarrier Win t19FullAmount t19_ought_full_amount d16_time_coverage d16_event_coverage t19_amount_positive endpoint_in_window window_nonempty_of_roots total_rat_eq_sum filter_sum_mono stage_le factualFull_of_stages factualFull_of_achieved t19_factualFull_eq t19_progress_end actual_contentRule_eq_amount',
'FullAmountChain':'ActualHistory factualFull factual_full_unique actual_stages_below_final actual_peak_always_reached progress progress_start progress_end progress_monotone progress_strict progress_bounds progress_eq_one_iff',
'RootUpdateProspective':'incompatible_old_root_is_removed held_pstar_updates_root_set t19_reflection_updates_conflicting_root genuine_meta_rival_removed compatible_distinct_root_survives_completed_review all_possible_historical_roots_ought_iff_pstar posterior_Q_agrees all_roots_ought_iff_pstar_ought',
'PStarCompatibleModel':'good_possible other_possible impossible_not_possible eligible_good eligible_other roots_nonempty roots_complete event_in_window positive sourceRules highest recognized completed other_root_content_derived',
'NormativePurpose':'recognized_norm_becomes_operative_purpose'}
idx=r/'FORMALIZATION_PARTITIONS'
idx.mkdir(exist_ok=True)
counts=collections.Counter()
entries=collections.defaultdict(list)
edges=collections.defaultdict(list)
for m,p in sorted(files.items()):
 s=p.read_text()
 for d in imports(p):
  if d in owners and owners[d]!=owners[m] and m not in {'ATI','ATI.Reconstruction','Audit','ReconstructionAudit','ATI.Legacy'} and not m.startswith('ATI.Partitions.'):
   edges[owners[m],owners[d]].append((m,d))
 cleaned=re.sub(r'/-.*?-/|--[^\n]*',lambda a:re.sub(r'[^\n]',' ',a[0]),s,flags=re.S)
 for x in re.finditer(r"(?m)^[ \t]*(?:(?:private|protected|noncomputable) )?(theorem|lemma|structure|class|inductive|def|abbrev) ([\w.']+)",cleaned):
  kind,n=x.groups()
  k=keys[1] if n in fact.get(m.rsplit('.',1)[-1],'').split() else owners[m]
  entries[k].append((m,p,s.count('\n',0,x.start())+1,kind,n))
  counts[k]+=int(kind in ('theorem','lemma'))
for k in keys:
 out=[f'# {labels[k]}','',f'{counts[k]} 条现行定理。结构字段列出接口条件，定理签名列出其显式输入。定义给出建模含义。','']
 last=None
 for m,p,line,kind,n in entries[k]:
  if m!=last:
   out+=['',f'## {m}','','直接导入：'+(', '.join(imports(p)) or '无显式导入'),'']
   last=m
  out.append(f'- {kind} [{n}](../{p}#L{line})')
 (idx/f'{k}.md').write_text('\n'.join(out)+'\n')
out=['# Lean 四分区','','分区入口位于 ATI/Partitions/。原模块路径继续可用。跨层文件按主要用途纳入入口，事实子定理在索引单列。旧接口经 ATI.Legacy 访问。历史快照位于 Historical/，其中部分依赖与现行工程不兼容。','','| 分区 | 现行定理 |','|---|---:|']
out.extend(f'| [{labels[k]}]({k}.md) | {counts[k]} |' for k in keys)
out+=['','[主要证明链、前提和结论](PROOF_CHAINS.md)','','## 阅读顺序','','Paper I 的事件、历史与计量 → Paper II 的实际达成、生命周期、D16 与 T19 → 前瞻表征、计量、D7 与策略。其他分区提供共用工具。','', 'T19 事实层使用 SourceRules 与实际窗口数据。新版 T19Chain 直接把同一 T19 窗口的全量传给候选评分，策略部分仍使用 DegreeAdvancement、策略可调整性和最终策略条件。第 2 区也包含不涉及前瞻的规范推导。','', '## 跨分区直接导入','','箭头由导入者指向依赖者，表示模块导入关系。定理自身条件见源码签名。']
for (a,b),ls in sorted(edges.items()):
 out+=['',f'### {labels[a]} → {labels[b]}','']
 out.extend(f'- {m} → {d}' for m,d in ls)
(idx/'README.md').write_text('\n'.join(out)+'\n')
print(counts,sum(counts.values()))

archive = ['# 历史 Lean 快照（其他）', '', '此页单独记录历史源码。现行构建与定理计数不包含这些快照。', '']
for path in sorted(r.glob('Historical/**/*.lean')):
    archive.extend(['', f'## {path}', ''])
    for match in re.finditer(r"(?m)^(?:private )?theorem ([\w.']+)", path.read_text()):
        line = path.read_text().count('\n', 0, match.start()) + 1
        archive.append(f'- [{match[1]}](../{path}#L{line})')
(idx/'Historical.md').write_text('\n'.join(archive)+'\n')
