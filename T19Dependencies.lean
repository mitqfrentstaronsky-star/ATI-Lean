import Lean
import T19Compatibility
import T19FiniteAssembly
open Lean ATI.Reconstruction
open ATI.Reconstruction.HistoricalReversal.Process
private partial def traceOpenATI (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n || !(n.toString.startsWith "ATI.") then return seen
  let mut out := seen.insert n
  if let some info := env.find? n then
    for dep in info.type.getUsedConstants do out := traceOpenATI env dep out
    if let some body := info.value? (allowOpaque := true) then
      for dep in body.getUsedConstants do out := traceOpenATI env dep out
  return out

-- 遍历 ATI.* 声明的类型和可取得的证明体。导入一个模块本身不算引用其全部定理。
-- 发现某个字段投影和输入类型含有该字段是两件不同的事，故两者分别检测。
set_option maxHeartbeats 4000000 in
run_cmd do
  let old := ``FinalAssembly.t19_final_fold
  let localResult := ``LocalDecision.t19_observed
  let finiteResult := ``OpenHistory.t19_final_finite
  let openResult := ``OpenHistory.t19_final_open
  let legacy := ``OpenHistory.Legacy.t19_final_fold_via_open
  let oldType := ``NoTruncation.RootReadout
  let oldCal := [``NoTruncation.RootReadout.completed, ``NoTruncation.rootChain,
    ``NoTruncation.root_stage, ``HistoricalReversal.EquivalenceAttempt.factual_finish,
    ``Identity.full, ``Identity.compatible_iff, ``RootAuthority.segment, ``AuditBridge.start_order]
  let stages := [oldType, ``NoTruncation.RootReadout.finish,
    ``HistoricalClosure.Context, ``HistoricalClosure.Context.resolved,
    ``NormativeDirection.Chain, ``NormativeDirection.Chain.doneAt,
    ``WindowProof.resolved, ``OpenHistory.OpenRoot, ``OpenHistory.pair_gap,
    ``LocalDecision.t19_prefix, ``T19Review.ReflectionInput.completed]
  for n in [old,legacy,openResult,finiteResult,localResult] do
    let used := traceOpenATI (← getEnv) n {}
    for k in oldCal ++ stages do
      logInfo m!"{n} | {k} | {used.contains k}"
      if n != old && oldCal.contains k && used.contains k then
        throwError m!"old terminal calibration {k} in {n}"
    if (n == openResult || n == finiteResult || n == localResult) && used.contains oldType then
      throwError m!"old record required in {n}"
    if n == localResult then
      for k in [``HistoricalClosure.Context, ``OpenHistory.OpenRoot,
          ``NormativeDirection.Chain, ``WindowProof.resolved] do
        if used.contains k then throwError m!"non-local input {k} in {n}"
