import Lean
import T19ConcreteBridge
import T19ScopeBoundary
import T19ComparisonPaths
open Lean ATI.Reconstruction
open ATI.Reconstruction.HistoricalReversal.Process
private partial def tracePrefixATI (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n || !(n.toString.startsWith "ATI.") then return seen
  let mut out := seen.insert n
  if let some info := env.find? n then
    for dep in info.type.getUsedConstants do out := tracePrefixATI env dep out
    if let some body := info.value? (allowOpaque := true) then
      for dep in body.getUsedConstants do out := tracePrefixATI env dep out
  return out

-- 区分本轮决策、回接旧目标这两个层次。检查 ATI 命名空间内声明的类型和可取得的证明体。
set_option maxHeartbeats 4000000 in
run_cmd do
  let localResults := [``PresentRound.t19_replay, ``PresentRound.extension_invariant,
    ``PresentRound.t19_present_window, ``PresentRound.first_iff]
  let forbidden := [``NoTruncation.RootReadout, ``NoTruncation.RootReadout.completed,
    ``HistoricalClosure.Context, ``HistoricalClosure.Context.resolved,
    ``HistoricalRoots.Eligible, ``Facts.Possible, ``OpenHistory.OpenRoot,
    ``NormativeDirection.Chain, ``NormativeDirection.Chain.doneAt, ``WindowProof.resolved,
    ``RootAuthority.segment]
  let others := [``PresentRound.t19_link, ``PresentRound.t19_bound_now]
  for n in localResults ++ others do
    let used := tracePrefixATI (← getEnv) n {}
    for k in forbidden do
      logInfo m!"{n} | {k} | {used.contains k}"
      if (localResults.contains n || k == ``NoTruncation.RootReadout.completed) && used.contains k then
        throwError m!"unexpected dependency {k} in {n}"
    if n == ``PresentRound.t19_replay then
      for k in [``LocalDecision.t19_observed, ``ATI.Quantity.Q,
          ``ATI.FourScore.Fold.expected_of_response, ``WindowRatchet.ratchet] do
        logInfo m!"positive check {n} | {k} | {used.contains k}"
        if !(used.contains k) then throwError m!"expected dependency {k} missing from {n}"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in localResults ++ others ++ [``ScopeBoundary.cannot_decide_from_prefix,
      ``OpenHistory.hit_cost, ``OpenHistory.target_hit_cost, ``OpenHistory.source_local_iff,
      ``LocalDecision.certificate_shape, ``PresentRound.t19_present,
      ``PresentRound.corrected, ``PresentRound.bridge, ``PresentRound.gap_iff_loss,
      ``PresentRound.FailureExample.example_checked, ``PresentRound.FailureExample.goal_separation,
      ``PresentRound.FailureExample.different_call, ``PresentRound.FailureExample.different_source] do
    let deps ← Lean.collectAxioms n
    for a in deps do
      if !(allowed.contains a) then throwError m!"unapproved dependency {a} in {n}"
    logInfo m!"axioms checked {n} | {deps}"
