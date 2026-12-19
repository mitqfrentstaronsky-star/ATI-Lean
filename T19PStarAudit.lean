import Lean
import T19PStarExample
open Lean ATI.Reconstruction
open ATI.Reconstruction.HistoricalReversal.Process
private partial def traceStarATI (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n || !(n.toString.startsWith "ATI.") then return seen
  let mut out := seen.insert n
  if let some info := env.find? n then
    for dep in info.type.getUsedConstants do out := traceStarATI env dep out
    if let some body := info.value? (allowOpaque := true) then
      for dep in body.getUsedConstants do out := traceStarATI env dep out
  return out

open ATI.Reconstruction.HistoricalReversal.Process.PresentRound
-- 核对所有新增公开结论，同时防止把本次选择建立在终局校准和旧的损失平移上。
set_option maxHeartbeats 7000000 in
run_cmd do
  let localResults := [``PStar.t19_star, ``PStar.t19_star_top, ``PStar.t19_star_process,
    ``PStar.same_endpoint, ``PStar.faithful, ``PStar.replay_value]
  let allResults := localResults ++ [``PStar.t19_star_bound, ``PStar.t19_star_open]
  let pastOnly := [``NoTruncation.RootReadout, ``HistoricalClosure.Context,
    ``HistoricalClosure.Context.resolved, ``HistoricalRoots.Eligible, ``Facts.Possible,
    ``OpenHistory.OpenRoot, ``NormativeDirection.Chain, ``NormativeDirection.Chain.doneAt,
    ``WindowProof.resolved]
  let forbidden := [``NoTruncation.RootReadout.completed, ``PresentRound.adjusted,
    ``PresentRound.loss, ``PresentRound.corrected, ``PresentRound.equal_loss_order,
    ``PresentRound.gap_iff_loss, ``PresentRound.no_fail_loss]
  for n in allResults do
    let used := traceStarATI (← getEnv) n {}
    for k in forbidden ++ (if localResults.contains n then pastOnly else []) do
      if used.contains k then throwError m!"unexpected dependency {k} in {n}"
    logInfo m!"dependency check passed {n}"
  let required := [``ATI.TargetHistory.Q, ``StarProcess.full,
    ``ATI.FourScore.Fold.expected_of_response, ``PresentRound.t19_veto]
  let used := traceStarATI (← getEnv) ``PStar.t19_star_process {}
  for k in required do
    if !(used.contains k) then throwError m!"missing {k} in process theorem"
    logInfo m!"positive dependency check passed {k}"
  let entries := [
    ``ATI.Reconstruction.StarProcess.split_events,
    ``ATI.Reconstruction.StarProcess.local_failure,
    ``ATI.Reconstruction.StarProcess.reached_iff,
    ``ATI.Reconstruction.StarProcess.first_completion,
    ``ATI.Reconstruction.StarProcess.possible,
    ``ATI.Reconstruction.StarProcess.not_yet,
    ``ATI.Reconstruction.StarProcess.possible_of_content,
    ``ATI.Reconstruction.StarProcess.full,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.failure_inside,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.process_sheet,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.tag_justified,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.raw_data,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.same_rows,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.sheet_eq,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.score_eq,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.expected_eq,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.zero_loss,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.faithful,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.physical_front,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.same_endpoint,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.t19_star_top,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.t19_star,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.t19_star_open,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.t19_star_bound,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.replay,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.replay_value,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.t19_star_process,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.covered_past,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine.old_not_star,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine.original_row,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine.numbers,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine.common_cut,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine.wrong_direction,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine.target,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine.identified,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine.faithful_order,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine.backed,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine.conform,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine.pick_nine,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine.changed_events,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.Nine.long_root]
  for n in entries do
    let deps ← Lean.collectAxioms n
    for a in deps do
      if !([``propext, ``Classical.choice, ``Quot.sound].contains a) then
        throwError m!"unexpected dependency {a} in {n}"
    logInfo m!"standard axioms checked {n} | {deps}"
