import Lean
import T19SignalDecision

-- The direct signal route must remain independent of the older linear-map argument.
#check_failure ATI.Reconstruction.LMCAdditive.additive_eval_eq_expectation
#check_failure ATI.T19Interface

open Lean ATI.Reconstruction
open ATI.Reconstruction.HistoricalReversal.Process
open ATI.Reconstruction.HistoricalReversal.Process.PresentRound

private partial def signalDeps (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n || !(n.toString.startsWith "ATI.") then return seen
  let mut out := seen.insert n
  if let some info := env.find? n then
    for dep in info.type.getUsedConstants do out := signalDeps env dep out
    if let some body := info.value? (allowOpaque := true) then
      for dep in body.getUsedConstants do out := signalDeps env dep out
  return out

-- 新证明逐条审计。对直接的数值推导及单轮决策另外递归检查使用的定义和证明。
set_option maxHeartbeats 12000000 in
run_cmd do
  let entries := [
    ``ATI.FourScore.Revision.open_support,
    ``ATI.FourScore.Revision.marginal,
    ``ATI.FourScore.Revision.bayes,
    ``ATI.FourScore.Revision.before,
    ``ATI.FourScore.Revision.after,
    ``ATI.FourScore.Revision.certain,
    ``ATI.FourScore.Revision.bracket,
    ``ATI.FourScore.Revision.translate,
    ``ATI.FourScore.Revision.shift,
    ``ATI.FourScore.Revision.twice,
    ``ATI.FourScore.Revision.folded,
    ``ATI.FourScore.Revision.probe_bounds,
    ``ATI.FourScore.Revision.poles,
    ``ATI.FourScore.Revision.four_of_interior,
    ``ATI.FourScore.Revision.units,
    ``ATI.FourScore.Revision.relative_of_two,
    ``ATI.FourScore.Revision.weak_iff,
    ``ATI.FourScore.Revision.changes,
    ``ATI.FourScore.Revision.one_of_four,
    ``ATI.FourScore.Revision.response_iff_signal,
    ``ATI.FourScore.Revision.responds,
    ``ATI.FourScore.Revision.exact_strength,
    ``ATI.FourScore.Revision.expected,
    ``ATI.FourScore.Revision.four,
    ``ATI.FourScore.Revision.compatible,
    ``ATI.FourScore.Revision.weak_counterexample,
    ``ATI.FourScore.Revision.max_binary,
    ``ATI.FourScore.Signal.conditional,
    ``ATI.FourScore.Signal.interval,
    ``ATI.FourScore.Signal.cross,
    ``ATI.FourScore.Signal.binary,
    ``ATI.FourScore.Signal.center,
    ``ATI.FourScore.Signal.sure,
    ``ATI.FourScore.Signal.halves,
    ``ATI.FourScore.Signal.pairs,
    ``ATI.FourScore.Signal.four,
    ``ATI.FourScore.Signal.three,
    ``ATI.FourScore.Signal.expected,
    ``ATI.FourScore.Signal.test_of_four,
    ``ATI.FourScore.Signal.test_iff_three,
    ``ATI.FourScore.Signal.compatible,
    ``ATI.FourScore.Signal.max_fails_open,
    ``ATI.FourScore.Signal.condition,
    ``ATI.FourScore.Signal.signal_law,
    ``ATI.FourScore.Signal.audit,
    ``ATI.FourScore.Signal.realize,
    ``ATI.FourScore.Signal.seprob_iff,
    ``ATI.FourScore.Signal.seprob_expected,
    ``ATI.FourScore.Signal.same_model,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.SameQuantity.gap_invariant,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.SameQuantity.front_invariant,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.SameQuantity.window_invariant,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.SameQuantity.actual_error,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.SameQuantity.future_only_iff,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.SameQuantity.error_bound,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.SameQuantity.nine_six,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.SameQuantity.reforecast,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.signal_reading,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.signal_paths,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.t19_signal_fact,
    ``ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.t19_signal_held]
  for n in entries do
    let deps ← Lean.collectAxioms n
    for a in deps do
      if !([``propext, ``Classical.choice, ``Quot.sound].contains a) then
        throwError m!"unexpected dependency {a} in {n}"
    logInfo m!"verified signal result {n} | {deps}"
  logInfo m!"Signal audit passed for {entries.length} public results"
  let blocked := [``ATI.FourScore.Fold.Fold, ``ATI.FourScore.Fold.ProbabilityMatters,
    ``ATI.FourScore.Empirical.UnitChange, ``ATI.FourScore.Fold.expected_of_response,
    ``ATI.FourScore.Origin.Audit, ``ATI.FourScore.Revision.SEProbAudit,
    ``ATI.FourScore.Witness.expected, ``ATI.FourScore.Signal.test_iff_three,
    ``PStar.t19_star, ``PStar.t19_star_open, ``PStar.faithful,
    ``PresentRound.loss, ``PresentRound.corrected, ``NoTruncation.RootReadout,
    ``HistoricalClosure.Context, ``OpenHistory.OpenRoot, ``Facts.Possible]
  for n in [``ATI.FourScore.Signal.seprob_expected, ``PStar.signal_reading,
      ``PStar.signal_paths, ``PStar.t19_signal_fact] do
    let used := signalDeps (← getEnv) n {}
    for a in blocked do
      if used.contains a then throwError m!"unexpected {a} in {n}"
    for a in [``ATI.FourScore.Signal.interval, ``ATI.FourScore.Signal.binary,
        ``ATI.FourScore.Signal.center, ``ATI.FourScore.Signal.condition,
        ``ATI.FourScore.unique_value] do
      if !(used.contains a) then throwError m!"missing {a} in {n}"
    logInfo m!"direct proof checked {n}"
  let used := signalDeps (← getEnv) ``PStar.t19_signal_fact {}
  for a in [``LocalDecision.route_le, ``PresentRound.direct_routes,
      ``PStar.SameQuantity.actual_error, ``PStar.SameQuantity.front_invariant] do
    if !(used.contains a) then throwError m!"missing {a} in factual theorem"
