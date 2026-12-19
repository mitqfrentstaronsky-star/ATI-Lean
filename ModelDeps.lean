import Lean
import V3.T19ModelEvaluation

open Lean ATI.Reconstruction

private partial def followProof (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n || !(n.toString.startsWith "ATI.") then return seen
  let mut out := seen.insert n
  if let some info := env.find? n then
    for dep in info.type.getUsedConstants do
      out := followProof env dep out
    if let some body := info.value? (allowOpaque := true) then
      for dep in body.getUsedConstants do
        out := followProof env dep out
  return out

open ATI.Reconstruction.HistoricalReversal.Process
run_cmd do
  let keys := [``Self.sound,``Self.complete,``ModelEvaluation.answered,``ModelEvaluation.answered_cost,``ModelEvaluation.outcome,``Recognition.scan,``ModelEvaluation.tie_from_score,``Self.generated_self,``RootAuthority.updated_norm,``RootAuthority.choice,``T19.t19_after_completed_independent_reflection,``D7Action.PurposeDominance.strict_direction]
  for n in [``ModelEvaluation.minimum, ``ModelEvaluation.ordered_min, ``ModelEvaluation.answered_cost] do
    let used := followProof (← getEnv) n {}
    for k in keys do logInfo m!"{n} | {k} | {used.contains k}"
