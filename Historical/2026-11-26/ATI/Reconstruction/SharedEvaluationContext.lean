import ATI.Reconstruction.RepresentedPStarOutcome

/-!
One current conditional model is shared by the solvers at each synchronized
representational frontier. `tEnd` bounds evaluation coverage; it is not the
physical time at which a solver must run. Identifying this supplied endpoint
with a particular P* lifecycle endpoint requires a separate witness.

This module does not certify the supplied model's full P* semantic fidelity.
-/
namespace ATI.Reconstruction.SharedEvaluation

open FirstOrderPolicy RepresentedPStarOutcome

structure SharedEvaluationContext (Means : Type*) where
  tEnd : Nat
  modelAt : Nat → PStarSemanticOutcomeModel Means

/-- Local coverage frontiers, all within the one supplied evaluation window. -/
structure SolverFrontiers (tEnd : Nat) where
  bb : Nat
  mcts : Nat
  voc : Nat
  mpc : Nat
  bb_le_end : bb ≤ tEnd
  mcts_le_end : mcts ≤ tEnd
  voc_le_end : voc ≤ tEnd
  mpc_le_end : mpc ≤ tEnd

def sharedFrontier {tEnd : Nat} (F : SolverFrontiers tEnd) : Nat :=
  max F.bb (max F.mcts (max F.voc F.mpc))

theorem bb_le_shared {tEnd : Nat} (F : SolverFrontiers tEnd) :
    F.bb ≤ sharedFrontier F := by
  simp [sharedFrontier]

theorem mcts_le_shared {tEnd : Nat} (F : SolverFrontiers tEnd) :
    F.mcts ≤ sharedFrontier F := by
  simp [sharedFrontier]

theorem voc_le_shared {tEnd : Nat} (F : SolverFrontiers tEnd) :
    F.voc ≤ sharedFrontier F := by
  simp [sharedFrontier]

theorem mpc_le_shared {tEnd : Nat} (F : SolverFrontiers tEnd) :
    F.mpc ≤ sharedFrontier F := by
  simp [sharedFrontier]

theorem shared_le_tEnd {tEnd : Nat} (F : SolverFrontiers tEnd) :
    sharedFrontier F ≤ tEnd := by
  simp only [sharedFrontier, max_le_iff]
  exact ⟨F.bb_le_end, F.mcts_le_end, F.voc_le_end, F.mpc_le_end⟩

/-- The single objective read from the agent's shared current model. -/
def SharedJ {Means : Type*} (V : PureQEvaluator)
    (ctx : SharedEvaluationContext Means) (F : SolverFrontiers ctx.tEnd)
    (m : Means) : ℝ :=
  ProspectiveJ V (ctx.modelAt (sharedFrontier F)) m

/-- The same model-relative expectation at full evaluation-window coverage. -/
def EndJ {Means : Type*} (V : PureQEvaluator)
    (ctx : SharedEvaluationContext Means) (m : Means) : ℝ :=
  ProspectiveJ V (ctx.modelAt ctx.tEnd) m

theorem SharedJ_eq_EndJ {Means : Type*} (V : PureQEvaluator)
    (ctx : SharedEvaluationContext Means) (F : SolverFrontiers ctx.tEnd)
    (m : Means) (h : sharedFrontier F = ctx.tEnd) :
    SharedJ V ctx F m = EndJ V ctx m := by
  simp [SharedJ, EndJ, h]

end ATI.Reconstruction.SharedEvaluation
