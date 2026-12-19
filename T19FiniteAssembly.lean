import T19OpenHistory
import T19FiniteFrontier

namespace ATI.Reconstruction.HistoricalReversal.Process.OpenHistory
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge JournalBoundary FinalBattle LocalDecision
open ATI.FourScore.Empirical
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}


/-- 只在本次决策时点重算最早前沿，保存原棘轮的过去输入。 -/
def updateFront (r : PreviewRound S E B X A) (menu : A → Prop)
    (past : Nat → Nat) (t : Nat) (ms : List A) (cover : ∀ m, menu m → m ∈ ms)
    (i : Nat) : Nat :=
  if i = t then Classical.choose (FiniteFrontier.exists_first r ms cover) else past i

theorem updateFront_first (r : PreviewRound S E B X A) (menu : A → Prop)
    (past : Nat → Nat) (t : Nat) (ms : List A) (cover : ∀ m, menu m → m ∈ ms) :
    FiniteFrontier.First r menu (updateFront r menu past t ms cover t) := by
  rw [updateFront,if_pos rfl]
  exact Classical.choose_spec (FiniteFrontier.exists_first r ms cover)

variable (R : OpenRoot S G I P E) (x : S) (r : PreviewRound S E B X A)
variable (calls : S → G → G → Prop) (V : ATI.FourScore.Reader)
variable {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    {J : ContentReflection.Reflection S G} {birth : Nat}

/-- 这个版本无需输入 FrontierBound。仍须本轮窗口确实取到按前沿生成的棘轮端点。 -/
theorem t19_final_finite {c : A} (past : Nat → Nat) (t : Nat)
    (ms : List A) (coverMenu : ∀ m, M.present x m → m ∈ ms)
    (target : TargetMatch R x gs read star J)
    (h : HistoryWindow R r star birth (WindowRatchet.ratchet (updateFront r (M.present x) past t ms coverMenu) t))
    (base : BaseRecords R r)
    (ok : ¬ Der R (fun _ => False))
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (cover : ∀ m, M.present x m → r.represented m)
    (src : Sourced (tape R x) (justified R) (calls x) (M.present x)
      (WindowRatchet.formedDone r) ((gs star).advances x) (vRead r V resolved) id)
    (veto : Sourced (tape R x) (justified R) (calls x) (M.present x)
      (WindowRatchet.formedDone r) ((gs star).advances x) (vRead r V resolved) Not)
    (dom : Conforms (gs star) x) (sel : M.selected x c)
    {rule : (A → Rat) → A} (issued : GeneralChoice.Uses rule (vRead r V resolved) c) :
    let F := Origin.fullHat r (Origin.simulate r rule (vRead r V resolved)) V resolved
    OpenGoal R x r gs read star ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    (∀ m, M.present x m → forecast R r c ≤ forecast R r m) ∧
    F = prior r resolved c ∧
    (∀ m, M.present x m → 0 ≤ F - prior r resolved m) ∧
    (∀ L', updateFront r (M.present x) past t ms coverMenu t ≤ r.start + L' → ∀ m n, M.present x m → M.present x n →
      ((descent R r).better m n ↔ (descent R (WindowRatchet.withLength r L')).better m n)) := by
  exact t19_final_open R x r calls V (updateFront r (M.present x) past t ms coverMenu) t
    target h base (updateFront_first r (M.present x) past t ms coverMenu).1.2
    ok fold units resp cover src veto dom sel issued

#print axioms t19_final_finite
end
end ATI.Reconstruction.HistoricalReversal.Process.OpenHistory
