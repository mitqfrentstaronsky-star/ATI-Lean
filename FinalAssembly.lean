import DecisionScope
import WindowRatchet

/- 固定窗口、模型形成的比较与 P-SRC 来源封闭的联合推论。 -/
namespace ATI.Reconstruction.HistoricalReversal.Process.FinalAssembly
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge JournalBoundary FinalBattle SourceClosure
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (r : PreviewRound S E B X A) (R : RootReadout S G I P E)
  (calls : S → G → G → Prop) (x : S) (V : ATI.FourScore.Reader)

/-- 由模型形成的 done 上的来源封闭，在表征域一致时提升到全域。 -/
theorem lift_sourced {D : A → A → Prop} (same : SamePreviewDomain (M := M) x r)
    (h : Sourced (M := M) r R calls x V (WindowRatchet.formedDone r) D) :
    Sourced (M := M) r R calls x V (fun _ _ => True) D :=
  fun m n hm hn _ => h m n hm hn ⟨(same m).mp hm, (same n).mp hn⟩

theorem lift_veto {D : A → A → Prop} (same : SamePreviewDomain (M := M) x r)
    (h : VetoSourced (M := M) r R calls x V (WindowRatchet.formedDone r) D) :
    VetoSourced (M := M) r R calls x V (fun _ _ => True) D :=
  fun m n hm hn _ => h m n hm hn ⟨(same m).mp hm, (same n).mp hn⟩

open ATI.FourScore.Empirical in
/-- T19 总定理（合并版）。
    窗口端点 = 决策时刻 t 的棘轮值 B t；done 由试评模型形成；
    Audit 由 sure + masked + UnitChange + Noncollapse 推出（不含 complements）；
    结论另含：在越过前沿的任意更长窗口（包括 τ_R）上，下降规范排序不变。 -/
theorem t19_final {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    {J : ContentReflection.Reflection S G} {birth : Nat} {c : A}
    (front : Nat → Nat) (t : Nat)
    (reflected : T19Review.ReflectionInput R x gs read star J)
    (h : T19Review.PStarRound r R star birth (WindowRatchet.ratchet front t))
    (base : T19Review.BaseRecords r R)
    (fb : WindowRatchet.FrontierBound r (M.present x) (front t))
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (a2 : Audit2 V) (units : UnitChange V) (ne : Noncollapse V)
    (same : SamePreviewDomain (M := M) x r)
    (src : Sourced (M := M) r R calls x V (WindowRatchet.formedDone r) ((gs star).advances x))
    (veto : VetoSourced (M := M) r R calls x V (WindowRatchet.formedDone r) ((gs star).advances x))
    (dom : Conforms (gs star) x) (sel : M.selected x c)
    {rule : (A → Rat) → A} (issued : GeneralChoice.Uses rule (vRead r V resolved) c) :
    let F := Origin.fullHat r (Origin.simulate r rule (vRead r V resolved)) V resolved
    BoundEquivalenceGoal R r gs read x star ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    (∀ m, M.present x m → forecastRemaining R r c ≤ forecastRemaining R r m) ∧
    F = prior r resolved c ∧
    (∀ m, M.present x m → 0 ≤ F - prior r resolved m) ∧
    (∀ L', front t ≤ r.start + L' → ∀ m n, M.present x m → M.present x n →
      ((descentV R r).better m n ↔ (descentV R (WindowRatchet.withLength r L')).better m n)) := by
  have audit := finite_audit a2 units ne
  have main := T19Review.t19_closed r R calls x V reflected h base ok audit
    (lift_sourced r R calls x V same src) (lift_veto r R calls x V same veto) dom sel issued
  obtain ⟨g1, g2, g3, g4, g5, _⟩ := main
  refine ⟨g1, g2, g3, g4, g5, ?_⟩
  intro L' hL' m n hm hn
  have hl : front t ≤ r.start + r.length := by
    rw [h.endpoint]; exact WindowRatchet.front_le_ratchet front t
  exact WindowRatchet.descent_window_invariant R r fb hl hL' hm hn

#print axioms t19_final
end
end ATI.Reconstruction.HistoricalReversal.Process.FinalAssembly
