import ConditionalT19
import FiniteAudit

namespace ATI.Reconstruction.HistoricalReversal.Process.T19Review
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge JournalBoundary FinalBattle SourceClosure
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (r : PreviewRound S E B X A) (R : RootReadout S G I P E)
  (calls : S → G → G → Prop) (x : S) (V : ATI.FourScore.Reader)

open ATI.FourScore.Empirical

/-- Implementation route to the original goal. The equality 'direct' is
    an explicit identification of the held purpose's comparison procedure.
    It does not follow from a token identity or the model law. -/
theorem t19_from_predictions
    {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    {J : ContentReflection.Reflection S G} {birth H : Nat} {c : A}
    (reflected : ReflectionInput R x gs read star J)
    (h : PStarRound r R star birth H) (base : BaseRecords r R)
    (test : Audit2 V) (units : UnitChange V) (ne : Noncollapse V)
    {display : O → T19Closure.Rows}
    (law : Subdivision.ModelLaw (M := M) x r display resolved)
    (direct : gs star = (FourChoice.evaluated (gs star).purpose display V).general)
    (dom : Conforms (gs star) x) (sel : M.selected x c) :
    BoundEquivalenceGoal R r gs read x star ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    (∀ m, M.present x m → forecastRemaining R r c ≤ forecastRemaining R r m) ∧
    (∀ m, prior r resolved m = mean (records r m) (windowM R H)) := by
  have ad := (reflected_adoption R x reflected).1
  have audit := finite_audit test units ne
  have pref := physical_prefix r R h base (M.present x)
  have rep : Value.Represents (gs star) x (prior r resolved) := by
    rw [direct]
    exact FourChoice.own_order x r (ATI.FourScore.Origin.direct_four audit) law
      (Value.included (FourChoice.evaluated (gs star).purpose display V) x)
  have eq : BoundEquivalenceGoal R r gs read x star := by
    apply (adopted_equivalence_iff R r gs read x star ad).mpr
    intro m n hm hn
    exact (rep m n hm hn).trans (amount_order r pref hm hn)
  have adm := dom c sel
  refine ⟨eq,⟨adm.1,?_⟩,?_,fixed_prior r R h⟩
  · intro m hm
    exact Rat.not_lt.mp (fun lt => adm.2.2 ⟨m,hm,(rep m c hm adm.1).mpr lt⟩)
  · intro m hm
    exact Rat.not_lt.mp (fun lt =>
      excludes_after_equivalence R r gs read x star eq dom m c hm lt sel)

/-- Different states may use different roots, readers and predictions.
    On a commonly completed pair, an unchanged prior difference suffices.
    No unchanged ranking follows merely from an unchanged completion target. -/
theorem stable_comparison
    {R' : RootReadout S G I P E} {r' : PreviewRound S E B X A}
    {calls' : S → G → G → Prop} {x' : S} {V' : ATI.FourScore.Reader}
    {D D' done done' : A → A → Prop} {m n : A}
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (ok' : ¬ RootAuthority.Der R' (fun _ => False))
    (a : ATI.FourScore.Origin.Audit V) (a' : ATI.FourScore.Origin.Audit V')
    (s : Sourced (M := M) r R calls x V done D)
    (v : VetoSourced (M := M) r R calls x V done D)
    (s' : Sourced (M := M) r' R' calls' x' V' done' D')
    (v' : VetoSourced (M := M) r' R' calls' x' V' done' D')
    (hm : M.present x m) (hn : M.present x n) (hd : done m n)
    (hm' : M.present x' m) (hn' : M.present x' n) (hd' : done' m n)
    (same : prior r resolved m - prior r resolved n =
       prior r' resolved m - prior r' resolved n) : D m n ↔ D' m n := by
  rw [closure_partial r R calls x V ok s v hm hn hd,
    closure_partial r' R' calls' x' V' ok' s' v' hm' hn' hd',
    vRead_eq_prior r a,vRead_eq_prior r a,vRead_eq_prior r' a',vRead_eq_prior r' a']
  grind only

/-- Even with the same physical content and a fixed prior, erasing the
    selected purpose's ranking does not change the closed history. -/
theorem prior_silence (ok : ¬ RootAuthority.Der R (fun _ => False))
    (a : ATI.FourScore.Origin.Audit V)
    {m n : A} (hm : M.present x m) (hn : M.present x n)
    (lt : prior r resolved n < prior r resolved m) :
    ¬ VetoSourced (M := M) r R calls x V (fun _ _ => True) (fun _ _ => False) := by
  rw [← vRead_eq_prior r a resolved n,← vRead_eq_prior r a resolved m] at lt
  exact (silence_gap r R calls x V ok hm hn lt).2

#print axioms t19_from_predictions
#print axioms stable_comparison
#print axioms prior_silence
end
end ATI.Reconstruction.HistoricalReversal.Process.T19Review
