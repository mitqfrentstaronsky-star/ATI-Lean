import RefusalBoundary
import RootReflection
import EmpiricalAudit

namespace ATI.Reconstruction.HistoricalReversal.Process.T19Review
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge JournalBoundary FinalBattle SourceClosure
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (r : PreviewRound S E B X A) (R : RootReadout S G I P E)
  (calls : S → G → G → Prop) (x : S) (V : ATI.FourScore.Reader)

open ATI.FourScore.Empirical
variable {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    {J : ContentReflection.Reflection S G} {birth H : Nat} {c : A}

/-- Having a completed comparison with the choice is sufficient. Positive
    sourcing, totality, a journal and a counterfactual pairing are unnecessary. -/
theorem t19_partial (ok : ¬ RootAuthority.Der R (fun _ => False))
    (audit : ATI.FourScore.Origin.Audit V) {done : A → A → Prop} {p : AdvancePurpose M}
    (veto : VetoSourced (M := M) r R calls x V done (p.advances x))
    (dom : Conforms p x) (sel : M.selected x c) :
    ∀ m, M.present x m → done m c → prior r resolved m ≤ prior r resolved c := by
  intro m hm hd
  have perm := dom c sel
  have no : ¬ vRead r V resolved c < vRead r V resolved m :=
    fun lt => perm.2.2 ⟨m,hm,carries r R calls x V ok veto hm perm.1 hd lt⟩
  rw [vRead_eq_prior r audit,vRead_eq_prior r audit] at no
  exact Rat.not_lt.mp no

theorem enough_coverage (ok : ¬ RootAuthority.Der R (fun _ => False))
    (audit : ATI.FourScore.Origin.Audit V) {done : A → A → Prop} {p : AdvancePurpose M}
    (veto : VetoSourced (M := M) r R calls x V done (p.advances x))
    (dom : Conforms p x) (sel : M.selected x c)
    (cover : ∀ m, M.present x m → m ≠ c → done m c) :
    GeneralChoice.Top (M.present x) (prior r resolved) c := by
  refine ⟨(dom c sel).1,?_⟩
  intro m hm
  by_cases e : m = c
  · rw [e]; exact Rat.le_refl
  exact t19_partial r R calls x V ok audit veto dom sel m hm (cover m hm e)

/-- One implementation in which BOTH sourcing clauses are theorems.
    The order comes from the agent's own prediction interface. Specifying
    this implementation for the held purpose is a substantive premise. -/
theorem sources_from_predictions (ok : ¬ RootAuthority.Der R (fun _ => False))
    (root : R.A.root x star) (pg : Progressed R x) (audit : ATI.FourScore.Origin.Audit V)
    {display : O → T19Closure.Rows}
    (law : Subdivision.ModelLaw (M := M) x r display resolved)
    (goal : PurposeStructure.Purpose M) (done : A → A → Prop) :
    let p := (FourChoice.evaluated goal display V).general
    Sourced (M := M) r R calls x V done (p.advances x) ∧
    VetoSourced (M := M) r R calls x V done (p.advances x) := by
  dsimp only
  rw [sourced_iff r R calls x V ok root pg, veto_iff r R calls x V ok root pg]
  have eq := FourChoice.own_order x r (ATI.FourScore.Origin.direct_four audit) law
    (Value.included (FourChoice.evaluated goal display V) x)
  constructor
  · intro m n hm hn _
    rw [vRead_eq_prior r audit,vRead_eq_prior r audit]
    exact (eq m n hm hn).mp
  · intro m n hm hn _
    rw [vRead_eq_prior r audit,vRead_eq_prior r audit]
    exact (eq m n hm hn).mpr

/-- Full-domain conditional result. H is the supplied window endpoint.
    The two complete-domain sourcing assumptions remain visible. -/
theorem t19_closed (reflected : ReflectionInput R x gs read star J)
    (h : PStarRound r R star birth H) (base : BaseRecords r R)
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (audit : ATI.FourScore.Origin.Audit V)
    (src : Sourced (M := M) r R calls x V (fun _ _ => True) ((gs star).advances x))
    (veto : VetoSourced (M := M) r R calls x V (fun _ _ => True) ((gs star).advances x))
    (dom : Conforms (gs star) x) (sel : M.selected x c)
    {rule : (A → Rat) → A} (issued : GeneralChoice.Uses rule (vRead r V resolved) c) :
    let F := Origin.fullHat r (Origin.simulate r rule (vRead r V resolved)) V resolved
    BoundEquivalenceGoal R r gs read x star ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    (∀ m, M.present x m → forecastRemaining R r c ≤ forecastRemaining R r m) ∧
    F = prior r resolved c ∧
    (∀ m, M.present x m → 0 ≤ F - prior r resolved m) ∧
    (∀ m, prior r resolved m = mean (records r m) (windowM R H)) := by
  have ad := (reflected_adoption R x reflected).1
  have pref := physical_prefix r R h base (M.present x)
  have eq : BoundEquivalenceGoal R r gs read x star := by
    apply (adopted_equivalence_iff R r gs read x star ad).mpr
    intro m n hm hn
    have e := closure_partial r R calls x V ok src veto hm hn trivial
    rw [vRead_eq_prior r audit,vRead_eq_prior r audit] at e
    exact e.trans (amount_order r pref hm hn)
  have top := enough_coverage r R calls x V ok audit veto dom sel (fun _ _ _ => trivial)
  have f := Origin.calibrated r (Origin.simulate r rule (vRead r V resolved)) audit resolved issued
  refine ⟨eq,top,?_,f,?_,fixed_prior r R h⟩
  · intro m hm
    exact Rat.not_lt.mp fun lt =>
      excludes_after_equivalence R r gs read x star eq dom m c hm lt sel
  · intro m hm
    have le := top.2 m hm
    rw [f]
    grind only

/-- Replacing the order by silence preserves reflection, D7 conformity and
    positive sourcing. Full negative sourcing fails as soon as two readings
    differ. All other data, including the physical round, are unchanged. -/
theorem erased_reflection_gap (reflected : ReflectionInput R x gs read star J)
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (dom : Conforms (gs star) x) {m n : A} (hm : M.present x m) (hn : M.present x n)
    (lt : vRead r V resolved n < vRead r V resolved m) :
    ReflectionInput R x (erased gs) read star J ∧
    AdoptedJoint R (erased gs) read x star ∧ Conforms (erased gs star) x ∧
    Sourced (M := M) r R calls x V (fun _ _ => True) ((erased gs star).advances x) ∧
    ¬ VetoSourced (M := M) r R calls x V (fun _ _ => True) ((erased gs star).advances x) := by
  have h := reflection_survives_erasure R x reflected
  exact ⟨h,(reflected_adoption R x h).1,erased_conforms gs x star dom,
    silence_gap r R calls x V ok hm hn lt⟩

#print axioms t19_partial
#print axioms enough_coverage
#print axioms sources_from_predictions
#print axioms t19_closed
#print axioms erased_reflection_gap
end
end ATI.Reconstruction.HistoricalReversal.Process.T19Review
