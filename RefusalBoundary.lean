import SourceClosure

namespace ATI.Reconstruction.HistoricalReversal.Process.T19Review
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge JournalBoundary FinalBattle SourceClosure
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (r : PreviewRound S E B X A) (R : RootReadout S G I P E)
  (calls : S → G → G → Prop) (x : S) (V : ATI.FourScore.Reader)

variable {done D : A → A → Prop} {g : G}

/-- Any derivation really has a finite root trace. No consistency or progress needed. -/
theorem refusal_trace {p u v} (l : RefusalP r R calls x V p u v) :
    ∃ origin, RootAuthority.Trace R calls x origin p := by
  induction l with
  | start hr => exact ⟨_, .start hr⟩
  | delegate op call _ ih =>
    obtain ⟨a, t⟩ := ih
    exact ⟨a, .via op call t⟩
  | left _ _ ih | right _ _ ih => exact ih

theorem child_refusal {p u v} (child : ¬ R.A.root x p)
    (l : RefusalP r R calls x V p u v) :
    ∃ q, R.A.operative x p ∧ calls x p q ∧ Lifecycle.Rooted R.A calls x q := by
  obtain ⟨a,t⟩ := refusal_trace r R calls x V l
  cases t with
  | start h => exact (child h).elim
  | via op call t => exact ⟨_,op,call,(RootAuthority.trace_iff R calls x _).mpr ⟨_,t⟩⟩

theorem carries (ok : ¬ RootAuthority.Der R (fun _ => False))
    (h : VetoSourced (M := M) r R calls x V done D)
    {m n} (hm : M.present x m) (hn : M.present x n) (hd : done m n)
    (lt : vRead r V resolved n < vRead r V resolved m) : D m n := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,l⟩ := h m n hm hn hd no
  exact soundA_no r R calls x V ok (refusalP_sub r R calls x V l) lt

/-- Negative sourcing is exactly the positive transmission requirement
    on this domain. The backward direction uses completeness. -/
theorem veto_iff (ok : ¬ RootAuthority.Der R (fun _ => False))
    (root : R.A.root x g) (pg : Progressed R x) :
    VetoSourced (M := M) r R calls x V done D ↔
    ∀ m n, M.present x m → M.present x n → done m n →
      vRead r V resolved n < vRead r V resolved m → D m n := by
  constructor
  · exact fun h _ _ hm hn hd => carries r R calls x V ok h hm hn hd
  · exact fun h m n hm hn hd no => ⟨g, refusalP_complete r R calls x V ok root pg
      m n (Rat.not_lt.mp (mt (h m n hm hn hd) no))⟩

theorem sourced_iff (ok : ¬ RootAuthority.Der R (fun _ => False))
    (root : R.A.root x g) (pg : Progressed R x) :
    Sourced (M := M) r R calls x V done D ↔
    ∀ m n, M.present x m → M.present x n → done m n →
      D m n → vRead r V resolved n < vRead r V resolved m := by
  constructor
  · intro h m n hm hn hd yes
    obtain ⟨_,l⟩ := h m n hm hn hd yes
    exact soundA r R calls x V ok (licenseP_sub r R calls x V l)
  · exact fun h m n hm hn hd yes => ⟨g, licenseP_complete r R calls x V ok root pg
      m n (h m n hm hn hd yes)⟩

/-- A genuine strict difference witnesses the failure of negative sourcing
    from positive sourcing, even if every comparison is in scope. -/
theorem silence_gap (ok : ¬ RootAuthority.Der R (fun _ => False))
    {m n} (hm : M.present x m) (hn : M.present x n)
    (lt : vRead r V resolved n < vRead r V resolved m) :
    Sourced (M := M) r R calls x V (fun _ _ => True) (fun _ _ => False) ∧
    ¬ VetoSourced (M := M) r R calls x V (fun _ _ => True) (fun _ _ => False) :=
  ⟨fun _ _ _ _ _ h => h.elim, fun v => carries r R calls x V ok v hm hn trivial lt⟩

/- A real nonoptimal D7 selection with a truthful prediction table. -/
open WindowWitness WindowWitness.A in
theorem coverage_counterexample (delegate : Nat → Unit → Unit → Prop) :
    Self.Updated Example.src team actualAt 0 () ∧
    Subdivision.ModelLaw (M := agency) 0 trial display resolved ∧
    Conforms (team ()) 0 ∧ agency.selected 0 sure ∧
    (Sourced (M := agency) trial Example.src delegate 0 V (fun _ _ => False)
      ((team ()).advances 0) ∧
    VetoSourced (M := agency) trial Example.src delegate 0 V (fun _ _ => False)
      ((team ()).advances 0)) ∧
    ¬ GeneralChoice.Top (agency.present 0) (prior trial resolved) sure := by
  refine ⟨updated.content,model_law,(causal 0 rfl).1,command.1,
    vacuous_outside trial Example.src delegate 0 V,?_⟩
  intro top
  exact Rat.not_lt.mpr (top.2 risky trivial) bad

/-- Only comparisons directed against the selected action are needed.
    This equivalence is an audit, not a definition of completion. -/
theorem selected_veto_iff_top (ok : ¬ RootAuthority.Der R (fun _ => False))
    (root : R.A.root x g) (pg : Progressed R x) (audit : ATI.FourScore.Origin.Audit V)
    {p : AdvancePurpose M} {c : A} (dom : Conforms p x) (sel : M.selected x c) :
    VetoSourced (M := M) r R calls x V (fun _ n => n = c) (p.advances x) ↔
    GeneralChoice.Top (M.present x) (prior r resolved) c := by
  rw [veto_iff r R calls x V ok root pg]
  have perm := dom c sel
  constructor
  · intro h
    refine ⟨perm.1,?_⟩
    intro m hm
    have k := h m c hm perm.1 rfl
    rw [vRead_eq_prior r audit, vRead_eq_prior r audit] at k
    exact Rat.not_lt.mp (fun lt => perm.2.2 ⟨m,hm,k lt⟩)
  · rintro top m _ hm _ rfl lt
    rw [vRead_eq_prior r audit, vRead_eq_prior r audit] at lt
    exact (Rat.not_lt.mpr (top.2 m hm) lt).elim

#print axioms refusal_trace
#print axioms child_refusal
#print axioms carries
#print axioms veto_iff
#print axioms sourced_iff
#print axioms silence_gap
#print axioms coverage_counterexample
#print axioms selected_veto_iff_top
end
end ATI.Reconstruction.HistoricalReversal.Process.T19Review
