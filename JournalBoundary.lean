import V3.T19AuditBridge

/- External logical-strength check for ATI_T19_Merged_AuditBridge_20261218.
   Run from its root with lake env lean JournalBoundary.lean.
   All existing definitions are imported unmodified. -/
namespace ATI.Reconstruction.HistoricalReversal.Process.JournalBoundary
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (r : PreviewRound S E B X A) (R : RootReadout S G I P E)
  (calls : S → G → G → Prop) (x : S) (V : ATI.FourScore.Reader)

/- The only comparisons constrained by the existence of such a journal
   are those directed at the designated incumbent. No D7 premise here. -/
def Agrees (menu : A → Prop) (c : A) (D : A → A → Prop) : Prop :=
  ∀ m, menu m → m ≠ c → (D m c ↔ vRead r V resolved c < vRead r V resolved m)

private theorem log_exact {valid : Finding A → Prop}
    (sound : ∀ a b s, valid ⟨a,b,s⟩ →
      (s = true ↔ vRead r V resolved b < vRead r V resolved a))
    (complete : ∀ a b, valid ⟨a,b,decide (vRead r V resolved b < vRead r V resolved a)⟩)
    {menu : A → Prop} (ms : List A) (scope : ∀ a, menu a ↔ a ∈ ms)
    (c : A) (D : A → A → Prop) :
    (∃ L : Journal A,
      (∀ f ∈ L, valid f → (D f.challenger f.incumbent ↔ f.yes = true)) ∧
      (∀ m, menu m → m ≠ c → ∃ s, (⟨m,c,s⟩ : Finding A) ∈ L ∧ valid ⟨m,c,s⟩)) ↔
    Agrees r V menu c D := by
  classical
  constructor
  · rintro ⟨L,binds,done⟩ m hm ne
    obtain ⟨s,hf,ok⟩ := done m hm ne
    exact (binds _ hf ok).trans (sound m c s ok)
  · intro h
    let others := ms.filter (fun a => decide (a ≠ c))
    refine ⟨fullJournal r V others c,?_,?_⟩
    · intro f hf ok
      obtain ⟨m,mem,rfl⟩ := List.mem_map.mp hf
      obtain ⟨hm,ne⟩ := List.mem_filter.mp mem
      exact (h m ((scope m).mpr hm) (of_decide_eq_true ne)).trans (sound m c _ ok).symm
    · intro m hm ne
      have mem : m ∈ others :=
        List.mem_filter.mpr ⟨(scope m).mp hm,decide_eq_true ne⟩
      exact ⟨_,List.mem_map.mpr ⟨m,mem,rfl⟩,complete m c⟩

theorem exactA (ok : ¬ RootAuthority.Der R (fun _ => False))
    {p : G} (root : R.A.root x p) (op : OpenCut R)
    {menu : A → Prop} (ms : List A) (scope : ∀ a, menu a ↔ a ∈ ms)
    (c : A) (D : A → A → Prop) :
    (∃ L, PracticalA r R calls x V L D ∧ ExaminedA r R calls x V L menu c) ↔
    Agrees r V menu c D :=
  log_exact r V (valid := ValidA r R calls x V)
    (fun _ _ _ => truthfulA r R calls x V ok)
    (validA_complete r R calls x V ok root op) ms scope c D

theorem exactP (ok : ¬ RootAuthority.Der R (fun _ => False))
    {p : G} (root : R.A.root x p) (pg : Progressed R x)
    {menu : A → Prop} (ms : List A) (scope : ∀ a, menu a ↔ a ∈ ms)
    (c : A) (D : A → A → Prop) :
    (∃ L, PracticalP r R calls x V L D ∧ ExaminedP r R calls x V L menu c) ↔
    Agrees r V menu c D :=
  log_exact r V (valid := ValidP r R calls x V)
    (fun _ _ _ => truthfulP r R calls x V ok)
    (validP_complete r R calls x V ok root pg) ms scope c D

/- Fix the actual purpose, the actual selected command, and its D7 conformity.
   The converse constructs a possible log. It does not infer that the agent
   in fact produced it. No comparison among losing alternatives is needed. -/
theorem agrees_iff_top {g : AdvancePurpose M} {c : A}
    (dom : AdvanceDefinition.Conforms g x) (sel : M.selected x c)
    (audit : ATI.FourScore.Origin.Audit V) :
    Agrees r V (M.present x) c (g.advances x) ↔
    GeneralChoice.Top (M.present x) (prior r resolved) c := by
  have perm := dom c sel
  have absent (m : A) (hm : M.present x m) : ¬g.advances x m c :=
    fun h => perm.2.2 ⟨m,hm,h⟩
  have val := vRead_eq_prior r audit resolved
  constructor
  · intro h
    refine ⟨perm.1,?_⟩
    intro m hm
    by_cases ne : m = c
    · rw [ne]; exact Rat.le_refl
    have no := mt (h m hm ne).mpr (absent m hm)
    rw [val,val] at no
    grind only
  · intro top m hm _
    rw [val,val]
    exact iff_of_false (absent m hm) (by have := top.2 m hm; grind only)

theorem boundaryA (ok : ¬ RootAuthority.Der R (fun _ => False))
    {p : G} (root : R.A.root x p) (op : OpenCut R)
    (ms : List A) (scope : ∀ a, M.present x a ↔ a ∈ ms)
    {g : AdvancePurpose M} {c : A}
    (dom : AdvanceDefinition.Conforms g x) (sel : M.selected x c)
    (audit : ATI.FourScore.Origin.Audit V) :
    (∃ L, PracticalA r R calls x V L (g.advances x) ∧
      ExaminedA r R calls x V L (M.present x) c) ↔
    GeneralChoice.Top (M.present x) (prior r resolved) c :=
  (exactA r R calls x V ok root op ms scope c _).trans
    (agrees_iff_top r x V dom sel audit)

theorem boundaryP (ok : ¬ RootAuthority.Der R (fun _ => False))
    {p : G} (root : R.A.root x p) (pg : Progressed R x)
    (ms : List A) (scope : ∀ a, M.present x a ↔ a ∈ ms)
    {g : AdvancePurpose M} {c : A}
    (dom : AdvanceDefinition.Conforms g x) (sel : M.selected x c)
    (audit : ATI.FourScore.Origin.Audit V) :
    (∃ L, PracticalP r R calls x V L (g.advances x) ∧
      ExaminedP r R calls x V L (M.present x) c) ↔
    GeneralChoice.Top (M.present x) (prior r resolved) c :=
  (exactP r R calls x V ok root pg ms scope c _).trans
    (agrees_iff_top r x V dom sel audit)

/- The positive normative result before any choice or journal is given.
   PAST only: every comparison has a root derivation exactly when the
   projected physical remainder is smaller. Prefix is restored to compare
   accumulated levels with the original forecastRemaining (a gain balance). -/
def licensed (star : G) (m n : A) : Prop :=
  LicenseP r R calls x V star (.ask m) (.ask n)

theorem generatedPast {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    (up : Self.Updated R gs read x star)
    (ok : ¬ RootAuthority.Der R (fun _ => False)) (pg : Progressed R x)
    (audit : ATI.FourScore.Origin.Audit V)
    {q : Rat} (base : Prefix r (M.present x) q) :
    R.N.ought R.x (Self.tokenDone R star) ∧
    EquivalentOn (M.present x)
      (⟨Self.tokenDone R star, licensed r R calls x V star⟩ : ForwardNorm S A)
      (descentV R r) := by
  have u := Self.self_application R gs read x star up
  refine ⟨u.2.2.2.1,u.2.2.2.2.1,?_⟩
  intro m n hm hn
  change licensed r R calls x V star m n ↔ forecastRemaining R r m < forecastRemaining R r n
  rw [← physical_advance_iff R r m n, ← vRead_order r audit base hm hn]
  constructor
  · intro h
    exact soundA r R calls x V ok (licenseP_sub r R calls x V h)
  · exact licenseP_complete r R calls x V ok up.adopted.1 pg m n

/- What remains for the purpose as actually held. This equivalence has
   no selection, no new journal assumptions, and no full-output process. -/
theorem originalGoal_iff {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    (up : Self.Updated R gs read x star)
    (ok : ¬ RootAuthority.Der R (fun _ => False)) (pg : Progressed R x)
    (audit : ATI.FourScore.Origin.Audit V)
    {q : Rat} (base : Prefix r (M.present x) q) :
    BoundEquivalenceGoal R r gs read x star ↔
    ∀ m n, M.present x m → M.present x n →
      ((gs star).advances x m n ↔ licensed r R calls x V star m n) := by
  have u := (generatedPast r R calls x V up ok pg audit base).2
  constructor
  · intro h m n hm hn
    exact (h.2 m n hm hn).trans (u.2 m n hm hn).symm
  · intro h
    exact ⟨fun y => (up.token y).trans (u.1 y),
      fun m n hm hn => (h m n hm hn).trans (u.2 m n hm hn)⟩

#print axioms generatedPast
#print axioms originalGoal_iff
/- A concrete separation in the package's own WindowWitness example.
   Even the other hypotheses of merged_single_source together with empty
   PracticalA do not provide the two journal hypotheses simultaneously.
   The audited reader is available. It is not the score used by the scan. -/
namespace Test
open WindowWitness WindowWitness.A RootAuthority
abbrev W := ATI.FourScore.Witness.expected
def program := Value.scan [risky,low] sure
def produced := Origin.simulate trial program v
theorem separation :
    Self.Updated Example.src team actualAt 0 () ∧
    (¬ Der Example.src (fun _ => False)) ∧
    AdvanceDefinition.Conforms (team ()) 0 ∧ agency.selected 0 sure ∧
    GeneralChoice.Uses program v sure ∧
    ATI.FourScore.Origin.Audit W ∧
    Origin.fullHat trial produced W resolved = prior trial resolved sure ∧
    PracticalA trial Example.src Check.noneCalled 0 W [] ((team ()).advances 0) ∧
    prior trial resolved sure < prior trial resolved risky ∧
    ¬ ∃ L, PracticalA trial Example.src Check.noneCalled 0 W L ((team ()).advances 0) ∧
      ExaminedA trial Example.src Check.noneCalled 0 W L (agency.present 0) sure := by
  have h : ATI.FourScore.Origin.Audit W :=
    ATI.FourScore.Origin.audit_of_four ATI.FourScore.Witness.satisfies
  have issued : GeneralChoice.Uses program v sure := by
    have eq : program v = sure := command.1
    exact eq ▸ (GeneralChoice.Uses.applyScore (G := program) (v := v) v rfl)
  have conf : AdvanceDefinition.Conforms (team ()) 0 := (causal 0 rfl).1
  refine ⟨updated.content,Check.original_consistent,conf,command.1,issued,h,
    Origin.calibrated trial produced h resolved issued,?_,bad,?_⟩
  · intro f mem
    contradiction
  · rintro ⟨L,binds,done⟩
    have best := gain_max_A trial Example.src Check.noneCalled 0 W
      (p := team ()) Check.original_consistent binds done conf command.1
    have le := best.2 risky True.intro
    rw [vRead_eq_prior trial h,vRead_eq_prior trial h] at le
    have lt := bad
    grind only
#print axioms separation
end Test
#print axioms exactA
#print axioms exactP
#print axioms boundaryA
#print axioms boundaryP
end
end ATI.Reconstruction.HistoricalReversal.Process.JournalBoundary
