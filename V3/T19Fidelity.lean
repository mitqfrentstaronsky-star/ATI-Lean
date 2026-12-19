import V3.T19Elimination

namespace ATI.Reconstruction.HistoricalReversal.Process.Fidelity
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity Permission
noncomputable section
open RootAuthority
variable {S G I P E B X Act Out : Type}

/- General argument. All predicates refer to one unchanged decision context.
   Initial records are actually recognized comparisons, not all theorems. -/
section General
variable (present : Act → Prop)
def blocks (D : Act → Act → Prop) (c : Act) := ∃ a, present a ∧ D a c

/-- A record change may cite another live reason against the same act,
    or supply independent evidence for reopening it. -/
inductive History (release : Act → Prop) (start : Act → Act → Prop) :
    (Act → Act → Prop) → Prop where
  | initial : History release start start
  | edit {D E : Act → Act → Prop} : History release start D →
      (∀ a c, present a → present c → D a c → ¬ E a c →
        blocks present E c ∨ release c) → History release start E

variable {present} {release : Act → Prop} {start D : Act → Act → Prop}

theorem account (h : History present release start D) {c : Act}
    (hc : present c) (old : blocks present start c) :
    blocks present D c ∨ release c := by
  induction h with
  | initial => exact Or.inl old
  | @edit A B _ why ih =>
    rcases ih with ⟨a,ha,edge⟩ | r
    · by_cases b : B a c
      · exact Or.inl ⟨a,ha,b⟩
      · exact why a c ha hc edge b
    · exact Or.inr r

/-- Exact strength for arbitrary batch edits. This is not an assertion
    that an actual subject performed any particular edit. -/
theorem cost : History present release start D ↔
    ∀ c, present c → blocks present start c → ¬ blocks present D c → release c := by
  constructor
  · intro h c hc old no
    exact (account h hc old).resolve_left no
  · intro paid
    apply History.edit History.initial
    intro a c ha hc edge _
    by_cases b : blocks present D c
    · exact Or.inl b
    · exact Or.inr (paid c hc ⟨a,ha,edge⟩ b)

variable {M : PurposeStructure.Model S Act Out} {goal : AdvancePurpose M} {x : S}
theorem issue (h : History (M.present x) release start (goal.advances x))
    (dom : Conforms goal x) {c : Act} (sel : M.selected x c)
    (old : blocks (M.present x) start c) : release c := by
  obtain ⟨hc,_,no⟩ := dom c sel
  exact cost.mp h c hc old no

/-- Replacing the source of an exclusion need not preserve a single pair. -/
theorem replacement :
    let A := fun a c : Nat => a = 1 ∧ c = 0
    let B := fun a c : Nat => a = 2 ∧ c = 0
    History (fun _ => True) (fun _ => False) A B ∧
    A 1 0 ∧ ¬ B 1 0 := by
  refine ⟨History.edit History.initial ?_,by decide,by decide⟩
  rintro a c _ _ ⟨_,rfl⟩ _
  exact Or.inl ⟨2,trivial,rfl,rfl⟩
end General

variable (R : RootReadout S G I P E) (calls : S → G → G → Prop)
  (x : S) (star : G) (r : PreviewRound S E B X Act)
  {M : PurposeStructure.Model S Act Out} (goal : AdvancePurpose M)
  (seen : Act → Act → Prop)

/-- Within a fixed round, any attempt to discharge all recognized
    objections by opposite verdicts must answer each one. -/
def cleared (c : Act) :=
  ∀ a, M.present x a → seen a c → Verdict.Rejected R r a c

def audited := History (M.present x) (cleared R x r (M := M) seen)
    seen (goal.advances x)

theorem no_reopen
    (valid : ∀ a c, seen a c → warranted R r a c)
    (h : audited R x r goal seen) (c : Act) (hc : M.present x c)
    (old : blocks (M.present x) seen c) :
    blocks (M.present x) (goal.advances x) c := by
  rcases account h hc old with b | pay
  · exact b
  obtain ⟨a,ha,d⟩ := old
  exact (Verdict.consistent R r a c (valid a c d) (pay a ha d)).elim

theorem diagnosis (op : OpenCut R) (root : R.A.root x star)
    (valid : ∀ a c, seen a c → warranted R r a c)
    (dom : Conforms goal x) {c : Act} (sel : M.selected x c)
    (bad : ¬ GeneralChoice.Top (M.present x) (eventReport r) c) :
    (∃ a, M.present x a ∧ License R calls x r star (.ask a) (.ask c) ∧
      ¬ blocks (M.present x) seen c) ∨ ¬ audited R x r goal seen := by
  obtain ⟨a,ha,l,_,_⟩ := Elimination.missed_at_issue R calls x star r op root goal dom sel bad
  by_cases b : blocks (M.present x) seen c
  · exact Or.inr fun h => (dom c sel).2.2
      (no_reopen R x r goal seen valid h c (dom c sel).1 b)
  · exact Or.inl ⟨a,ha,l,b⟩

/-- Coverage requires one recognized objection per blocked option.
    It does not require knowing the full order, or selecting in advance. -/
def covered (present : Act → Prop) := ∀ a c, present a → present c →
    License R calls x r star (.ask a) (.ask c) → blocks present seen c

theorem choice (op : OpenCut R) (root : R.A.root x star)
    (valid : ∀ a c, seen a c → warranted R r a c)
    (cover : covered R calls x star r seen (M.present x))
    (h : audited R x r goal seen)
    (dom : Conforms goal x) {c : Act} (sel : M.selected x c) :
    GeneralChoice.Top (M.present x) (eventReport r) c := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,ha,l,no⟩ := (diagnosis R calls x star r goal seen op root valid dom sel bad).resolve_right
    (fun nh => nh h)
  exact no (cover a c ha (dom c sel).1 l)

/-- Sharp cost of coverage. -/
theorem coverage_cost (op : OpenCut R) (root : R.A.root x star)
    (present : Act → Prop) (ok : ¬ Der R (fun _ => False)) :
    covered R calls x star r seen present ↔
    ∀ c, present c → ¬ blocks present seen c → GeneralChoice.Top present (eventReport r) c := by
  constructor
  · intro cover c hc no
    refine ⟨hc,fun a ha => ?_⟩
    apply Classical.byContradiction
    intro bad
    have lt : eventReport r c < eventReport r a := by grind
    exact no (cover a c ha hc ((direction R r op a c).mpr lt _ (at_root R calls x r root)))
  · intro top a c ha hc l
    apply Classical.byContradiction
    intro no
    have le := (top c hc no).2 a ha
    have lt := (direction R r op a c).mp ((intersection R r a c).mpr
      (erase R calls x r ok l).2)
    grind

namespace Test
open WholeWindow
def recordOne (a c : Bool) := a = false ∧ c = true

/-- Same D7 instance. An external record may be empty or may contain the
    licensed objection. The old fields do not constrain this record. -/
theorem separation (W : Meter) :
    Updated Example.src family readCut 0 () ∧ Conforms purpose 0 ∧
    agency.selected 0 true ∧
    (∀ a c, recordOne a c → warranted Example.src (Example.preview W) a c) ∧
    audited Example.src 0 (Example.preview W) purpose (fun _ _ => False) ∧
    ¬ audited Example.src 0 (Example.preview W) purpose recordOne := by
  have sel : agency.selected 0 true := picked.symm
  have valid : ∀ a c, recordOne a c → warranted Example.src (Example.preview W) a c := by
    rintro a c ⟨rfl,rfl⟩
    exact (erase Example.src Check.noneCalled 0 (Example.preview W)
      Check.original_consistent (Check.missed W).2.2.2.1).2
  refine ⟨update,conforms,sel,valid,?_,?_⟩
  · apply History.edit History.initial
    exact fun _ _ _ _ f => f.elim
  · intro h
    exact (conforms true sel).2.2 (no_reopen Example.src 0 (Example.preview W) purpose
      recordOne valid h true trivial ⟨false,trivial,rfl,rfl⟩)
end Test
end
#print axioms account
#print axioms cost
#print axioms issue
#print axioms replacement
#print axioms no_reopen
#print axioms diagnosis
#print axioms choice
#print axioms coverage_cost
#print axioms Test.separation
end ATI.Reconstruction.HistoricalReversal.Process.Fidelity
