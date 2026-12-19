import V3.T19WindowReading
import V3.T19Governance

/-!
Paper II D16a at a single, fixed decision. A conclusion about this purpose's
strict comparison is distinct from an arithmetic comparison and from an
unperformed derivation. Neither ability nor possession of a root supplies
practical rationality. All entries in a journal refer to the same information.
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.Applied
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open RootAuthority AuthorityUpdate Self WindowProof ProjectedSpan
noncomputable section

/-- A general formulation of practical uptake on any class of judgments.
    Only valid conclusions actually reached are binding. -/
def Follows {J Y : Type} (reached valid : J → Prop) (content : J → Y → Prop) (state : Y) :=
  ∀ j, reached j → valid j → content j state

structure Finding (A : Type) where
  challenger : A
  incumbent : A
  yes : Bool

variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (R : RootReadout S G I P E) (calls : S → G → G → Prop) (x : S)
  (r : PreviewRound S E B X A)

def Valid (f : Finding A) : Prop :=
  if f.yes then ∃ g, License R calls x r g (.ask f.challenger) (.ask f.incumbent)
  else ∃ g, Refusal R calls x r g (.ask f.challenger) (.ask f.incumbent)

def content (f : Finding A) (D : A → A → Prop) :=
  D f.challenger f.incumbent ↔ f.yes = true

/-- A log of reached normative conclusions, not a log of arithmetic calls. -/
abbrev Journal (A : Type) := List (Finding A)
def Practical (L : Journal A) (D : A → A → Prop) :=
  Follows (fun f => f ∈ L) (Valid R calls x r) content D

/-- This records only that the question got a valid answer of either sign. -/
def Answered (L : Journal A) (a b : A) :=
  ∃ s : Bool, (⟨a,b,s⟩ : Finding A) ∈ L ∧ Valid R calls x r ⟨a,b,s⟩

theorem truthful (ok : ¬ Der R (fun _ => False)) {a b : A} {s : Bool}
    (h : Valid R calls x r ⟨a,b,s⟩) :
    (s = true ↔ eventReport r b < eventReport r a) := by
  cases s with
  | true =>
    obtain ⟨g,l⟩ := (show ∃ g, License R calls x r g (.ask a) (.ask b) from h)
    obtain ⟨z,d,yes⟩ := (erase R calls x r ok l).2
    exact iff_of_true rfl ((Self.sound R r d).mp yes)
  | false =>
    obtain ⟨g,l⟩ := (show ∃ g, Refusal R calls x r g (.ask a) (.ask b) from h)
    obtain ⟨z,d,no⟩ := (erase_no R calls x r ok l).2
    exact iff_of_false (by decide) (fun lt => no ((Self.sound R r d).mpr lt))

/-- Retaining a previously valid finding without application would
    already violate this instance of D16a. The proof needs no totality. -/
theorem apply_yes {p : AdvancePurpose M} {L : Journal A} {a b : A}
    (binds : Practical R calls x r L (p.advances x))
    (done : (⟨a,b,true⟩ : Finding A) ∈ L)
    (proof : Valid R calls x r ⟨a,b,true⟩)
    (ha : M.present x a) :
    ¬ Permits p x b := by
  intro allowed
  exact allowed.2.2 ⟨a,ha,(binds _ done proof).mpr rfl⟩

theorem comparison {L : Journal A} {D : A → A → Prop} {a b : A}
    (ok : ¬ Der R (fun _ => False))
    (binds : Practical R calls x r L D) (done : Answered R calls x r L a b) :
    D a b ↔ eventReport r b < eventReport r a := by
  obtain ⟨s,mem,good⟩ := done
  exact (binds _ mem good).trans (truthful R calls x r ok good)

/-- From the D7 strict-direction clause alone, once the judgment is
    registered in the actual D7 decision. -/
theorem original_d7 {g : D7Action.Goal O} {d : D7Action.Decision A O}
    (dom : D7Action.PurposeDominance g d) {L : Journal A} {a b : A}
    (binds : Practical R calls x r L dom.advances)
    (done : (⟨a,b,true⟩ : Finding A) ∈ L)
    (proof : Valid R calls x r ⟨a,b,true⟩)
    (ha : d.represented a) (hb : d.represented b) : d.selected ≠ b :=
  dom.strict_direction a b ha hb ((binds _ done proof).mpr rfl)

/-- Completion of a question is possible without consulting a selected act.
    Existence does not say the agent actually completed that question. -/
theorem available {star : G} (root : R.A.root x star) (op : OpenCut R) (a b : A) :
    ∃ s, Valid R calls x r ⟨a,b,s⟩ := by
  obtain ⟨z,d⟩ := Self.complete R r op a b
  by_cases hz : z
  · exact ⟨true,show ∃ g, License R calls x r g (.ask a) (.ask b) from
      ⟨star,Permission.least R r (at_root R calls x r root) ⟨z,d,hz⟩⟩⟩
  · exact ⟨false,show ∃ g, Refusal R calls x r g (.ask a) (.ask b) from
      ⟨star,root_refusal R calls x r root d hz⟩⟩

/-- Implementation with one record for judgment and action. Replaying a
    certified answer writes only the addressed comparison. Missing entries
    preserve the previous state, rather than being declared ties. -/
def write (D : A → A → Prop) (f : Finding A) (a b : A) : Prop := by
  classical
  exact if a = f.challenger ∧ b = f.incumbent then f.yes = true else D a b

def replay (D : A → A → Prop) (L : Journal A) := L.foldl write D

def Checked (L : Journal A) := ∀ f ∈ L, Valid R calls x r f

theorem preserved (ok : ¬ Der R (fun _ => False)) {f g : Finding A}
    (hf : Valid R calls x r f) (hg : Valid R calls x r g)
    (D : A → A → Prop) (old : content f D) :
    content f (write D g) := by
  obtain ⟨a,b,s⟩ := f
  obtain ⟨m,n,t⟩ := g
  change write D ⟨m,n,t⟩ a b ↔ s = true
  unfold write
  simp only
  split
  · next h =>
      obtain ⟨rfl,rfl⟩ := h
      exact (truthful R calls x r ok hg).trans (truthful R calls x r ok hf).symm
  · exact old

theorem stays (ok : ¬ Der R (fun _ => False)) {L : Journal A}
    (checked : Checked R calls x r L) {f : Finding A} (hf : Valid R calls x r f)
    (D : A → A → Prop) (old : content f D) : content f (replay D L) := by
  induction L generalizing D with
  | nil => exact old
  | cons g gs ih =>
    exact ih (fun a h => checked a (List.mem_cons_of_mem g h)) _
      (preserved R calls x r ok hf (checked g List.mem_cons_self) D old)

theorem replay_practical (ok : ¬ Der R (fun _ => False)) {L : Journal A}
    (checked : Checked R calls x r L) (D : A → A → Prop) :
    Practical R calls x r L (replay D L) := by
  induction L generalizing D with
  | nil => intro f h; contradiction
  | cons g gs ih =>
    have tail : Checked R calls x r gs := fun a h => checked a (List.mem_cons_of_mem g h)
    intro f h valid
    rcases List.mem_cons.mp h with rfl|inside
    · apply stays R calls x r ok tail valid (write D f)
      simp [content,write]
    · exact ih tail (write D g) f inside valid

/-- A previously binding check makes no change at all to this decision. -/
theorem replay_fixed (L : Journal A) (D : A → A → Prop)
    (done : ∀ f ∈ L, content f D) : replay D L = D := by
  induction L with
  | nil => rfl
  | cons g gs ih =>
    have keep : write D g = D := by
      funext a b
      apply propext
      unfold write
      split
      · next pair =>
        rw [pair.1,pair.2]
        exact (done g List.mem_cons_self).symm
      · exact Iff.rfl
    change replay (write D g) gs = D
    rw [keep]
    exact ih (fun f h => done f (List.mem_cons_of_mem _ h))

theorem practical_iff_fixed (ok : ¬ Der R (fun _ => False)) {L : Journal A}
    (checked : Checked R calls x r L) (D : A → A → Prop) :
    Practical R calls x r L D ↔ replay D L = D := by
  refine ⟨fun h => replay_fixed L D (fun f hf => h f hf (checked f hf)),?_⟩
  intro e
  exact e ▸ replay_practical R calls x r ok checked D

theorem compile_questions {star : G} (root : R.A.root x star) (op : OpenCut R)
    (questions : List (A × A)) :
    ∃ L : Journal A, Checked R calls x r L ∧
      L.map (fun f => (f.challenger,f.incumbent)) = questions ∧
      ∀ a b, (a,b) ∈ questions → Answered R calls x r L a b := by
  induction questions with
  | nil => exact ⟨[],by intro f h; contradiction,rfl,by simp⟩
  | cons pair qs ih =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨s,h⟩ := available R calls x r root op a b
    obtain ⟨L,c,e,d⟩ := ih
    refine ⟨⟨a,b,s⟩::L,?_,by simp [e],?_⟩
    · intro f m
      rcases List.mem_cons.mp m with rfl|tail
      · exact h
      · exact c _ tail
    · intro m n mem
      rcases List.mem_cons.mp mem with eq|tail
      · cases eq
        exact ⟨s,List.mem_cons_self,h⟩
      · obtain ⟨t,ht,valid⟩ := d m n tail
        exact ⟨t,List.mem_cons_of_mem _ ht,valid⟩
end
end ATI.Reconstruction.HistoricalReversal.Process.Applied
