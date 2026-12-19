import V3.T19Permission

namespace ATI.Reconstruction.HistoricalReversal.Process.RootAuthority
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity Permission
noncomputable section
variable {S G I P E B X Act Out : Type}
variable (R : RootReadout S G I P E)
abbrev Der (C : Normative.Claim S) :=
  T19.Derives R.A (HistoricalClosure.achievementSpan R.context) R.stateAt R.horizon C

/-- Strongest factual claim, including the highest rule itself. -/
def basis (y : S) := D16.RootConformance R.A y ∧ jointContent R y

theorem basis_derived : Der R (basis R) :=
  .conjunction .highest (joint_derives R)

theorem from_basis {C : Normative.Claim S} (d : Der R C) (y : S) (h : basis R y) : C y := by
  induction d with
  | highest => exact h.1
  | possibleRoot _ el _ => exact h.2 _ el
  | conjunction _ _ i j => exact ⟨i,j⟩
  | equivalent _ eq i => exact (eq y).mp i

theorem consistency :
    (¬ Der R (fun _ => False)) ↔ ∃ y, basis R y := by
  constructor
  · intro ok
    apply Classical.byContradiction
    intro no
    exact ok (.equivalent (basis_derived R) (fun y =>
      ⟨fun h => no ⟨y,h⟩,fun h => h.elim⟩))
  · rintro ⟨y,h⟩ d
    exact from_basis R d y h

/-- No assumption of a factive ought. Consistency is of the original
    inductive proof system, not of every interpretation of ought. -/
theorem segment (ok : ¬ Der R (fun _ => False)) (a b : S) (z : Rat) :
    Der R (Identity.insert R a b z) ↔ z = rootAccumulated R b - rootAccumulated R a := by
  constructor
  · intro d
    obtain ⟨y,h⟩ := (consistency R).mp ok
    exact (compatible_iff R a b z).mp ⟨y,h.2,from_basis R d y h⟩
  · rintro rfl
    exact source_derives R a b

variable (calls : S → G → G → Prop) (x : S) (star : G)
/-- A trace retains the actual originating root, even if calls are cyclic. -/
inductive Trace (origin : G) : G → Prop where
  | start : R.A.root x origin → Trace origin origin
  | via {p q} : R.A.operative x p → calls x p q → Trace origin q → Trace origin p

theorem trace_iff (p : G) :
    Lifecycle.Rooted R.A calls x p ↔ ∃ g, Trace R calls x g p := by
  constructor
  · intro h
    induction h with
    | root hr => exact ⟨_,.start hr⟩
    | delegated o e _ ih =>
      obtain ⟨g,t⟩ := ih
      exact ⟨g,.via o e t⟩
  · rintro ⟨g,t⟩
    induction t with
    | start h => exact .root h
    | via o e _ ih => exact .delegated o e ih

theorem origin {g p : G} (t : Trace R calls x g p) : R.A.root x g := by
  induction t with
  | start h => exact h
  | via _ _ _ ih => exact ih

theorem unique_origin (sole : ∀ p, R.A.root x p → p = star) (p : G) :
    Lifecycle.Rooted R.A calls x p ↔ Trace R calls x star p := by
  rw [trace_iff]
  constructor
  · rintro ⟨g,h⟩
    exact (sole g (origin R calls x h)) ▸ h
  · exact fun h => ⟨star,h⟩

variable (r : PreviewRound S E B X Act)
/- New comparison calculus. A root can cite ANY two original derivable
   segment readings relative to a common cut. Delegation carries the
   comparison intact. Arithmetic rules reuse the original Self.Step. -/
inductive License : G → Form Act → Form Act → Prop where
  | start {p} (root : R.A.root x p) (o a b : S) (z w k t : Rat)
      (leftProof : Der R (Identity.insert R o a z))
      (rightProof : Der R (Identity.insert R o b w))
      (scale : 0 < k) (better : historicalBetter R a b) :
      License p (.num (k*z+t)) (.num (k*w+t))
  | delegate {p q u v} : R.A.operative x p → calls x p q →
      License q u v → License p u v
  | left {p u u' v} : Step r u u' → License p u' v → License p u v
  | right {p u v v'} : Step r v v' → License p u v' → License p u v

theorem erase (ok : ¬ Der R (fun _ => False)) {p u v}
    (l : License R calls x r p u v) :
    Lifecycle.Rooted R.A calls x p ∧ proofRel R r u v := by
  induction l with
  | start root o a b z w k t l h hk better =>
    have z' := (segment R ok o a z).mp l
    have w' := (segment R ok o b w).mp h
    have az := balance R o a
    have bw := balance R o b
    have eq (i : S) (d : Rat) (e : d = rootRemaining R o - rootRemaining R i) :
        k*d+t = k*Ostar R i + (t + k*rootRemaining R o) := by
      unfold Ostar
      grind
    rw [eq a z (z'.trans az),eq b w (w'.trans bw)]
    exact ⟨.root root,_,.fact a b _ _ hk,better⟩
  | delegate o e _ ih => exact ⟨.delegated o e ih.1,ih.2⟩
  | left s _ ih => exact ⟨ih.1,(closed_proof R r).left _ _ _ s ih.2⟩
  | right s _ ih => exact ⟨ih.1,(closed_proof R r).right _ _ _ s ih.2⟩

theorem at_root {p : G} (h : R.A.root x p) :
    Closed R r (License R calls x r p) := by
  constructor
  · intro a b k t hk more
    let o := R.stage R.finish
    have zero : rootRemaining R o = 0 := (joint_zero R _).mp (factual_finish R)
    have read (i : S) : Der R (Identity.insert R o i (Ostar R i)) := by
      have e : Ostar R i = rootAccumulated R i - rootAccumulated R o := by
        rw [balance,zero]
        unfold Ostar
        grind only
      rw [e]
      exact source_derives R o i
    exact .start h o a b _ _ k t (read a) (read b) hk more
  · exact fun _ _ _ s d => .left s d
  · exact fun _ _ _ s d => .right s d

theorem normalize (ok : ¬ Der R (fun _ => False)) (p : G) (u v : Form Act) :
    License R calls x r p u v ↔ Lifecycle.Rooted R.A calls x p ∧ proofRel R r u v := by
  refine ⟨erase R calls x r ok,?_⟩
  rintro ⟨h,d⟩
  induction h with
  | root hr => exact least R r (at_root R calls x r hr) d
  | delegated o e _ ih => exact .delegate o e ih

theorem sane_suffices (h : Identity.Sane R) : ¬ Der R (fun _ => False) := by
  intro d
  exact h (T19.derivation_sound _ _ _ _ _ R.rules _ R.highest _ d)

theorem trace_order (ok : ¬ Der R (fun _ => False)) (op : OpenCut R)
    (sole : ∀ p, R.A.root x p → p = star) (p : G) (m n : Act) :
    License R calls x r p (.ask m) (.ask n) ↔
      Trace R calls x star p ∧ forecastRemaining R r m < forecastRemaining R r n := by
  rw [normalize R calls x r ok,unique_origin R calls x star sole,← generated_order R r op]
  rfl

def backed (m n : Act) := ∃ p, License R calls x r p (.ask m) (.ask n)

theorem backed_iff (ok : ¬ Der R (fun _ => False)) (root : R.A.root x star)
    (m n : Act) : backed R calls x r m n ↔ warranted R r m n := by
  constructor
  · rintro ⟨p,l⟩
    exact (erase R calls x r ok l).2
  · intro h
    exact ⟨star,least R r (at_root R calls x r root) h⟩

/-- Even if extra rules are proposed, retaining the old positive answers
    and respecting every derivable negative answer forces the same order. -/
theorem conflict (ok : ¬ Der R (fun _ => False)) (root : R.A.root x star)
    (op : OpenCut R) (m n : Act) :
    ¬ backed R calls x r m n ↔ Verdict.Rejected R r m n := by
  rw [backed_iff R calls x star r ok root]
  exact ⟨fun h => (Verdict.total R r op m n).resolve_left h,
    fun h p => Verdict.consistent R r m n p h⟩

theorem no_extension (ok : ¬ Der R (fun _ => False)) (root : R.A.root x star)
    (op : OpenCut R) (D : Act → Act → Prop)
    (keep : ∀ m n, backed R calls x r m n → D m n)
    (consistent : ∀ m n, D m n → ¬ Verdict.Rejected R r m n) (m n : Act) :
    D m n ↔ backed R calls x r m n := by
  exact ⟨fun h => Classical.byContradiction fun bad =>
    consistent m n h ((conflict R calls x star r ok root op m n).mp bad),keep m n⟩

variable {M : PurposeStructure.Model S Act Out} (goals : G → AdvancePurpose M)
  (read : S → Out)
theorem updated_norm (ok : ¬ Der R (fun _ => False)) (op : OpenCut R)
    (u : Updated R goals read x star) :
    R.N.ought R.x (afterContent R x (contentOf goals read x)) ∧
    EquivalentOn r.represented
      (⟨afterContent R x (contentOf goals read x),backed R calls x r⟩ : ForwardNorm S Act)
      (descentV R r) ∧
    (∀ p m n, License R calls x r p (.ask m) (.ask n) →
      Trace R calls x star p) := by
  obtain ⟨_,eq,o,_⟩ := self_application R goals read x star u
  refine ⟨o,⟨?_,?_⟩,?_⟩
  · intro y
    exact (eq y).trans ((u.adopted.2 y).trans (joint_zero R y))
  · intro m n _ _
    exact (backed_iff R calls x star r ok u.adopted.1 m n).trans
      (generated_order R r op m n)
  · intro p m n h
    exact ((trace_order R calls x star r ok op u.sole p m n).mp h).1

/- Only an inclusion of licenses in the operative relation is needed for choice.
   No converse, and no evidence for how ties are broken. -/
theorem choice (op : OpenCut R) (u : Updated R goals read x star)
    (carry : ∀ m n, M.present x m → M.present x n →
      License R calls x r star (.ask m) (.ask n) → (goals star).advances x m n)
    (dom : Conforms (goals star) x) (c : Act) (sel : M.selected x c) :
    GeneralChoice.Top (M.present x) (eventReport r) c := by
  obtain ⟨hc,_,no⟩ := dom c sel
  refine ⟨hc,?_⟩
  intro m hm
  apply Classical.byContradiction
  intro bad
  have gt : eventReport r c < eventReport r m := by grind only
  have h := (direction R r op m c).mpr gt
  exact no ⟨m,hm,carry m c hm hc (h _ (at_root R calls x r u.adopted.1))⟩

/- Demonstration: just tagging a relation with a root leaves it arbitrary. -/
theorem bare_tag (root : R.A.root x star) (D : Act → Act → Prop) :
    ∃ tag : G → Act → Act → Prop,
      (∀ p m n, tag p m n → R.A.root x p) ∧
      (∀ m n, D m n ↔ ∃ p, tag p m n) :=
  ⟨fun p m n => R.A.root x p ∧ D m n,fun _ _ _ h => h.1,
    fun _ _ => ⟨fun h => ⟨star,root,h⟩,fun ⟨_,_,h⟩ => h⟩⟩


/- Revisit the previous whole-window witness with no delegation at all.
   The actual chosen rule can miss a licensed comparison even though
   ALL of its affirmative comparisons have a license. -/
namespace Check
open WholeWindow
def noneCalled : Nat → Unit → Unit → Prop := fun _ _ _ => False

theorem original_consistent : ¬ Der Example.src (fun _ => False) := by
  apply (consistency Example.src).mpr
  refine ⟨1,?_,factual_finish Example.src⟩
  intro p h
  change (1 : Nat) = 0 at h
  contradiction

theorem missed (W : Meter) :
    Updated Example.src family readCut 0 () ∧ Conforms purpose 0 ∧
    (∀ m n, purpose.advances 0 m n →
      License Example.src noneCalled 0 (Example.preview W) () (.ask m) (.ask n)) ∧
    License Example.src noneCalled 0 (Example.preview W) () (.ask false) (.ask true) ∧
    ¬ purpose.advances 0 false true := by
  refine ⟨update,conforms,?_,?_,crossing.1⟩
  · intro m n h
    change ahead (forecastLaw m) (forecastLaw n) at h
    have k := h.1
    rw [law_mean,law_mean] at k
    apply (direction Example.src (Example.preview W) Example.open_cut m n).mpr
      (by rw [Example.measured,Example.measured]; exact k) _
      (at_root Example.src noneCalled 0 (Example.preview W) update.adopted.1)
  · have d := (direction Example.src (Example.preview W) Example.open_cut false true).mpr
      (by rw [Example.measured,Example.measured]; decide +kernel)
    exact d _ (at_root Example.src noneCalled 0 (Example.preview W) update.adopted.1)
end Check

#print axioms from_basis
#print axioms consistency
#print axioms segment
#print axioms trace_iff
#print axioms unique_origin
#print axioms normalize
#print axioms trace_order
#print axioms backed_iff
#print axioms conflict
#print axioms no_extension
#print axioms updated_norm
#print axioms choice
#print axioms bare_tag
#print axioms Check.original_consistent
#print axioms Check.missed
end
end ATI.Reconstruction.HistoricalReversal.Process.RootAuthority
