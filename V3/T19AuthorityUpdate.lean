import V3.T19QueryBridge

namespace ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity Permission RootAuthority NoTruncationTrace
noncomputable section
variable {S G I P E B X Act Out : Type}
variable (R : RootReadout S G I P E)
variable (calls : S → G → G → Prop) (x : S) (star : G)
variable (r : PreviewRound S E B X Act)
/-- A negative answer has its own derivation. A missing answer has none. -/
inductive Refusal : G → Form Act → Form Act → Prop where
  | start {p} (root : R.A.root x p) (o a b : S) (z w k t : Rat)
      (leftProof : Der R (Identity.insert R o a z))
      (rightProof : Der R (Identity.insert R o b w))
      (scale : 0 < k) (better : ¬ historicalBetter R a b) :
      Refusal p (.num (k*z+t)) (.num (k*w+t))
  | delegate {p q u v} : R.A.operative x p → calls x p q →
      Refusal q u v → Refusal p u v
  | left {p u u' v} : Step r u u' → Refusal p u' v → Refusal p u v
  | right {p u v v'} : Step r v v' → Refusal p u v' → Refusal p u v

theorem erase_no (ok : ¬ Der R (fun _ => False)) {p u v}
    (l : Refusal R calls x r p u v) :
    Lifecycle.Rooted R.A calls x p ∧ ∃ z, Derivation R r u v z ∧ ¬ z := by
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
  | left s _ ih =>
    obtain ⟨t,z,d,h⟩ := ih
    exact ⟨t,z,.left s d,h⟩
  | right s _ ih =>
    obtain ⟨t,z,d,h⟩ := ih
    exact ⟨t,z,.right s d,h⟩

theorem root_refusal {p : G} (h : R.A.root x p) {u v z}
    (d : Derivation R r u v z) (no : ¬z) : Refusal R calls x r p u v := by
  induction d with
  | fact a b k t hk =>
    let o := R.stage R.finish
    have zero : rootRemaining R o = 0 := (joint_zero R _).mp (factual_finish R)
    have read (i : S) : Der R (Identity.insert R o i (Ostar R i)) := by
      have e : Ostar R i = rootAccumulated R i - rootAccumulated R o := by
        rw [balance,zero]
        unfold Ostar
        grind only
      rw [e]
      exact source_derives R o i
    exact .start h o a b _ _ k t (read a) (read b) hk no
  | left s _ ih => exact .left s (ih no)
  | right s _ ih => exact .right s (ih no)

theorem refusal_origin (ok : ¬ Der R (fun _ => False))
    (sole : ∀ p, R.A.root x p → p = star) (p : G) (m n : Act) :
    Refusal R calls x r p (.ask m) (.ask n) ↔
    Trace R calls x star p ∧ Verdict.Rejected R r m n := by
  rw [← unique_origin R calls x star sole]
  refine ⟨erase_no R calls x r ok,?_⟩
  rintro ⟨t,z,d,h⟩
  induction t with
  | root hr => exact root_refusal R calls x r hr d h
  | delegated o e _ ih => exact .delegate o e ih

/-- The two speakers need not coincide. No open cut or totality is needed. -/
theorem no_veto (ok : ¬ Der R (fun _ => False)) {p q : G} {m n : Act}
    (yes : License R calls x r p (.ask m) (.ask n))
    (no : Refusal R calls x r q (.ask m) (.ask n)) : False :=
  Verdict.consistent R r m n (erase R calls x r ok yes).2 (erase_no R calls x r ok no).2

def Recorded (D : Act → Act → Prop) (m n : Act) :=
  (D m n ∧ backed R calls x r m n) ∨
  (¬ D m n ∧ ∃ p, Refusal R calls x r p (.ask m) (.ask n))

variable {M : PurposeStructure.Model S Act Out} (gs : G → AdvancePurpose M) (read : S → Out)
variable (asked : Act → Act → Prop)

/-- Scope is supplied separately. Only settled questions are checked. -/
structure Reviewed : Prop where
  update : Updated R gs read x star
  evidence : ∀ m n, asked m n → Recorded R calls x r ((gs star).advances x) m n

theorem agreement (ok : ¬ Der R (fun _ => False)) {D D' : Act → Act → Prop} {m n}
    (a : Recorded R calls x r D m n) (b : Recorded R calls x r D' m n) :
    D m n ↔ D' m n := by
  rcases a with ⟨h,p,l⟩ | ⟨h,p,l⟩ <;> rcases b with ⟨k,q,j⟩ | ⟨k,q,j⟩
  · exact iff_of_true h k
  · exact (no_veto R calls x r ok l j).elim
  · exact (no_veto R calls x r ok j l).elim
  · exact iff_of_false h k

theorem review_change_iff (ok : ¬ Der R (fun _ => False))
    (h : Reviewed R calls x star r gs read asked) (f : G → S → Act → Act → Prop) :
    Reviewed R calls x star r (QueryBridge.change gs f) read asked ↔
    ∀ m n, asked m n → (f star x m n ↔ (gs star).advances x m n) := by
  constructor
  · exact fun b m n k => agreement R calls x r ok (b.evidence m n k) (h.evidence m n k)
  · intro e
    refine ⟨(QueryBridge.update_invariant R gs read x star f).mpr h.update,?_⟩
    intro m n k
    change Recorded R calls x r (f star x) m n
    unfold Recorded
    rw [e m n k]
    exact h.evidence m n k

theorem construct_review (op : OpenCut R) (u : Updated R gs read x star) :
    Reviewed R calls x star r (QueryBridge.change gs (fun _ _ => warranted R r)) read asked := by
  refine ⟨(QueryBridge.update_invariant R gs read x star _).mpr u,?_⟩
  intro m n _
  rcases Verdict.total R r op m n with yes | no
  · exact .inl ⟨yes,star,least R r (at_root R calls x r u.adopted.1) yes⟩
  · obtain ⟨z,d,h⟩ := no
    exact .inr ⟨fun y => Verdict.consistent R r m n y ⟨z,d,h⟩,star,
      root_refusal R calls x r u.adopted.1 d h⟩

theorem recorded_order (ok : ¬ Der R (fun _ => False))
    (h : Reviewed R calls x star r gs read asked) {m n} (k : asked m n) :
    (gs star).advances x m n ↔ eventReport r n < eventReport r m := by
  rcases h.evidence m n k with ⟨a,p,l⟩ | ⟨a,p,l⟩
  · obtain ⟨z,d,t⟩ := (erase R calls x r ok l).2
    exact iff_of_true a ((sound R r d).mp t)
  · obtain ⟨z,d,t⟩ := (erase_no R calls x r ok l).2
    exact iff_of_false a (fun lt => t ((sound R r d).mpr lt))

theorem issued (ok : ¬ Der R (fun _ => False))
    (h : Reviewed R calls x star r gs read asked)
    (dom : Conforms (gs star) x) {c : Act} (sel : M.selected x c)
    (scope : ∀ m, M.present x m → asked m c) :
    GeneralChoice.Top (M.present x) (eventReport r) c := by
  obtain ⟨hc,_,no⟩ := dom c sel
  refine ⟨hc,?_⟩
  intro m hm
  have k := recorded_order R calls x star r gs read asked ok h (scope m hm)
  have ne : ¬ (gs star).advances x m c := fun a => no ⟨m,hm,a⟩
  grind only

/-- Exact strength on the reviewed domain. In particular Recorded is a
semantic certificate of reconstructibility, not evidence of causal use. -/
theorem review_exact (ok : ¬ Der R (fun _ => False)) (op : OpenCut R) :
    Reviewed R calls x star r gs read asked ↔ Updated R gs read x star ∧
    ∀ m n, asked m n → ((gs star).advances x m n ↔ eventReport r n < eventReport r m) := by
  refine ⟨fun h => ⟨h.update,fun _ _ k => recorded_order R calls x star r gs read asked ok h k⟩,?_⟩
  rintro ⟨u,e⟩
  refine ⟨u,?_⟩
  intro m n k
  have a := (e m n k).trans ((direction R r op m n).symm.trans (intersection R r m n))
  unfold Recorded
  rw [a]
  exact (construct_review R calls x star r gs read asked op u).evidence m n k

/-- Only the root at this decision and only the questions actually
reviewed need to change. All other entries are preserved. -/
theorem local_repair (op : OpenCut R) (u : Updated R gs read x star) :
    ∃ f : G → S → Act → Act → Prop,
      Reviewed R calls x star r (QueryBridge.change gs f) read asked ∧
      ∀ p y m n, ¬ (p = star ∧ y = x ∧ asked m n) →
        (f p y m n ↔ (gs p).advances y m n) := by
  classical
  let f := fun p y m n => if p = star ∧ y = x ∧ asked m n then warranted R r m n
                         else (gs p).advances y m n
  refine ⟨f,⟨(QueryBridge.update_invariant R gs read x star f).mpr u,?_⟩,?_⟩
  · intro m n k
    change Recorded R calls x r (f star x) m n
    unfold Recorded
    simp only [f,ite_eq_left (show star = star ∧ x = x ∧ asked m n from ⟨rfl,rfl,k⟩)]
    exact (construct_review R calls x star r gs read asked op u).evidence m n k
  · intro p y m n h
    simp only [f,ite_eq_right h]

/-- A changed forecast can justify reversing a strict verdict, including a tie. -/
theorem revision (ok : ¬ Der R (fun _ => False)) (op : OpenCut R)
    (root : R.A.root x star) (r' : PreviewRound S E B X Act) (m n : Act) :
    (backed R calls x r m n ∧ ∃ p, Refusal R calls x r' p (.ask m) (.ask n)) ↔
    eventReport r n < eventReport r m ∧ eventReport r' m ≤ eventReport r' n := by
  rw [backed_iff R calls x star r ok root,← intersection, direction R r op]
  constructor
  · rintro ⟨h,p,l⟩
    obtain ⟨z,d,t⟩ := (erase_no R calls x r' ok l).2
    have k : ¬ eventReport r' n < eventReport r' m := fun lt => t ((sound R r' d).mpr lt)
    exact ⟨h,by grind only⟩
  · rintro ⟨h,k⟩
    obtain ⟨z,d⟩ := complete R r' op m n
    refine ⟨h,star,root_refusal R calls x r' root d ?_⟩
    intro yes
    have lt : eventReport r' n < eventReport r' m := (sound R r' d).mp yes
    grind only

open WholeWindow
def swapped (W : Meter) := { Example.preview W with
  history := fun m => (Example.preview W).history (!m) }

theorem changed_input (W : Meter) :
    backed Example.src Check.noneCalled 0 (Example.preview W) false true ∧
    ∃ p, Refusal Example.src Check.noneCalled 0 (swapped W) p (.ask false) (.ask true) := by
  apply (revision Example.src Check.noneCalled 0 () (Example.preview W)
    Check.original_consistent Example.open_cut update.adopted.1 (swapped W) false true).mpr
  have h (m : Bool) : eventReport (swapped W) m = Example.q (!m) := Example.measured W (!m)
  rw [h,h,Example.measured,Example.measured]
  decide +kernel

theorem old_boundary (W : Meter) :
    Updated Example.src family readCut 0 () ∧ Conforms purpose 0 ∧
    Reviewed Example.src Check.noneCalled 0 () (Example.preview W) family readCut
      (fun _ _ => False) ∧
    ¬ Reviewed Example.src Check.noneCalled 0 () (Example.preview W) family readCut
      (fun m n => m = false ∧ n = true) := by
  refine ⟨update,conforms,⟨update,fun _ _ h => h.elim⟩,?_⟩
  intro b
  have e := b.evidence false true ⟨rfl,rfl⟩
  rcases e with ⟨h,_⟩ | ⟨_,p,l⟩
  · exact crossing.1 h
  · exact no_veto Example.src Check.noneCalled 0 (Example.preview W)
      Check.original_consistent (Check.missed W).2.2.2.1 l
end
end ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate
#print axioms ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate.erase_no
#print axioms ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate.root_refusal
#print axioms ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate.refusal_origin
#print axioms ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate.no_veto
#print axioms ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate.agreement
#print axioms ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate.review_change_iff
#print axioms ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate.construct_review
#print axioms ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate.recorded_order
#print axioms ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate.issued
#print axioms ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate.review_exact
#print axioms ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate.local_repair
#print axioms ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate.revision
#print axioms ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate.changed_input
#print axioms ATI.Reconstruction.HistoricalReversal.Process.AuthorityUpdate.old_boundary
