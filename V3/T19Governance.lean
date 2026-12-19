import V3.T19AuthorityUpdate

namespace ATI.Reconstruction.HistoricalReversal.Process.Governance
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity Permission RootAuthority AuthorityUpdate NoTruncationTrace
noncomputable section
variable {S G I P E B X Act Out : Type} {M : PurposeStructure.Model S Act Out}
variable (R : RootReadout S G I P E) (calls : S → G → G → Prop)
    (x : S) (star : G) (r : PreviewRound S E B X Act)
    (gs : G → AdvancePurpose M) (read : S → Out)

/-- The update controls reasons actually used. Silence is still possible.
    Matching menus is explicit, with no identity of future event lists. -/
structure Updated : Prop where
  content : Self.Updated R gs read x star
  menu : SamePreviewDomain (M := M) x r
  warrant : ∀ a b, M.present x a → M.present x b → (gs star).advances x a b →
    backed R calls x r a b

def Survivor (g : AdvancePurpose M) (y : S) (b : Act) :=
  M.present y b ∧ ¬ ∃ a, M.present y a ∧ g.advances y a b

/-- A stop is legitimate only when unresolved survivors can be treated
    as tied. Quantification over ordered pairs checks both directions.
    Eliminated pairs need not have been compared with the winner. -/
structure Conforms : Prop where
  updated : Updated R calls x star r gs read
  action : AdvanceDefinition.Conforms (gs star) x
  settled : ∀ a b, Survivor (gs star) x a → Survivor (gs star) x b → a ≠ b →
    ∃ p, Refusal R calls x r p (.ask a) (.ask b)

theorem provenance (ok : ¬ Der R (fun _ => False))
    (u : Updated R calls x star r gs read) {a b}
    (ha : M.present x a) (hb : M.present x b) (d : (gs star).advances x a b) :
    ∃ p, Trace R calls x star p ∧ License R calls x r p (.ask a) (.ask b) := by
  obtain ⟨p,l⟩ := u.warrant a b ha hb d
  exact ⟨p,(unique_origin R calls x star u.content.sole p).mp (erase R calls x r ok l).1,l⟩

theorem licensed_step (ok : ¬ Der R (fun _ => False))
    (u : Updated R calls x star r gs read) {a b}
    (ha : M.present x a) (hb : M.present x b) (d : (gs star).advances x a b) :
    eventReport r b < eventReport r a := by
  obtain ⟨_,_,l⟩ := provenance R calls x star r gs read ok u ha hb d
  obtain ⟨z,h,t⟩ := (erase R calls x r ok l).2
  exact (sound R r h).mp t

theorem survivor_le (ok : ¬ Der R (fun _ => False))
    (h : Conforms R calls x star r gs read) {a b}
    (ha : Survivor (gs star) x a) (hb : Survivor (gs star) x b) :
    eventReport r a ≤ eventReport r b := by
  by_cases e : a = b
  · rw [e]
    exact Rat.le_refl
  obtain ⟨p,l⟩ := h.settled a b ha hb e
  obtain ⟨_,z,d,t⟩ := (refusal_origin R calls x star r ok h.updated.content.sole p a b).mp l
  have n : ¬ eventReport r b < eventReport r a := fun k => t ((sound R r d).mpr k)
  grind only

/-- Follow strict objections. The list bounds the remaining possible
    challengers. No maximizer, transitivity of advances, or completeness. -/
theorem reach_survivor (ok : ¬ Der R (fun _ => False))
    (u : Updated R calls x star r gs read) (xs : List Act) (m : Act)
    (hm : M.present x m)
    (cover : ∀ a, M.present x a → eventReport r m < eventReport r a → a ∈ xs) :
    ∃ b, Survivor (gs star) x b ∧ eventReport r m ≤ eventReport r b := by
  classical
  suffices aux : ∀ n : Nat, ∀ (ys : List Act), ys.length ≤ n → ∀ v, M.present x v →
      (∀ a, M.present x a → eventReport r v < eventReport r a → a ∈ ys) →
      ∃ b, Survivor (gs star) x b ∧ eventReport r v ≤ eventReport r b from
    aux xs.length xs (Nat.le_refl _) m hm cover
  intro n
  induction n with
  | zero =>
    intro ys len v hv bound
    refine ⟨v,⟨hv,?_⟩,Rat.le_refl⟩
    rintro ⟨a,ha,d⟩
    have k := bound a ha (licensed_step R calls x star r gs read ok u ha hv d)
    cases ys with
    | nil => exact List.not_mem_nil k
    | cons => simp only [List.length_cons] at len; omega
  | succ n ih =>
    intro ys len v hv bound
    by_cases blocked : ∃ a, M.present x a ∧ (gs star).advances x a v
    · obtain ⟨a,ha,d⟩ := blocked
      have lt := licensed_step R calls x star r gs read ok u ha hv d
      have len' : (ys.erase a).length ≤ n := by
        rw [List.length_erase_of_mem (bound a ha lt)]
        omega
      obtain ⟨b,hb,k⟩ := ih (ys.erase a) len' a ha (by
        intro t ht g
        exact (List.mem_erase_of_ne (show t ≠ a by intro e; subst t; grind only)).mpr
          (bound t ht (by grind only)))
      exact ⟨b,hb,by grind only⟩
    · exact ⟨v,⟨hv,blocked⟩,Rat.le_refl⟩

theorem survivor_top (ok : ¬ Der R (fun _ => False))
    (h : Conforms R calls x star r gs read)
    (finite : ∃ xs : List Act, ∀ a, M.present x a → a ∈ xs)
    {c} (hc : Survivor (gs star) x c) :
    GeneralChoice.Top (M.present x) (eventReport r) c := by
  obtain ⟨xs,cover⟩ := finite
  refine ⟨hc.1,?_⟩
  intro m hm
  obtain ⟨b,hb,k⟩ := reach_survivor R calls x star r gs read ok h.updated xs m hm
    (fun a ha _ => cover a ha)
  have := survivor_le R calls x star r gs read ok h hb hc
  grind only

theorem issued (ok : ¬ Der R (fun _ => False))
    (h : Conforms R calls x star r gs read)
    (finite : ∃ xs : List Act, ∀ a, M.present x a → a ∈ xs)
    {c} (sel : M.selected x c) :
    R.N.ought R.x (tokenDone R star) ∧ GeneralChoice.Top r.represented (eventReport r) c := by
  obtain ⟨hc,_,no⟩ := h.action c sel
  have top := survivor_top R calls x star r gs read ok h finite (c := c) ⟨hc,no⟩
  exact ⟨(self_application R gs read x star h.updated.content).2.2.2.1,
    (h.updated.menu c).mp hc,fun m hm => top.2 m ((h.updated.menu m).mpr hm)⟩

/-- Strength of the stopping requirement, independently of menu finiteness. -/
theorem stop_iff (ok : ¬ Der R (fun _ => False)) (op : OpenCut R)
    (u : Updated R calls x star r gs read)
    (d : AdvanceDefinition.Conforms (gs star) x) :
    Conforms R calls x star r gs read ↔
    ∀ a b, Survivor (gs star) x a → Survivor (gs star) x b →
      eventReport r a = eventReport r b := by
  constructor
  · intro h a b ha hb
    have l := survivor_le R calls x star r gs read ok h ha hb
    have k := survivor_le R calls x star r gs read ok h hb ha
    grind only
  · intro eq
    refine ⟨u,d,?_⟩
    intro a b ha hb _
    obtain ⟨z,t⟩ := complete R r op a b
    refine ⟨star,root_refusal R calls x r u.content.adopted.1 t ?_⟩
    intro h
    have k : eventReport r b < eventReport r a := (sound R r t).mp h
    have := eq a b ha hb
    grind only

open WholeWindow
theorem old_fails (W : Meter) :
    Updated Example.src Check.noneCalled 0 () (Example.preview W) family readCut ∧
    AdvanceDefinition.Conforms purpose 0 ∧
    ¬ Conforms Example.src Check.noneCalled 0 () (Example.preview W) family readCut := by
  have u : Updated Example.src Check.noneCalled 0 () (Example.preview W) family readCut :=
    ⟨update,fun _ => Iff.rfl,fun m n _ _ a => ⟨(),(Check.missed W).2.2.1 m n a⟩⟩
  refine ⟨u,conforms,?_⟩
  intro h
  have alive (m : Bool) : Survivor purpose 0 m := by
    refine ⟨True.intro,?_⟩
    rintro ⟨b,_,k⟩
    change ahead (forecastLaw b) (forecastLaw m) at k
    cases b <;> cases m
    · have := k.1; grind only
    · exact crossing.1 k
    · exact crossing.2 k
    · have := k.1; grind only
  have e := (stop_iff Example.src Check.noneCalled 0 () (Example.preview W) family readCut
    Check.original_consistent Example.open_cut u conforms).mp h false true (alive false) (alive true)
  rw [Example.measured,Example.measured] at e
  revert e
  decide +kernel

namespace Sparse
open Verdict.Three Verdict.Three.Act3
def model : PurposeStructure.Model Nat Act3 (Law Rat) where
  present := fun _ _ => True
  predicts := fun _ m => push Example.coin (value m)
  selected := fun _ m => m = best
  selected_present := fun _ _ _ => True.intro

def chain (a b : Act3) := (a = lottery ∧ b = sure) ∨ (a = best ∧ b = lottery)
def team : Unit → AdvancePurpose model := fun _ => {
  purpose := {
    target := purpose.purpose.target
    condition := fun _ _ => True
    necessary := fun _ _ _ => True.intro
    directs := fun _ _ => True
    evaluation := fun _ _ _ => Iff.rfl
  }
  advances := fun _ => chain
}

theorem sparse_chain_works (W : Meter) :
    Conforms Example.src Check.noneCalled 0 () (trial W) team readCut ∧
    ¬ (team ()).advances 0 best sure ∧
    eventReport (trial W) sure < eventReport (trial W) best := by
  have base : Self.Updated Example.src team readCut 0 () :=
    ⟨⟨update.adopted.1,update.adopted.2⟩,update.sole,update.token⟩
  have last (a : Act3) (ha : Survivor (team ()) 0 a) : a = best := by
    cases a with
    | best => rfl
    | sure => exact (ha.2 ⟨lottery,True.intro,Or.inl ⟨rfl,rfl⟩⟩).elim
    | lottery => exact (ha.2 ⟨best,True.intro,Or.inr ⟨rfl,rfl⟩⟩).elim
  refine ⟨⟨⟨base,fun _ => Iff.rfl,?_⟩,?_,?_⟩,?_,?_⟩
  · intro a b _ _ d
    refine ⟨(),?_⟩
    apply (direction Example.src (trial W) Example.open_cut a b).mpr _
      _ (at_root Example.src Check.noneCalled 0 (trial W) base.adopted.1)
    rw [actual_mean,actual_mean]
    change chain a b at d
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  · intro c sel
    change c = best at sel
    subst c
    refine ⟨True.intro,True.intro,?_⟩
    rintro ⟨a,_,k⟩
    change chain a best at k
    simp [chain] at k
  · intro a b ha hb ne
    exact (ne ((last a ha).trans (last b hb).symm)).elim
  · change ¬ chain best sure
    simp [chain]
  · rw [actual_mean,actual_mean]
    decide +kernel
end Sparse

theorem replacement_fails (W : Meter) :
    ¬ Updated Example.src Check.noneCalled 0 () (Example.preview W)
      (QueryBridge.change family (fun _ _ a b => a = true ∧ b = false)) readCut := by
  intro u
  have k := licensed_step Example.src Check.noneCalled 0 () (Example.preview W) _ readCut
    Check.original_consistent u (a := true) (b := false) True.intro True.intro ⟨rfl,rfl⟩
  rw [Example.measured,Example.measured] at k
  revert k
  decide +kernel

namespace Tie
def bothSure (W : Meter) := { Example.preview W with
  history := fun _ => (Example.preview W).history true }
def model (choice : Bool) : PurposeStructure.Model Nat Bool (Law Rat) where
  present := fun _ _ => True
  predicts := fun _ _ => forecastLaw true
  selected := fun _ m => m = choice
  selected_present := fun _ _ _ => True.intro
def team (choice : Bool) : Unit → AdvancePurpose (model choice) := fun _ => {
  purpose := {
    target := purpose.purpose.target
    condition := fun _ _ => True
    necessary := fun _ _ _ => True.intro
    directs := fun _ _ => True
    evaluation := fun _ _ _ => Iff.rfl
  }
  advances := fun _ _ _ => False
}
theorem either_choice (W : Meter) (choice : Bool) :
    Conforms Example.src Check.noneCalled 0 () (bothSure W) (team choice) readCut ∧
    (model choice).selected 0 choice := by
  have base : Self.Updated Example.src (team choice) readCut 0 () :=
    ⟨⟨update.adopted.1,update.adopted.2⟩,update.sole,update.token⟩
  have u : Updated Example.src Check.noneCalled 0 () (bothSure W) (team choice) readCut :=
    ⟨base,fun _ => Iff.rfl,fun _ _ _ _ h => False.elim h⟩
  have d : AdvanceDefinition.Conforms (team choice ()) 0 :=
    fun _ _ => ⟨True.intro,True.intro,fun ⟨_,_,h⟩ => False.elim h⟩
  exact ⟨(stop_iff Example.src Check.noneCalled 0 () (bothSure W) (team choice) readCut
    Check.original_consistent Example.open_cut u d).mpr (fun _ _ _ _ => rfl),rfl⟩
end Tie
end
end ATI.Reconstruction.HistoricalReversal.Process.Governance
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Governance.provenance
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Governance.licensed_step
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Governance.survivor_le
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Governance.reach_survivor
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Governance.survivor_top
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Governance.issued
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Governance.stop_iff
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Governance.old_fails
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Governance.Sparse.sparse_chain_works
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Governance.replacement_fails
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Governance.Tie.either_choice
