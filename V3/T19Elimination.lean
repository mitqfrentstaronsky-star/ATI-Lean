import V3.T19RootAuthority

namespace ATI.Reconstruction.HistoricalReversal.Process.Elimination
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity Permission
noncomputable section
open RootAuthority
variable {S G I P E B X Act Out : Type}
variable (R : RootReadout S G I P E) (calls : S → G → G → Prop)
  (x : S) (star : G) (r : PreviewRound S E B X Act)

/-- A challenger replaces the incumbent with a proof from the root.
    Keeping the incumbent requires a negative derivation on this pair.
    A missing answer is not a negative derivation. -/
inductive Run : List Act → Act → Prop where
  | first (a) : Run [a] a
  | replace {a b xs} : Run xs b →
      License R calls x r star (.ask a) (.ask b) → Run (a :: xs) a
  | retain {a b xs} : Run xs b → Verdict.Rejected R r a b → Run (a :: xs) b

variable (ok : ¬ Der R (fun _ => False)) (op : OpenCut R) (root : R.A.root x star)
include op root in
theorem exists_run (xs : List Act) (ne : xs ≠ []) :
    ∃ a, Run R calls x star r xs a := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases e : xs = []
    · subst xs
      exact ⟨a,.first a⟩
    obtain ⟨b,h⟩ := ih e
    rcases Verdict.total R r op a b with y | n
    · exact ⟨a,.replace h (least R r (at_root R calls x r root) y)⟩
    · exact ⟨b,.retain h n⟩

include ok op in
theorem result {xs : List Act} {c : Act} (run : Run R calls x star r xs c) :
    c ∈ xs ∧ ∀ m ∈ xs, eventReport r m ≤ eventReport r c := by
  induction run with
  | first a => simp
  | @replace a b xs _ yes ih =>
    have lt := (direction R r op a b).mp
      ((intersection R r a b).mpr (erase R calls x r ok yes).2)
    refine ⟨by simp, fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with e | h
    · subst m; grind
    · have t := ih.2 m h
      grind
  | @retain a b xs _ no ih =>
    have le : eventReport r a ≤ eventReport r b := by
      apply Classical.byContradiction
      intro bad
      have lt : eventReport r b < eventReport r a := by grind
      exact Verdict.consistent R r a b
        ((intersection R r a b).mp ((direction R r op a b).mpr lt)) no
    refine ⟨List.mem_cons_of_mem _ ih.1, fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with e | h
    · exact e ▸ le
    · exact ih.2 m h

include ok op in
theorem exact_run (present : Act → Prop) (c : Act) :
    (∃ xs : List Act, (∀ m, m ∈ xs ↔ present m) ∧ Run R calls x star r xs c) ↔
    (∃ xs : List Act, ∀ m, m ∈ xs ↔ present m) ∧
      GeneralChoice.Top present (eventReport r) c := by
  constructor
  · rintro ⟨xs,h,u⟩
    have s := result R calls x star r ok op u
    exact ⟨⟨xs,h⟩,(h c).mp s.1,fun m hm => s.2 m ((h m).mpr hm)⟩
  · rintro ⟨⟨xs,h⟩,hc,top⟩
    suffices ∀ ys : List Act, (∀ m ∈ ys, present m) →
        Run R calls x star r (ys ++ [c]) c by
      refine ⟨xs ++ [c],?_,this xs (fun m => (h m).mp)⟩
      intro m
      simp only [List.mem_append,List.mem_singleton,h]
      exact ⟨fun z => z.elim id (fun e => e.symm ▸ hc),Or.inl⟩
    intro ys
    induction ys with
    | nil => intro _; exact .first c
    | cons a ys ih =>
      intro p
      apply Run.retain (ih fun m hm => p m (List.mem_cons_of_mem _ hm))
      rcases Verdict.total R r op a c with y | n
      · have lt := (direction R r op a c).mp ((intersection R r a c).mpr y)
        have le := top a (p a (by simp))
        grind
      · exact n

/- Only an omitted challenge capable of defeating the issued act matters.
    No assumption about comparisons among the other acts. -/
variable {M : PurposeStructure.Model S Act Out} (goal : AdvancePurpose M)
include op root in
theorem missed_at_issue (dom : Conforms goal x) {c : Act} (sel : M.selected x c)
    (bad : ¬ GeneralChoice.Top (M.present x) (eventReport r) c) :
    ∃ a, M.present x a ∧ License R calls x r star (.ask a) (.ask c) ∧
      ¬ goal.advances x a c ∧ ¬ Verdict.Rejected R r a c := by
  obtain ⟨hc,_,no⟩ := dom c sel
  apply Classical.byContradiction
  intro absent
  refine bad ⟨hc,fun a ha => ?_⟩
  apply Classical.byContradiction
  intro badle
  have lt : eventReport r c < eventReport r a := by grind
  have y := (intersection R r a c).mp ((direction R r op a c).mpr lt)
  exact absent ⟨a,ha,least R r (at_root R calls x r root) y,
    fun h => no ⟨a,ha,h⟩,Verdict.consistent R r a c y⟩

/- For any fixed enumeration, one final audit against its survivor suffices. -/
include ok op in
theorem final_check {xs : List Act} {w c : Act}
    (cover : ∀ m, m ∈ xs ↔ M.present x m)
    (run : Run R calls x star r xs w)
    (dom : Conforms goal x) (sel : M.selected x c)
    (answer : goal.advances x w c ∨ Verdict.Rejected R r w c) :
    GeneralChoice.Top (M.present x) (eventReport r) c := by
  obtain ⟨hc,_,no⟩ := dom c sel
  obtain ⟨hw,top⟩ := result R calls x star r ok op run
  rcases answer with yes | neg
  · exact (no ⟨w,(cover w).mp hw,yes⟩).elim
  refine ⟨hc,fun m hm => ?_⟩
  have le := top m ((cover m).mpr hm)
  apply Classical.byContradiction
  intro bad
  have lt : eventReport r c < eventReport r w := by grind
  exact Verdict.consistent R r w c
    ((intersection R r w c).mp ((direction R r op w c).mpr lt)) neg

/- The final negative audit alone is exactly as strong as optimality
    when the survivor has already been computed. -/
include ok op in
theorem audit_cost {xs : List Act} {w c : Act}
    (run : Run R calls x star r xs w) (hc : c ∈ xs) :
    Verdict.Rejected R r w c ↔ GeneralChoice.Top (fun a => a ∈ xs) (eventReport r) c := by
  obtain ⟨hw,top⟩ := result R calls x star r ok op run
  constructor
  · intro neg
    refine ⟨hc,fun m hm => ?_⟩
    have le := top m hm
    apply Classical.byContradiction
    intro bad
    have lt : eventReport r c < eventReport r w := by grind
    exact Verdict.consistent R r w c
      ((intersection R r w c).mp ((direction R r op w c).mpr lt)) neg
  · rintro ⟨_,h⟩
    rcases Verdict.total R r op w c with y | n
    · have lt := (direction R r op w c).mp ((intersection R r w c).mpr y)
      have le := h w hw
      grind
    · exact n

include ok in
theorem deterministic {xs : List Act} {a b : Act}
    (u : Run R calls x star r xs a) (v : Run R calls x star r xs b) : a = b := by
  have empty {c} (h : Run R calls x star r [] c) : False := by cases h
  induction u generalizing b with
  | first =>
    cases v with
    | first => rfl
    | replace t _ | retain t _ => exact (empty t).elim
  | replace t pos ih =>
    cases v with
    | first => exact (empty t).elim
    | replace => rfl
    | retain s neg =>
      cases ih s
      exact (Verdict.consistent R r _ _ (erase R calls x r ok pos).2 neg).elim
  | retain t neg ih =>
    cases v with
    | first => exact (empty t).elim
    | retain s _ => exact ih s
    | replace s pos =>
      cases ih s
      exact (Verdict.consistent R r _ _ (erase R calls x r ok pos).2 neg).elim
end
#print axioms exists_run
#print axioms result
#print axioms exact_run
#print axioms missed_at_issue
#print axioms final_check
#print axioms audit_cost
#print axioms deterministic
end ATI.Reconstruction.HistoricalReversal.Process.Elimination
