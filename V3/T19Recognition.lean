import V3.T19Fidelity

namespace ATI.Reconstruction.HistoricalReversal.Process.Recognition
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity Permission
section
open RootAuthority
variable {S G I P E B X Act Out : Type}
open Fidelity
abbrev Log (A : Type) := List (A × A)

/-- The recorded arrow is weak. A tie by itself never defeats a candidate. -/
def scan (q : Act → Rat) (a : Act) : List Act → Act × Log Act
  | [] => (a, [])
  | b :: bs =>
    let (w,L) := scan q a bs
    if q w < q b then (b,(b,w)::L) else (w,(w,b)::L)

inductive Path (L : Log Act) : Act → Act → Prop where
  | same (a) : Path L a a
  | step {a b c} : (a,b) ∈ L → Path L b c → Path L a c

variable {q : Act → Rat} {L : Log Act} {a b c : Act}

theorem extend {e : Act × Act} (h : Path L a b) : Path (e::L) a b := by
  induction h with
  | same => exact .same _
  | step t _ ih => exact .step (List.mem_cons_of_mem _ t) ih

def accurate (q : Act → Rat) (L : Log Act) :=
  ∀ a b, (a,b) ∈ L → q b ≤ q a

theorem order (h : accurate q L) (p : Path L a b) : q b ≤ q a := by
  induction p with
  | same => grind
  | step e _ ih =>
    have := h _ _ e
    grind

theorem scan_spec (q : Act → Rat) (a : Act) (xs : List Act) :
    let (w,L) := scan q a xs
    w ∈ a::xs ∧ L.length = xs.length ∧ accurate q L ∧
      ∀ c ∈ a::xs, Path L w c := by
  induction xs with
  | nil =>
    simp [scan,accurate]
    exact .same _
  | cons b bs ih =>
    simp only [scan]
    generalize scan q a bs = p at *
    obtain ⟨w,L⟩ := p
    obtain ⟨hw,len,acc,paths⟩ := ih
    split
    · refine ⟨by simp,by simp [len],?_,?_⟩
      · intro i j e
        rcases List.mem_cons.mp e with e | e
        · cases e; grind
        · exact acc _ _ e
      · intro c hc
        by_cases eq : c = b
        · subst c; exact .same _
        · exact .step (by simp) (extend (paths c (by simp at *; grind)))
    · refine ⟨by simp at *; grind,by simp [len],?_,?_⟩
      · intro i j e
        rcases List.mem_cons.mp e with e | e
        · cases e; grind
        · exact acc _ _ e
      · intro c hc
        by_cases eq : c = b
        · subst c; exact .step (by simp) (.same _)
        · exact extend (paths c (by simp at *; grind))

/-- For a log of weak comparisons alone, a guarantee for every compatible
    numeric assignment is equivalent to reachability. This concerns
    information in a log, not alternative physical histories. -/
theorem certificate (L : Log Act) (a b : Act) :
    (∀ v : Act → Rat, accurate v L → v b ≤ v a) ↔ Path L a b := by
  classical
  constructor
  · intro all
    let v : Act → Rat := fun i => if Path L i b then 1 else 0
    have h : accurate v L := by
      intro i j e
      by_cases hj : Path L j b
      · simp [v,hj,Path.step e hj]
      · unfold v
        split <;> split <;> grind
    have t := all v h
    apply Classical.byContradiction
    intro no
    simp [v,Path.same b,no] at t
    grind
  · exact fun p _ h => order h p

/-- A strict step must occur among the recorded comparisons. -/
inductive Seen (q : Act → Rat) (L : Log Act) : Act → Act → Prop where
  | strict {a b c : Act} : (a,b) ∈ L → q b < q a → Path L b c → Seen q L a c
  | prefixStep {a b c : Act} : (a,b) ∈ L → Seen q L b c → Seen q L a c

theorem decode (acc : accurate q L) :
    Seen q L a c ↔ Path L a c ∧ q c < q a := by
  constructor
  · intro s
    induction s with
    | strict e lt p =>
      have t := order acc p
      exact ⟨.step e p,by grind⟩
    | prefixStep e _ ih =>
      have t := acc _ _ e
      exact ⟨.step e ih.1,by grind⟩
  · rintro ⟨p,lt⟩
    induction p with
    | same => grind
    | @step i j k e t ih =>
      by_cases h : q j < q i
      · exact .strict e h t
      · exact .prefixStep e (ih (by grind))

theorem empty (q : Act → Rat) (a b : Act) : ¬ Seen q [] a b := by
  intro h
  cases h with
  | strict e _ _ | prefixStep e _ => simp at e

variable (R : RootReadout S G I P E) (r : PreviewRound S E B X Act)

theorem justified (op : OpenCut R) (reports : ∀ i, Report r i (q i))
    (acc : accurate q L) : ∀ i j, Seen q L i j → warranted R r i j := by
  intro i j s
  apply (intersection R r i j).mp
  apply (direction R r op i j).mpr
  rw [← (report_iff r i _).mp (reports i),← (report_iff r j _).mp (reports j)]
  exact ((decode acc).mp s).2

/-- No queries about unrepresented candidates are required. -/
theorem scan_top (op : OpenCut R) {M : PurposeStructure.Model S Act Out}
    (goal : AdvancePurpose M) (x : S) (a : Act) (xs : List Act)
    (domain : ∀ i, M.present x i ↔ i ∈ a::xs)
    (reports : ∀ i, M.present x i → Report r i (q i))
    (faith : audited R x r goal (fun i j =>
      M.present x i ∧ M.present x j ∧ Seen q (scan q a xs).2 i j))
    (dom : Conforms goal x) (sel : M.selected x c) :
    GeneralChoice.Top (M.present x) (eventReport r) c := by
  have spec := scan_spec q a xs
  generalize scan q a xs = out at *
  obtain ⟨w,L⟩ := out
  obtain ⟨hw,_,acc,paths⟩ := spec
  have pw := (domain w).mpr hw
  have hc := (dom c sel).1
  have value (i) (hi : M.present x i) := (report_iff r i _).mp (reports i hi)
  refine ⟨hc,fun i hi => ?_⟩
  rw [← value i hi,← value c hc]
  have le := order acc (paths i ((domain i).mp hi))
  apply Classical.byContradiction
  intro bad
  have lt : q c < q w := by grind
  have s : Seen q L w c := (decode acc).mpr ⟨paths c ((domain c).mp hc),lt⟩
  have neg := issue faith dom sel ⟨w,pw,pw,hc,s⟩
  have yes := (intersection R r w c).mp ((direction R r op w c).mpr
    (by rw [← value w pw,← value c hc]; exact lt))
  exact Verdict.consistent R r w c yes (neg w pw ⟨pw,hc,s⟩)

theorem scan_min (op : OpenCut R) {M : PurposeStructure.Model S Act Out}
    (goal : AdvancePurpose M) (x : S) (a : Act) (xs : List Act)
    (domain : ∀ i, M.present x i ↔ i ∈ a::xs)
    (reports : ∀ i, M.present x i → Report r i (q i))
    (faith : audited R x r goal (fun i j =>
      M.present x i ∧ M.present x j ∧ Seen q (scan q a xs).2 i j))
    (dom : Conforms goal x) (sel : M.selected x c) :
    ∀ i, M.present x i → forecastRemaining R r c ≤ forecastRemaining R r i := by
  intro i hi
  have le := (scan_top R r op goal x a xs domain reports faith dom sel).2 i hi
  apply Classical.byContradiction
  intro bad
  have := (physical_advance_iff R r i c).mpr (by grind)
  grind

namespace Test
open WholeWindow
theorem gap (W : Meter) :
    (∀ i, Report (Example.preview W) i (Example.q i)) ∧
    Conforms purpose 0 ∧ agency.selected 0 true ∧
    warranted Example.src (Example.preview W) false true ∧
    ¬ Seen Example.q [] false true ∧
    Seen Example.q (scan Example.q true [false]).2 false true := by
  refine ⟨fun i => (report_iff _ _ _).mpr (Example.measured W i).symm,
    conforms,picked.symm,?_,empty _ _ _,?_⟩
  · exact (Fidelity.Test.separation W).2.2.2.1 false true ⟨rfl,rfl⟩
  · have e : (scan Example.q true [false]).2 = [(false,true)] := by decide +kernel
    rw [e]
    exact Seen.strict (b := true) (by simp) (by decide +kernel) (.same _)

def tied (i : Nat) : Rat := if i = 2 then 9 else 6
theorem tie : Seen tied (scan tied 0 [2,1]).2 2 1 ∧
    (2,1) ∉ (scan tied 0 [2,1]).2 := by
  have e : (scan tied 0 [2,1]).2 = [(2,0),(0,1)] := by decide +kernel
  rw [e]
  exact ⟨Seen.strict (b := 0) (by simp) (by decide +kernel)
    (.step (b := 1) (by simp) (.same _)),by decide⟩
#eval scan tied 0 [2,1]
end Test
end
#print axioms extend
#print axioms order
#print axioms scan_spec
#print axioms certificate
#print axioms decode
#print axioms empty
#print axioms justified
#print axioms scan_top
#print axioms scan_min
#print axioms Test.gap
#print axioms Test.tie
end ATI.Reconstruction.HistoricalReversal.Process.Recognition
