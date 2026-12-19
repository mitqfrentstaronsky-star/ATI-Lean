import V3.T19Recognition

namespace ATI.Reconstruction.HistoricalReversal.Process.ModelEvaluation
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity Permission
section
open RootAuthority
variable {S G I P E B X Act Out : Type}
open Recognition
variable {g : D7Action.Goal Out} {d : D7Action.Decision Act Out}
variable (D : D7Action.PurposeDominance g d)
def Outranked (c : Act) := ∃ i, d.represented i ∧ D.advances i c

theorem binding {c : Act} (p : d.represented c) (h : Outranked D c) :
    d.selected ≠ c := by
  obtain ⟨i,pi,e⟩ := h
  exact D.strict_direction i c pi p e

variable (q : Act → Rat) (L : Log Act)
/-- Along a recorded equal step, transfer the existence of an objection.
    Neither equality of all rankings nor transitivity is required. -/
def tieTransfer := ∀ i j, (i,j) ∈ L → q i = q j →
    Outranked D i → Outranked D j

/-- The structural test on the record is independent of the command. -/
def spans (rep : Act → Prop) (log : Log Act) :=
  ∃ w, rep w ∧ ∀ i, rep i → Path log w i

def internal (rep : Act → Prop) (log : Log Act) :=
  ∀ i j, (i,j) ∈ log → rep i ∧ rep j

/-- Each node below a strict loss receives some objection.
    No claim about which challenger the model uses. -/
theorem carry_path (inside : internal d.represented L)
    (acc : accurate q L)
    (localWin : ∀ i j, (i,j) ∈ L → q j < q i → D.advances i j)
    (ties : tieTransfer D q L) {i j : Act} (p : Path L i j)
    (start : Outranked D i ∨ q j < q i) : Outranked D j := by
  induction p with
  | same => exact start.resolve_right (by grind)
  | @step a b c e _ ih =>
    apply ih
    by_cases lt : q b < q a
    · exact Or.inl ⟨a,(inside a b e).1,localWin a b e lt⟩
    have le := acc a b e
    have eq : q a = q b := by grind
    rcases start with h | h
    · exact Or.inl (ties a b e eq h)
    · exact Or.inr (by grind)

theorem outcome (inside : internal d.represented L) (acc : accurate q L)
    (span : spans d.represented L)
    (localWin : ∀ i j, (i,j) ∈ L → q j < q i → D.advances i j)
    (ties : tieTransfer D q L) :
    GeneralChoice.Top d.represented q d.selected := by
  obtain ⟨w,_,path⟩ := span
  refine ⟨d.selected_represented,fun i hi => ?_⟩
  apply Classical.byContradiction
  intro bad
  have le := order acc (path i hi)
  have o := carry_path D q L inside acc localWin ties
    (path _ d.selected_represented) (Or.inr (by grind))
  exact binding D d.selected_represented o rfl

variable (R : RootReadout S G I P E) (r : PreviewRound S E B X Act)

/-- An answer is a derivation of the model's own proposition, only for
    comparisons actually recorded. No independent recognition table. -/
def answered := ∀ i j, (i,j) ∈ L →
    Derivation R r (.ask i) (.ask j) (D.advances i j)

theorem local_iff (done : answered D L R r) (i j : Act) (h : (i,j) ∈ L) :
    D.advances i j ↔ eventReport r j < eventReport r i :=
  sound R r (done i j h)

theorem local_cost (op : OpenCut R) :
    (∀ i j, (i,j) ∈ L → ∃ z, Derivation R r (.ask i) (.ask j) z ∧
      (z ↔ D.advances i j)) ↔
    (∀ i j, (i,j) ∈ L → (D.advances i j ↔ eventReport r j < eventReport r i)) := by
  constructor
  · intro h i j e
    obtain ⟨z,t,eq⟩ := h i j e
    exact eq.symm.trans (sound R r t)
  · intro h i j e
    obtain ⟨z,t⟩ := complete R r op i j
    exact ⟨z,t,(sound R r t).trans (h i j e).symm⟩

theorem minimum (inside : internal d.represented L)
    (acc : accurate (eventReport r) L) (span : spans d.represented L)
    (done : answered D L R r) (ties : tieTransfer D (eventReport r) L) :
    ∀ i, d.represented i → forecastRemaining R r d.selected ≤ forecastRemaining R r i := by
  intro i hi
  have top := outcome D (eventReport r) L inside acc span
    (fun a b e => (local_iff D L R r done a b e).mpr) ties
  have le := top.2 i hi
  apply Classical.byContradiction
  intro bad
  have := (physical_advance_iff R r i d.selected).mpr (by grind)
  grind

/-- T-DOM's ordered evaluator, not identified with the event report. -/
def scored (v : Act → Rat) := ∀ i j, d.represented i → d.represented j →
  (D.advances i j ↔ v j < v i)

theorem tie_from_score (inside : internal d.represented L)
    (v : Act → Rat) (score : scored D v)
    (both : ∀ i j, (i,j) ∈ L → q i = q j → ¬ D.advances i j ∧ ¬ D.advances j i) :
    tieTransfer D q L := by
  rintro i j e eq ⟨a,ha,h⟩
  obtain ⟨pi,pj⟩ := inside i j e
  obtain ⟨n,m⟩ := both i j e eq
  have x := mt (score i j pi pj).mpr n
  have y := mt (score j i pj pi).mpr m
  have z := (score a i ha pi).mp h
  exact ⟨a,ha,(score a j ha pj).mpr (by grind)⟩

/-- No scan, separate audit, all-pair coverage, or choice calibration.
    The reverse question is needed only on recorded equalities. -/
theorem ordered_min (inside : internal d.represented L)
    (acc : accurate (eventReport r) L) (span : spans d.represented L)
    (v : Act → Rat) (score : scored D v) (done : answered D L R r)
    (back : ∀ i j, (i,j) ∈ L → eventReport r i = eventReport r j →
      Derivation R r (.ask j) (.ask i) (D.advances j i)) :
    ∀ i, d.represented i → forecastRemaining R r d.selected ≤ forecastRemaining R r i := by
  apply minimum D L R r inside acc span done
  apply tie_from_score D _ L inside v score
  intro i j e eq
  have h := local_iff D L R r done i j e
  have k : D.advances j i ↔ eventReport r i < eventReport r j :=
    sound R r (back i j e eq)
  rw [h,k]
  grind

/-- The local equivalence is the exact cost with propositional extensionality. -/
theorem answered_cost (op : OpenCut R) :
    answered D L R r ↔
    ∀ i j, (i,j) ∈ L → (D.advances i j ↔ eventReport r j < eventReport r i) := by
  refine ⟨fun h => local_iff D L R r h,fun h i j e => ?_⟩
  obtain ⟨z,t,eq⟩ := (local_cost D L R r op).mpr h i j e
  exact (propext eq) ▸ t

namespace Test
def decision : D7Action.Decision Nat Unit :=
  ⟨fun i => i ≤ 2, fun _ => (), 1, by decide, ()⟩
def target : D7Action.Goal Unit := D7Action.permissiveGoal (fun _ => True)
def v (i : Nat) : Rat := if i = 0 then 0 else 1
def dom : D7Action.PurposeDominance target decision where
  respects_condition := trivial
  advances := fun a b => v b < v a
  strict_direction := by
    intro i j _ _ lt eq
    subst j
    change v 1 < v i at lt
    unfold v at lt
    split at lt <;> grind
def edges : Log Nat := [(2,0),(0,1)]
open Recognition.Test
theorem one_way :
    scored dom v ∧ internal decision.represented edges ∧ accurate tied edges ∧
    spans decision.represented edges ∧
    (∀ i j, (i,j) ∈ edges → (dom.advances i j ↔ tied j < tied i)) ∧
    ¬ tieTransfer dom tied edges ∧
    ¬ GeneralChoice.Top decision.represented tied decision.selected := by
  refine ⟨fun _ _ _ _ => Iff.rfl,?_,?_,⟨2,by simp [decision],?_⟩,?_,?_,?_⟩
  · intro i j h
    simp [edges] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [decision]
  · intro i j h
    simp [edges] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  · intro i hi
    change i ≤ 2 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact .step (b := 0) (by simp [edges]) (.same _)
    · exact .step (b := 0) (by simp [edges]) (.step (b := 1) (by simp [edges]) (.same _))
    · exact .same _
  · intro i j h
    simp [edges] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      change (_ < _ ↔ _ < _) <;> decide +kernel
  · intro tr
    have h := tr 0 1 (by simp [edges]) (by decide +kernel)
      ⟨2,by simp [decision],show v 0 < v 2 by decide +kernel⟩
    exact binding dom (c := 1) (by simp [decision]) h rfl
  · intro h
    have z := h.2 2 (by simp [decision])
    exact (by decide +kernel : ¬ tied 2 ≤ tied 1) z
end Test
end
#print axioms binding
#print axioms carry_path
#print axioms outcome
#print axioms local_iff
#print axioms local_cost
#print axioms minimum
#print axioms tie_from_score
#print axioms ordered_min
#print axioms answered_cost
#print axioms Test.one_way
end ATI.Reconstruction.HistoricalReversal.Process.ModelEvaluation
