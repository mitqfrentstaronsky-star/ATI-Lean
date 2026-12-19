import V3.T19ModelEvaluation
namespace ATI.Reconstruction.HistoricalReversal.Process.ScopeAudit
open ForwardDefinition EquivalenceAttempt Recognition ModelEvaluation T19Closure
open Verdict.Three Verdict.Three.Act3
def goal : D7Action.Goal Act3 := D7Action.permissiveGoal (fun _ => True)
def decision : D7Action.Decision Act3 Act3 :=
  ⟨fun a => a ≠ best, id, lottery, by decide, lottery⟩
def dom : D7Action.PurposeDominance goal decision where
  respects_condition := trivial
  advances := fun a b => expected b < expected a
  strict_direction := by
    intro a b ha _ h eq
    change lottery = b at eq
    subst b
    cases a with
    | best => exact ha rfl
    | sure => exact (by decide +kernel : ¬ expected lottery < expected sure) h
    | lottery => exact (by decide +kernel : ¬ expected lottery < expected lottery) h
def L : Log Act3 := [(lottery,sure)]

theorem gap (W : Meter) :
    (∀ i, decision.represented i →
      forecastRemaining Example.src (trial W) decision.selected ≤ forecastRemaining Example.src (trial W) i) ∧
    (trial W).represented best ∧
    forecastRemaining Example.src (trial W) best < forecastRemaining Example.src (trial W) decision.selected := by
  have one (i j : Act3) (h : (i,j) ∈ L) : i = lottery ∧ j = sure := by simpa [L] using h
  have inside : internal decision.represented L := by
    intro i j e
    obtain ⟨rfl,rfl⟩ := one i j e
    exact ⟨by simp [decision],by simp [decision]⟩
  have acc : accurate (eventReport (trial W)) L := by
    intro i j e
    obtain ⟨rfl,rfl⟩ := one i j e
    rw [actual_mean,actual_mean]
    decide +kernel
  have span : spans decision.represented L := by
    refine ⟨lottery,by simp [decision],?_⟩
    intro i hi
    cases i with
    | best => exact False.elim (hi rfl)
    | lottery => exact .same _
    | sure => exact .step (b := sure) (by simp [L]) (.same _)
  have done : answered dom L Example.src (trial W) := by
    apply (answered_cost dom L Example.src (trial W) Example.open_cut).mpr
    intro i j _
    rw [actual_mean,actual_mean]
    exact Iff.rfl
  refine ⟨ordered_min dom L Example.src (trial W) inside acc span expected
    (fun _ _ _ _ => Iff.rfl) done ?_,trivial,?_⟩
  · intro i j e eq
    obtain ⟨rfl,rfl⟩ := one i j e
    rw [actual_mean,actual_mean] at eq
    exact False.elim ((by decide +kernel : expected lottery ≠ expected sure) eq)
  · apply (physical_advance_iff Example.src (trial W) _ _).mp
    rw [actual_mean,actual_mean]
    change expected lottery < expected best
    decide +kernel
#print axioms gap
end ATI.Reconstruction.HistoricalReversal.Process.ScopeAudit

namespace ATI.Reconstruction.HistoricalReversal.Process.ScopeAudit
open ForwardDefinition EquivalenceAttempt Recognition ModelEvaluation Self NoTruncation
variable {S G I P E B X Act Out : Type}
variable {g : D7Action.Goal Out} {d : D7Action.Decision Act Out}
variable (D : D7Action.PurposeDominance g d) (L : Log Act)
variable (R : RootReadout S G I P E) (r : PreviewRound S E B X Act)

/-- Exact local order cost of the two derivation arguments, including
reverse queries only on ties. No numerical identity of the score. -/
theorem cost (op : OpenCut R) :
    (answered D L R r ∧
      ∀ i j, (i,j) ∈ L → eventReport r i = eventReport r j →
        Derivation R r (.ask j) (.ask i) (D.advances j i)) ↔
    ((∀ i j, (i,j) ∈ L → (D.advances i j ↔ eventReport r j < eventReport r i)) ∧
     (∀ i j, (i,j) ∈ L → eventReport r i = eventReport r j → ¬ D.advances j i)) := by
  rw [answered_cost D L R r op]
  constructor
  · rintro ⟨h,b⟩
    refine ⟨h,?_⟩
    intro i j e eq win
    have lt : eventReport r i < eventReport r j := (sound R r (b i j e eq)).mp win
    grind
  · rintro ⟨h,b⟩
    refine ⟨h,?_⟩
    intro i j e eq
    obtain ⟨z,t⟩ := Self.complete R r op j i
    have s : z ↔ eventReport r i < eventReport r j := sound R r t
    have hne := b i j e eq
    have side : z ↔ D.advances j i := by grind
    exact (propext side) ▸ t

/-- Sufficient domain check for the strengthened conclusion, including
membership of the actual selected means in the preview. -/
theorem aligned_minimum (align : ∀ i, r.represented i ↔ d.represented i)
    (inside : internal d.represented L) (acc : accurate (eventReport r) L)
    (span : spans d.represented L)
    (v : Act → Rat) (score : scored D v) (done : answered D L R r)
    (back : ∀ i j, (i,j) ∈ L → eventReport r i = eventReport r j →
      Derivation R r (.ask j) (.ask i) (D.advances j i)) :
    r.represented d.selected ∧ ∀ i, r.represented i →
      forecastRemaining R r d.selected ≤ forecastRemaining R r i := by
  exact ⟨(align _).mpr d.selected_represented,fun i hi =>
    ordered_min D L R r inside acc span v score done back i ((align i).mp hi)⟩
#print axioms cost
#print axioms aligned_minimum
end ATI.Reconstruction.HistoricalReversal.Process.ScopeAudit
