import DirectRoute
namespace ATI.Reconstruction.HistoricalReversal.Process.T19Review
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge JournalBoundary FinalBattle SourceClosure
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (r : PreviewRound S E B X A) (R : RootReadout S G I P E)
  (calls : S → G → G → Prop) (x : S) (V : ATI.FourScore.Reader)

variable {done D N : A → A → Prop}

/-- Explicit negative output, distinct from absence of an affirmative one.
    N is the negative answer to "strictly better?", not a reverse ranking. -/
def NegativeSource (done N : A → A → Prop) : Prop :=
  ∀ m n, M.present x m → M.present x n → done m n → N m n →
    ∃ g, RefusalP r R calls x V g (.ask m) (.ask n)

def Settled (D N done : A → A → Prop) : Prop :=
  ∀ m n, M.present x m → M.present x n → done m n → D m n ∨ N m n

theorem veto_of_settled (answers : Settled (M := M) x D N done)
    (negative : NegativeSource (M := M) r R calls x V done N) :
    VetoSourced (M := M) r R calls x V done D := by
  intro m n hm hn hd no
  exact negative m n hm hn hd ((answers m n hm hn hd).resolve_left no)

/-- Withholding both answers is consistent with sourcing every output.
    It fails the settlement premise, and need not satisfy VetoSourced. -/
theorem no_output_gap (ok : ¬ RootAuthority.Der R (fun _ => False))
    {m n} (hm : M.present x m) (hn : M.present x n) (hd : done m n)
    (lt : vRead r V resolved n < vRead r V resolved m) :
    Sourced (M := M) r R calls x V done (fun _ _ => False) ∧
    NegativeSource (M := M) r R calls x V done (fun _ _ => False) ∧
    ¬ Settled (M := M) x (fun _ _ => False) (fun _ _ => False) done ∧
    ¬ VetoSourced (M := M) r R calls x V done (fun _ _ => False) :=
  ⟨fun _ _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim,
    fun ans => (ans m n hm hn hd).elim id id,
    fun veto => carries r R calls x V ok veto hm hn hd lt⟩

/-- A bound, not an identification of registerability with actual uptake.
    Every gap larger than ε must have an answer. -/
theorem resolution_bound
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (a : ATI.FourScore.Origin.Audit V) {p : AdvancePurpose M} {c : A}
    (answers : Settled (M := M) x (p.advances x) N done)
    (negative : NegativeSource (M := M) r R calls x V done N)
    (dom : Conforms p x) (sel : M.selected x c)
    {ε : Rat} (nn : 0 ≤ ε)
    (cover : ∀ m n, M.present x m → M.present x n →
       ε < prior r resolved m - prior r resolved n → done m n) :
    ∀ m, M.present x m → prior r resolved m ≤ prior r resolved c + ε := by
  intro m hm
  have v := veto_of_settled r R calls x V answers negative
  apply Classical.byContradiction
  intro no
  have hd := cover m c hm (dom c sel).1 (by grind only)
  have le := t19_partial r R calls x V ok a v dom sel m hm hd
  grind only

open ATI.PStarWindow

def cancelRows : List (Block Bool) :=
  [⟨1,some (fun a => if a then 3 else 1)⟩,
   ⟨2,some (fun a => if a then 2 else 1)⟩,
   ⟨3,some (fun a => if a then 1 else 2)⟩]

/-- A genuine frontier at 3. Cutting at 1 removes two strictly separating
    positive blocks, but not a single pairwise cumulative contrast changes. -/
theorem cancellation_witness :
    front (fun _ => True) 0 cancelRows = 3 ∧
    (∀ j ∈ cancelRows, separates (fun _ => True) j) ∧
    sumTo 1 false cancelRows < sumTo 1 true cancelRows ∧
    ∀ a b, sumTo 1 a cancelRows - sumTo 1 b cancelRows =
           sumTo 3 a cancelRows - sumTo 3 b cancelRows := by
  have diff : ∀ j ∈ cancelRows, separates (fun _ => True) j := by
    intro j hj
    refine ⟨true,false,trivial,trivial,?_⟩
    simp only [cancelRows,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> decide +kernel
  have up : front (fun _ => True) 0 cancelRows ≤ 3 := by
    apply (front_le _ _ _ _).mpr
    refine ⟨by decide,?_⟩
    intro j hj _
    simp only [cancelRows,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> decide
  have low : ¬ front (fun _ => True) 0 cancelRows ≤ 2 := by
    intro h
    let last : Block Bool := ⟨3,some (fun a => if a then 1 else 2)⟩
    have mem : last ∈ cancelRows := by simp [cancelRows,last]
    have bad : 3 ≤ 2 := ((front_le _ _ _ _).mp h).2 last mem (diff last mem)
    omega
  refine ⟨by omega,diff,by decide +kernel,?_⟩
  intro a b
  cases a <;> cases b <;> decide +kernel

#print axioms veto_of_settled
#print axioms no_output_gap
#print axioms resolution_bound
#print axioms cancellation_witness
end
end ATI.Reconstruction.HistoricalReversal.Process.T19Review
