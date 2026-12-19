import V3.T19Process

/-!
Full remaining window. The command is a variable in the joint expression.
Pure queries may use different presentations of the one full-amount law.
Only the governed process is identified with the full amount.
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.Joint
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer
noncomputable section
variable {S G I P E B X Act Out Y : Type}
variable (R : RootReadout S G I P E) (r : PreviewRound S E B X Act)

def table (d : Law Y) (f : Y → Rat) : T19Closure.Rows :=
  d.rows.map fun z => (z.2,f z.1)

def sameLaw (a b : T19Closure.Rows) := ∀ v, massAt a v = massAt b v

def startLaw := push r.background r.base
def endRead := fun C : Chain E => Q C (r.start+r.length)
def total (m : Act) := estimate r.meter (endRead r) (records r m)
def past := mean (startLaw r) (rootAccumulated R)
def full := estimate r.meter (fun y => rootRemaining R y + rootAccumulated R y) (startLaw r)

theorem full_split :
    estimate r.meter (rootRemaining R) (startLaw r) = full R r - past R r := by
  unfold full past
  rw [estimate_mean,estimate_mean]
  have h (y : S) : rootRemaining R y =
      (rootRemaining R y + rootAccumulated R y) - rootAccumulated R y := by grind only
  have e : (rootRemaining R) =
      (fun y => (rootRemaining R y + rootAccumulated R y) - rootAccumulated R y) := funext h
  conv => lhs; rw [e]
  exact avg_sub (startLaw r).rows Prod.snd
    (fun z => rootRemaining R z.1 + rootAccumulated R z.1)
    (fun z => rootAccumulated R z.1)

theorem total_split (m : Act)
    (prefixMean : mean (records r m) (fun C => Q C r.start) = past R r) :
    total r m = past R r + eventReport r m := by
  have h := meter_reads_gain r.meter (records r m) (Nat.le_add_right r.start r.length)
  rw [prefixMean] at h
  unfold total
  rw [estimate_mean]
  change mean (records r m) (fun C => Q C (r.start + r.length)) = past R r +
    r.meter.v (eventRows (records r m) r.start (r.start + r.length))
  grind only

/-- No L-MC is needed for this query invariance. The law of the full
amount, unlike the command's own output law, is held fixed as a source. -/
theorem query (a : Act → T19Closure.Rows)
    (neutral : ∀ m, sameLaw (a m)
      (table (startLaw r) (fun y => rootRemaining R y + rootAccumulated R y)))
    (m : Act) : r.meter.v (a m) = full R r :=
  r.meter.invariant _ _ (neutral m)

variable {M : PurposeStructure.Model S Act Out}

/-- No law alignment with unselected actions, nor a pointwise upper bound.
The two law hypotheses are explicit source/coverage requirements. -/
theorem result (goals : G → AdvancePurpose M) (read : S → Out) (x : S) (star : G)
    (op : OpenCut R) (ad : AdoptedJoint R goals read x star)
    (one : OneQuestion R r (M.present x) ((goals star).advances x))
    (dom : Conforms (goals star) x) (c : Act) (sel : M.selected x c)
    (common : ∀ m, M.present x m →
      mean (records r m) (fun C => Q C r.start) = past R r)
    (a : Act → T19Closure.Rows)
    (neutral : ∀ m, sameLaw (a m)
      (table (startLaw r) (fun y => rootRemaining R y + rootAccumulated R y)))
    (coverage : sameLaw (a c) (table (records r c) (endRead r))) :
    BoundEquivalenceGoal R r goals read x star ∧
    (∀ m, r.meter.v (a m) = total r c) ∧
    forecastRemaining R r c = 0 ∧ GeneralChoice.Top (M.present x) (total r) c ∧
    ∀ m, M.present x m →
      forecastRemaining R r m = r.meter.v (a m) - total r m ∧
      0 ≤ forecastRemaining R r m := by
  have link : full R r = total r c :=
    (query R r a neutral c).symm.trans (r.meter.invariant _ _ coverage)
  obtain ⟨eq,hz,top,all⟩ := joint_solution R r goals read x star op ad one dom c sel
    (past R r) (full R r) (total r) (fun m hm => total_split R r m (common m hm))
    (full_split R r) link
  refine ⟨eq,fun m => (query R r a neutral m).trans link,hz,top,?_⟩
  intro m hm
  rw [query R r a neutral m,(all m hm).1]
  exact ⟨rfl,(all m hm).2⟩
end
end ATI.Reconstruction.HistoricalReversal.Process.Joint
