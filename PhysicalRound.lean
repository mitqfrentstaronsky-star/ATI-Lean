import SourceClosure
namespace ATI.Reconstruction.HistoricalReversal.Process.T19Review
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge JournalBoundary FinalBattle SourceClosure
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (r : PreviewRound S E B X A) (R : RootReadout S G I P E)
  (calls : S → G → G → Prop) (x : S) (V : ATI.FourScore.Reader)


def seenList (C : Chain E) (k : Nat) : List E := C.events.filter (C.present k)

theorem count_list (w : E → Rat) (p : E → Bool) (es : List E) :
    accumulated w p es = ((es.filter p).map w).sum := by
  induction es with
  | nil => rfl
  | cons e es h =>
    cases he : p e <;> simp [accumulated,he,h,List.sum_cons,Rat.zero_add]

/-- The first cut with a possible counted event is birth. The decision cut
    r.start can be later. Future events beyond H need not have common weights.
    The horizon variable is supplied by the separate frontier construction. -/
structure PStarRound (star : G) (birth H : Nat) : Prop where
  generated : R.context.position (R.stage birth) = R.context.generated star
  active : birth ≤ r.start
  endpoint : r.start + r.length = H
  noEarlier : ∀ m b z k, k < birth → seenList (r.history m b z) k = []
  units : ∀ m b z e, e ∈ seenList (r.history m b z) H →
    (r.history m b z).weight e = R.weight e

variable {star : G} {birth H : Nat}
theorem physical_sum (h : PStarRound r R star birth H)
    (m : A) (b : B) (z : X) (k : Nat) (hk : k ≤ H) :
    Q (r.history m b z) k = ((seenList (r.history m b z) k).map R.weight).sum := by
  rw [Q,count_list]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨inList,yes⟩ := List.mem_filter.mp he
  exact h.units m b z e (List.mem_filter.mpr
    ⟨inList,(r.history m b z).advance k H hk e inList yes⟩)

private theorem perm_sum {l k : List Rat} (h : l.Perm k) : l.sum = k.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; grind only
  | trans _ _ i j => exact i.trans j

/-- History agreement is equality of the past event records up to permutation.
    No common enumeration of later events or equality of amounts is assumed. -/
theorem homogeneous_at (h : PStarRound r R star birth H)
    (m : A) (b : B) (z : X) (k : Nat) (hk : k ≤ H) (y : S)
    (hist : (seenList (r.history m b z) k).Perm
      (R.events.events.filter
        (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) y))) :
    Q (r.history m b z) k = rootAccumulated R y := by
  rw [physical_sum r R h m b z k hk,rootAccumulated,count_list]
  exact perm_sum (hist.map R.weight)

theorem homogeneous (h : PStarRound r R star birth H)
    (m : A) (b : B) (z : X) (k : Nat) (hk : k ≤ H)
    (hist : (seenList (r.history m b z) k).Perm (seenList (rootChain R) k)) :
    Q (r.history m b z) k = rootAccumulated R (R.stage k) :=
  homogeneous_at r R h m b z k hk (R.stage k) hist

def BaseRecords : Prop :=
  ∀ m b z, (seenList (r.history m b z) r.start).Perm
    (R.events.events.filter
      (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) (r.base b)))

theorem physical_prefix (h : PStarRound r R star birth H) (base : BaseRecords r R)
    (menu : A → Prop) : Prefix r menu (Joint.past R r) := by
  have eq (m b z) := homogeneous_at r R h m b z r.start
    (by rw [← h.endpoint]; omega) (r.base b) (base m b z)
  intro m _
  unfold Joint.past Joint.startLaw
  rw [pushE]
  exact initial_mean r.background r.kernel r.history (fun b => rootAccumulated R (r.base b))
    r.start eq m

/-- A common window operator for every action. The actual event lists may vary. -/
def windowM (R : RootReadout S G I P E) (H : Nat) (C : Chain E) :=
  ((seenList C H).map R.weight).sum

theorem fixed_prior (h : PStarRound r R star birth H) (m : A) :
    prior r resolved m = mean (records r m) (windowM R H) := by
  rw [total_amount,Joint.total,estimate_mean]
  unfold records laws Joint.endRead
  rw [tower,tower]
  apply congrArg (mean r.background)
  funext b
  rw [pushE,pushE]
  apply congrArg (mean (r.kernel b m))
  funext z
  rw [h.endpoint]
  exact physical_sum r R h m b z H (Nat.le_refl _)

#print axioms count_list
#print axioms physical_sum
#print axioms homogeneous_at
#print axioms homogeneous
#print axioms physical_prefix
#print axioms fixed_prior
end
end ATI.Reconstruction.HistoricalReversal.Process.T19Review
