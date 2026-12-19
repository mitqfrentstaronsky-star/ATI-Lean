import ConditionalT19
import ATI.Reconstruction.ATIPStarFixedContent

namespace ATI.Reconstruction.HistoricalReversal.Process.T19Review.Paper
open ForwardDefinition AdvanceDefinition NoTruncation NormativeDirection Coupling
open ProjectedSpan WindowProof PStarFixedContent FirstOrderPolicy
noncomputable section

variable {S G I P E B X A : Type}
variable (r : PreviewRound S E B X A) (R : RootReadout S G I P E)

def fixed (M : PurposeStructure.Model S A S)
    (pos : ∀ e, R.carrier.lt R.carrier.zero (R.weight e)) :
    FixedContent S A E Rat := ⟨M,R.carrier,R.weight,pos⟩

def slot (birth H : Nat) (e : Nat × E) : Prop := birth ≤ e.1 ∧ e.1 ≤ H

instance (birth H : Nat) : DecidablePred (slot (E := E) birth H) :=
  fun e => inferInstanceAs (Decidable (birth ≤ e.1 ∧ e.1 ≤ H))

def stamp {F : FixedContent S A E Rat} (d : Development G P F) :=
  d.events.events.map fun e => (d.K.eventPosition e,e)

variable {M : PurposeStructure.Model S A S}
variable {pos : ∀ e, R.carrier.lt R.carrier.zero (R.weight e)}
variable (dev : A → Chain E → Development G P (fixed R M pos))

def rows (m : A) :=
  (records r m).rows.map (fun z => (z.2,dev m z.1,stamp (dev m z.1)))

/-- A record-by-record interface at the level of event identities. No
    numerical values, choice, relative ranks or equal priors occur here. -/
def Matches (birth H : Nat) : Prop :=
  ∀ m, ∀ z ∈ (records r m).rows,
    (dev m z.1).generated = birth ∧
    (((stamp (dev m z.1)).filter (fun e => decide (slot birth H e))).map Prod.snd).Perm
      (seenList z.1 H)

def model (H : Nat) : OutcomeModel A where
  branches m := (records r m).rows.map (fun z => (z.2,windowM R H z.1))
  nonnegative m p q h := by
    obtain ⟨z,mem,e⟩ := List.mem_map.mp h
    have e' : z.2 = p := congrArg Prod.fst e
    rw [← e']
    exact (records r m).pos _ mem
  normalized m := by
    rw [List.map_map]
    exact (records r m).norm

variable {birth H : Nat}

theorem same_rule_chi (matchRows : Matches r R dev birth H) :
    T19Chain.SameRuleChi (model r R H) (chiRep (rows r R dev))
      (slot birth H) (fun z => R.weight z.2) := by
  intro m
  simp only [model,chiRep,rows,List.map_map]
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp_apply, fixed_chi_eq_one, decide_true,ite_true]
  have pe := (matchRows m z hz).2.map R.weight
  rw [List.map_map] at pe
  exact congrArg (fun w => (z.2,w)) pe.sum_eq.symm

theorem same_rule (matchRows : Matches r R dev birth H) :
    FullAmountChain.SameRule (model r R H) (plainRep (rows r R dev))
      (FullAmountChain.contentRule (slot birth H) (fun z => R.weight z.2)) :=
  sameRule_of_fixed (model r R H) (rows r R dev) (slot birth H) (fun z => R.weight z.2)
    (same_rule_chi r R dev matchRows)

theorem paper_prior (V : PureQEvaluator) {star : G} (h : PStarRound r R star birth H)
    (m : A) : qhat V (model r R H) m = prior r resolved m := by
  rw [fixed_prior r R h, qhat, pureQEvaluator_eq_expectation]
  unfold model mean Coupling.E T19Closure.avg T19Closure.weighted
  simp only [List.map_map]

variable [Fintype A] [DecidableEq A]

theorem paper_window (V : PureQEvaluator) {star : G} (h : PStarRound r R star birth H)
    (matchRows : Matches r R dev birth H) (m : A) :
    prior r resolved m =
      ((plainRep (rows r R dev) m).map (fun z => z.1 *
        FullAmountChain.contentRule (slot birth H) (fun e => R.weight e.2) z.2)).sum := by
  rw [← paper_prior r R V h m]
  exact fixed_qhat_eq_expected_window_M V (model r R H) (rows r R dev)
    (slot birth H) (fun z => R.weight z.2) (same_rule_chi r R dev matchRows) m

#print axioms same_rule_chi
#print axioms same_rule
#print axioms paper_prior
#print axioms paper_window
end
end ATI.Reconstruction.HistoricalReversal.Process.T19Review.Paper
