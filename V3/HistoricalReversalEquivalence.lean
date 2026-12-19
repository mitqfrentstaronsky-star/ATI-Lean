import V3.HistoricalReversalAdvanceDefinitions
import V3.ActionTransfer

/-! # Historical Reversal: first proof attempt

Only the new module is added. Separate the factual normative equivalence,
the construction of a forward norm by the existing physical reading, and
identification with the already adopted purpose's actual advance relation.
No actual history is replaced by a trial. No candidate remainder is assumed
nonnegative. No choice of a maximum is used in the equivalence proofs.
UNVERIFIED: new proof scripts have not been run through Lean.
-/
namespace ATI.Reconstruction.HistoricalReversal.EquivalenceAttempt
open ForwardDefinition AdvanceDefinition
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer
noncomputable section
variable {S G I P E B X Act Out : Type}

section Factual
variable (R : RootReadout S G I P E)

/-- Strict advancement of the physical factors on ONE factual history. -/
theorem factual_advance (a b : S) :
    historicalBetter R a b ↔ rootRemaining R a < rootRemaining R b := by
  unfold historicalBetter
  rw [← physical_representation R b a, ← physical_representation R a b]
  unfold Ostar
  grind only

/-- A finished history witnesses exhaustion of the joint content.
This does not say that a hypothetical continuation must occur. -/
theorem factual_finish : jointContent R (R.stage R.finish) := by
  apply (joint_zero R _).mpr
  rw [root_stage]
  exact factual_terminal (rootChain R)

/-- On the factual history, the joint content is precisely the condition
that no further strict advance of its physical normative factors remains. -/
theorem joint_iff_exhaustion (y : S) :
    jointContent R y ↔ ¬ ∃ z, historicalBetter R z y := by
  constructor
  · intro hy
    rintro ⟨z,hz⟩
    exact hz.2 (fun e _ => (joint_factors R y).mp hy e)
  · intro exhausted
    apply Classical.byContradiction
    intro missing
    apply exhausted
    refine ⟨R.stage R.finish, ?_, ?_⟩
    · intro e _
      exact (joint_factors R _).mp (factual_finish R) e
    · intro reverse
      apply missing
      apply (joint_factors R y).mpr
      intro e
      exact reverse e ((joint_factors R _).mp (factual_finish R) e)

/-- Normative RE is valid here: both claims range over the same S.
This is the factual component of O(U descends until zero), not a ranking
of distinct prospective means. -/
theorem ought_exhaustion :
    R.N.ought R.x (fun y => ¬ ∃ z, historicalBetter R z y) := by
  apply (Normative.ought_equivalent R.N R.x
    (fun y => rootRemaining R y = 0) _ ?_).mp (root_norm R)
  intro y
  exact (joint_zero R y).symm.trans (joint_iff_exhaustion R y)
end Factual

section Preview
variable (R : RootReadout S G I P E) (r : PreviewRound S E B X Act)

/-- Read the modeled physical changes directly, rather than defining them
by the prospective remainder. All branches belong to the representation. -/
def eventReport (m : Act) : Rat :=
  r.meter.v (eventRows (laws r.background r.kernel r.history m)
    r.start (r.start+r.length))

theorem eventReport_eq_gain (m : Act) :
    eventReport r m = gain r.meter r.background r.kernel r.history r.start r.length m := by
  unfold eventReport gain
  rw [estimate_due, estimate_mean]

/-- The common factual reference cancels. No maximum, no selected action,
no branchwise equality of full amounts is needed. -/
theorem physical_advance_iff (m n : Act) :
    eventReport r n < eventReport r m ↔
      forecastRemaining R r m < forecastRemaining R r n := by
  rw [eventReport_eq_gain r n, eventReport_eq_gain r m]
  unfold forecastRemaining balanceAt
  grind only

/-- Construct a canonical forward representation of the joint content from
its existing physical event reading. This is not an assertion about an
arbitrary independently supplied advance relation. -/
def eventV : ForwardNorm S Act where
  completion := jointContent R
  better := fun m n => eventReport r n < eventReport r m

/-- Constructive equivalence for the event-based V. -/
theorem constructed_equivalence : EquivalentOn r.represented (eventV R r) (descentV R r) := by
  refine ⟨fun y => joint_zero R y, ?_⟩
  intro m n _ _
  exact physical_advance_iff R r m n

/-- The two constructed expressions impose the same local advance constraint.
No commitment to actual issuance follows from local compliance alone. -/
theorem constructed_compliance (m : Act) :
    LocalCompliance (eventV R r) r.represented m ↔
    LocalCompliance (descentV R r) r.represented m := by
  constructor
  · rintro ⟨hm, no⟩
    refine ⟨hm, ?_⟩
    rintro ⟨n,hn,hbetter⟩
    exact no ⟨n,hn,(physical_advance_iff R r n m).mpr hbetter⟩
  · rintro ⟨hm,no⟩
    refine ⟨hm, ?_⟩
    rintro ⟨n,hn,hbetter⟩
    exact no ⟨n,hn,(physical_advance_iff R r n m).mp hbetter⟩

/-- A measured representation of a trial block can be tested using the
same block's own accounting identity. This is a semantic test of the
representation, NOT the claim that a hypothetical history exists.
If this test holds on its probability support, its reading is determined.
The test is NOT derived from independent adoption in this module. -/
theorem audited_report_iff (f : Chain E → Rat) (m n : Act)
    (hm : ActionTransfer.audited (laws r.background r.kernel r.history) f m r.start r.length)
    (hn : ActionTransfer.audited (laws r.background r.kernel r.history) f n r.start r.length) :
    ActionTransfer.report (laws r.background r.kernel r.history) r.meter f n <
    ActionTransfer.report (laws r.background r.kernel r.history) r.meter f m ↔
      forecastRemaining R r m < forecastRemaining R r n := by
  rw [ActionTransfer.identified r.start r.length _ _ f n hn,
      ActionTransfer.identified r.start r.length _ _ f m hm]
  have read (a : Act) : mean (laws r.background r.kernel r.history a)
      (fun C => due C r.start r.length) = eventReport r a := by
    unfold eventReport
    exact (estimate_due r.meter _ _ _).symm
  rw [read n, read m]
  exact physical_advance_iff R r m n
end Preview

section Adopted
variable {M : PurposeStructure.Model S Act Out}
variable (R : RootReadout S G I P E) (r : PreviewRound S E B X Act)
  (purposes : G → AdvancePurpose M) (actualRead : S → Out) (x : S) (star : G)

/-- Existing adoption suffices for the completion component. -/
theorem adopted_completion (h : AdoptedJoint R purposes actualRead x star) :
    Normative.Equivalent (SourceV (purposes star) actualRead x).completion
      (descentV R r).completion :=
  fun y => (h.2 y).trans (joint_zero R y)

/-- Exact reduction of the remaining proof obligation. This does not
introduce the right-hand side as a structure field or a global axiom. -/
theorem adopted_equivalence_iff (h : AdoptedJoint R purposes actualRead x star) :
    BoundEquivalenceGoal R r purposes actualRead x star ↔
      ∀ m n, M.present x m → M.present x n →
        ((purposes star).advances x m n ↔ eventReport r n < eventReport r m) := by
  constructor
  · intro eq m n hm hn
    exact (eq.2 m n hm hn).trans (physical_advance_iff R r m n).symm
  · intro direction
    refine ⟨adopted_completion R r purposes actualRead x star h, ?_⟩
    intro m n hm hn
    exact (direction m n hm hn).trans (physical_advance_iff R r m n)

/-- If the full equivalence is established, D7's already-defined advance
constraint gives the local conclusion. Does not identify compliance with
causal governance or guarantee execution success. -/
theorem excludes_after_equivalence
    (eq : BoundEquivalenceGoal R r purposes actualRead x star)
    (conforms : Conforms (purposes star) x) (m n : Act)
    (hm : M.present x m) (better : forecastRemaining R r m < forecastRemaining R r n) :
    ¬ M.selected x n := by
  intro selected
  have permitted := conforms n selected
  exact permitted.2.2 ⟨m, hm, (eq.2 m n hm permitted.1).mpr better⟩

/-- Diagnostic on the CURRENT interface only. Erasing advance does not
erase any actual events or change the physical model or original goal. -/
def eraseAdvance (p : AdvancePurpose M) : AdvancePurpose M where
  purpose := p.purpose
  advances := fun _ _ _ => False

def erased : G → AdvancePurpose M := fun p => eraseAdvance (purposes p)

theorem erased_adoption (h : AdoptedJoint R purposes actualRead x star) :
    AdoptedJoint R (erased purposes) actualRead x star := h

theorem erased_conforms (h : Conforms (purposes star) x) :
    Conforms (erased purposes star) x := by
  intro m selected
  have allowed := h m selected
  refine ⟨allowed.1, allowed.2.1, ?_⟩
  rintro ⟨n,_,bad⟩
  exact bad

/-- Existing adoption and local conformity cannot entail the proposed
full equivalence for ALL records of AdvancePurpose. This is an interface
counterexample, not a claim about a fully constituted ATI subject. -/
theorem erased_not_equivalent (m n : Act)
    (hm : M.present x m) (hn : M.present x n)
    (better : forecastRemaining R r m < forecastRemaining R r n) :
    ¬ BoundEquivalenceGoal R r (erased purposes) actualRead x star := by
  intro eq
  exact (eq.2 m n hm hn).mpr better

/-- A single witness combines the unchanged joint content, unchanged
necessary conditions/local conformity, and the failure of advance equivalence. -/
theorem interface_gap
    (adopt : AdoptedJoint R purposes actualRead x star)
    (conforms : Conforms (purposes star) x)
    (m n : Act) (hm : M.present x m) (hn : M.present x n)
    (better : forecastRemaining R r m < forecastRemaining R r n) :
    ∃ ps : G → AdvancePurpose M,
      AdoptedJoint R ps actualRead x star ∧ Conforms (ps star) x ∧
      ¬ BoundEquivalenceGoal R r ps actualRead x star :=
  ⟨erased purposes, erased_adoption R purposes actualRead x star adopt,
    erased_conforms purposes x star conforms,
    erased_not_equivalent R r purposes actualRead x star m n hm hn better⟩

end Adopted
end
end ATI.Reconstruction.HistoricalReversal.EquivalenceAttempt
