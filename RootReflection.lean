import PhysicalRound
namespace ATI.Reconstruction.HistoricalReversal.Process.T19Review
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge JournalBoundary FinalBattle SourceClosure
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (r : PreviewRound S E B X A) (R : RootReadout S G I P E)
  (calls : S → G → G → Prop) (x : S) (V : ATI.FourScore.Reader)

def amountTarget :=
  FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame R.context)
    R.carrier R.weight R.events

theorem joint_amount : Normative.Equivalent (jointContent R) (amountTarget R) := by
  intro y
  have e := FiniteClosureContent.all_achieved_iff_full_amount
    (HistoricalClosure.closureFrame R.context) R.carrier R.weight R.events R.positive y
  refine Iff.trans ?_ e
  constructor
  · intro h p
    exact (HistoricalClosure.selected_achievement_equivalent R.context p y).mp (h p.val p.property)
  · intro h p eligible
    exact (HistoricalClosure.selected_achievement_equivalent R.context ⟨p,eligible⟩ y).mpr
      (h ⟨p,eligible⟩)

variable {gs : G → AdvancePurpose M} {read : S → O} {star : G}

/-- The theory needs recognition, a completed step, and identification of the
    reflected content with both the measured closure and the actual goal.
    None of these hypotheses mentions the agent's ranking. -/
structure ReflectionInput (gs : G → AdvancePurpose M) (read : S → O) (star : G)
    (J : ContentReflection.Reflection S G) : Prop where
  content : Normative.Equivalent (J.targetContent star) (amountTarget R)
  own : Normative.Equivalent (Self.contentOf gs read x star) (J.targetContent star)
  recognized : J.recognizes R.x star
  completed : T19.CompletedIndependentReflection R.A (HistoricalClosure.achievementSpan R.context)
    R.stateAt R.horizon J R.x x

variable {J : ContentReflection.Reflection S G}

theorem reflected_adoption (h : ReflectionInput R x gs read star J) :
    AdoptedJoint R gs read x star ∧
    (∀ p, R.A.incompatible x star p → ¬ R.A.root x p) := by
  obtain ⟨_,root,excl⟩ := T19.t19_after_completed_independent_reflection
    R.A R.stateAt R.horizon R.context R.N R.rules R.x x R.highest R.roots R.nonempty
    R.complete R.carrier R.weight R.events R.positive J star h.content h.recognized h.completed
  exact ⟨⟨root,fun y => (h.own y).trans ((h.content y).trans (joint_amount R y).symm)⟩,excl⟩

/-- Optional route to the stronger interface. No distinct compatible root
    is ruled out by reflection alone. -/
theorem updated_of_exclusion (h : ReflectionInput R x gs read star J)
    (tok : Normative.Equivalent (J.targetContent star) (Self.tokenDone R star))
    (excl : ∀ p, R.A.root x p → p ≠ star → R.A.incompatible x star p) :
    Self.Updated R gs read x star := by
  obtain ⟨ad,off⟩ := reflected_adoption R x h
  refine ⟨ad,?_,fun y => (h.own y).trans (tok y)⟩
  exact fun p hp => Classical.byContradiction (fun ne => off p (excl p hp ne) hp)

/-- Keep compatible roots. Token level absorption, with an explicit date. -/
theorem reflected_joint (h : ReflectionInput R x gs read star J)
    (tok : Normative.Equivalent (J.targetContent star) (Self.tokenDone R star))
    (date : ∃ t, R.horizon t ∧ R.stateAt t = x) :
    AdoptedJoint R gs read x star ∧
    Normative.Equivalent (Self.afterContent R x (Self.tokenDone R)) (Self.tokenDone R star) ∧
    R.N.ought R.x (Self.tokenDone R star) := by
  have ad := (reflected_adoption R x h).1
  have s := Self.self_without_sole R gs read x star ad
    (fun y => (h.own y).trans (tok y)) date
  exact ⟨ad,s.2.1,s.2.2.2⟩

/-- Reflection cannot see the advance field, even when recognition and
    acquisition of independent authority have already taken place. -/
theorem reflection_survives_erasure (h : ReflectionInput R x gs read star J) :
    ReflectionInput R x (erased gs) read star J :=
  ⟨h.content,h.own,h.recognized,h.completed⟩

#print axioms joint_amount
#print axioms reflected_adoption
#print axioms updated_of_exclusion
#print axioms reflected_joint
#print axioms reflection_survives_erasure
end
end ATI.Reconstruction.HistoricalReversal.Process.T19Review
