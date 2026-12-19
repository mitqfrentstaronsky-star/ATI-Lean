import V3.T19Realization
import V3.PurposeObject

namespace ATI.Reconstruction.HistoricalReversal.Process.FourAudit
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity Realization ATI.PurposeObject
noncomputable section
variable {S G I P E Act Out Z : Type} (R : RootReadout S G I P E)

/- A proposed complete description is determined by the original factors
   and can answer every constitutive test. No real-valued input or
   forecast, and no preference or selection axiom, occurs here. -/
structure CompleteCode (Y : S → Z) : Prop where
  internal : ∃ h : Status R → Z, ∀ a, Y a = h (status R a)
  retains : ∀ C, PartTest R C → ∃ g : Z → Prop, ∀ a, C (status R a) ↔ g (Y a)

theorem code_iff (Y : S → Z) (ok : CompleteCode R Y) (a b : S) :
    Y a = Y b ↔ rootAccumulated R a = rootAccumulated R b := by
  constructor
  · intro e
    apply (profile_iff R a b).mp
    intro C hc
    obtain ⟨g,h⟩ := ok.retains C hc
    rw [h a,h b,e]
  · intro e
    obtain ⟨h,f⟩ := ok.internal
    rw [f a,f b,(same R a b).mpr e]

/- No hypothesis that Y is a number, or that its numerical decoder
   already exists. Values off the attained range have no significance. -/
def dec (Y : S → Z) (z : Z) : Rat := by
  classical
  exact if h : ∃ a, Y a = z then rootAccumulated R (Classical.choose h) else 0

theorem joint_audit {M : PurposeStructure.Model S Act Out}
    (goals : G → AdvancePurpose M) (read : S → Out) (x : S) (star : G)
    (u : Updated R goals read x star)
    (covered : ∃ t, R.horizon t ∧ R.stateAt t = x)
    (Y : S → Z) (ok : CompleteCode R Y)
    (later : S → Prop) (stable : ∀ w, tokenDone R star w ↔ later w) :
    R.N.ought R.x (tokenDone R star) ∧
    (∀ C, PartTest R C →
      R.N.ought R.x (fun w => tokenDone R star w ∧ C (status R w))) ∧
    (∀ a b, Y a = Y b ↔ rootAccumulated R a = rootAccumulated R b) ∧
    (∀ a b, (covers R b a ∧ ¬ covers R a b) ↔
      dec R Y (Y a) < dec R Y (Y b)) ∧
    (∀ a b, Normative.Equivalent (tokenDone R star)
      (insert R a b (dec R Y (Y b) - dec R Y (Y a)))) ∧
    (∀ a b, dec R Y (Y b) - dec R Y (Y a) =
      -(rootRemaining R b - rootRemaining R a)) ∧
    (∀ (J : Status R → Status R → Prop) (a b : S),
      J (status R a) (status R b) ↔ byAmount R J (dec R Y (Y a)) (dec R Y (Y b))) ∧
    (∀ a b z, (∀ w, later w → insert R a b z w) ↔
      z = dec R Y (Y b) - dec R Y (Y a)) := by
  have src := self_realization R goals read x star u.adopted u.token covered
  have val (a : S) : dec R Y (Y a) = rootAccumulated R a := by
    have ex : ∃ b, Y b = Y a := ⟨a,rfl⟩
    unfold dec
    rw [dite_eq_left ex]
    exact (code_iff R Y ok _ _).mp (Classical.choose_spec ex)
  have eq (w : S) : tokenDone R star w ↔ jointContent R w :=
    (u.token w).symm.trans (u.adopted.2 w)
  refine ⟨src.1,fun C hc => (src.2.2.1 C hc).2,code_iff R Y ok,?_,?_,?_,?_,?_⟩
  · intro a b
    rw [val,val]
    exact src.2.2.2 b a
  · intro a b w
    rw [val,val,eq]
    exact source_value R a b w
  · intro a b
    rw [val,val,balance]
    grind only
  · intro J a b
    rw [val,val,factorization R J a b]
  · intro a b z
    rw [val,val]
    let N : Bool → S → Prop := fun s => if s then later else tokenDone R star
    let test : (S × S) → Rat → S → Prop := fun p v => insert R p.1 p.2 v
    have transfer := (preserve N test false true stable).1 (a,b) z
    constructor
    · intro hz
      have old := transfer.mpr hz
      have done := factual_finish R
      exact (compatible_iff R a b z).mp ⟨_,done,old _ ((eq _).mpr done)⟩
    · intro hz
      apply transfer.mp
      intro w hw
      exact (identity_RE R a b z).mpr hz w |>.mp ((eq w).mp hw)

#print axioms joint_audit
end
end ATI.Reconstruction.HistoricalReversal.Process.FourAudit
