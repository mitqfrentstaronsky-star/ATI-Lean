/-!
  Discrete temporal facts for the P* frontier formalization.

  A block-universe fact has a fixed truth value.  Its occurrence as a state is
  restricted by an explicit temporal support.  This file does not identify
  propositions with instantaneous physical configurations.
-/
namespace ATI.Reconstruction.TemporalFact

structure Fact (Index : Type) where
  claim : Prop
  trueInBlock : claim
  support : Index → Prop

def StateAt {Index : Type} (f : Fact Index) (t : Index) : Prop :=
  f.claim ∧ f.support t

theorem stateAt_holds {Index : Type} (f : Fact Index) (t : Index)
    (hs : f.support t) : StateAt f t :=
  ⟨f.trueInBlock, hs⟩

theorem stateAt_implies_fact {Index : Type} (f : Fact Index) (t : Index)
    (h : StateAt f t) : f.claim := h.1

end ATI.Reconstruction.TemporalFact
