import ATI.Reconstruction.DirectionCore
namespace ATI.Reconstruction.NoTruncation
open NormativeDirection T19Closure
open Classical
noncomputable section

section Source
variable {State Goal Index Point Event : Type}

/-- All normative/source conditions are the existing T19 conditions. The
completed endpoint is a factual observation, not a consequence of O. -/
structure RootReadout (State Goal Index Point Event : Type) where
  A : Facts.Frame State Goal Index Point
  stateAt : Index → State
  horizon : Index → Prop
  context : HistoricalClosure.Context A stateAt horizon Event
  N : Normative.Layer State
  rules : T19.SourceRules A N (HistoricalClosure.achievementSpan context) stateAt horizon
  x : State
  highest : D16.RootPossibilityNorm A N x
  roots : List (HistoricalClosure.Selected A stateAt horizon)
  nonempty : roots ≠ []
  complete : ∀ r, r ∈ roots
  carrier : Magnitude.Carrier Rat
  weight : Event → Rat
  events : PaperI.FiniteMeasure.Enumeration
    (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame context))
  positive : ∀ e, FiniteClosureContent.UniverseWindow
    (HistoricalClosure.closureFrame context) e → carrier.lt carrier.zero (weight e)
  numericalPositive : ∀ e ∈ events.events, 0 < weight e
  stage : Nat → State
  finish : Nat
  advance : ∀ i j, i ≤ j → context.timeline.le (context.position (stage i)) (context.position (stage j))
  completed : FiniteClosureContent.AllAchieved (HistoricalClosure.closureFrame context) (stage finish)

variable (R : RootReadout State Goal Index Point Event)

def rootChain : Chain Event :=
  fromFrame (HistoricalClosure.closureFrame R.context) R.events R.weight R.stage R.finish
    R.numericalPositive R.advance R.completed

def rootRemaining (y : State) : Rat := remaining R.weight
  (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) y) R.events.events

/-- The source norm, read at the very same actual event enumeration. -/
theorem root_norm : R.N.ought R.x (fun y => rootRemaining R y = 0) :=
  source_remaining_zero R.A R.N R.stateAt R.horizon R.context R.rules R.x R.highest
    R.roots R.nonempty R.complete R.carrier R.weight R.events R.positive R.numericalPositive

/-- Equivalent description from the current origin, with no read of F. -/
def rootProgress (y : State) : Rat := rootRemaining R (R.stage 0) - rootRemaining R y

theorem root_progress_norm : R.N.ought R.x
    (fun y => rootProgress R y = rootRemaining R (R.stage 0)) := by
  have eq : Normative.Equivalent (fun y => rootRemaining R y = 0)
      (fun y => rootProgress R y = rootRemaining R (R.stage 0)) := by
    intro y
    unfold rootProgress
    grind only
  exact (Normative.ought_equivalent R.N R.x _ _ eq).mp (root_norm R)

theorem root_stage (i : Nat) : rootRemaining R (R.stage i) = U (rootChain R) i :=
  (frame_readout (HistoricalClosure.closureFrame R.context) R.events R.weight R.stage R.finish
    R.numericalPositive R.advance R.completed i).symm

/-- A coordinate for the derived normative content, computed from the actual
sequence. Both readings concern exactly the same occurrence list. -/
theorem root_progress_readout (i : Nat) :
    rootProgress R (R.stage i) = Q (rootChain R) i - Q (rootChain R) 0 := by
  unfold rootProgress
  rw [root_stage R 0,root_stage R i]
  exact (factual_direction (rootChain R) (Nat.zero_le i)).1.symm

/-- Original normative proposition and its forward/reverse coordinate agree. -/
theorem root_direction :
    R.N.ought R.x (fun y => rootProgress R y = rootRemaining R (R.stage 0)) ∧
    (∀ i j, i ≤ j → rootProgress R (R.stage j) - rootProgress R (R.stage i) =
      U (rootChain R) i - U (rootChain R) j ∧
      0 ≤ rootProgress R (R.stage j) - rootProgress R (R.stage i)) := by
  refine ⟨root_progress_norm R,?_⟩
  intro i j hij
  rw [root_progress_readout R j,root_progress_readout R i]
  have h := factual_direction (rootChain R) hij
  grind only

def rootAccumulated (y : State) : Rat := accumulated R.weight
  (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) y) R.events.events

/-- Same finite list, two cuts. This identity does not introduce a full-amount
scalar, and does not require the two cuts to be comparable. -/
theorem partition_balance {E : Type} (w : E → Rat) (p q : E → Bool) (es : List E) :
    accumulated w q es - accumulated w p es = remaining w p es - remaining w q es := by
  induction es with
  | nil => simp [accumulated,remaining] <;> grind only
  | cons e es ih =>
    cases hp : p e <;> cases hq : q e <;>
      simp [accumulated,remaining,hp,hq] <;> grind only

end Source
section MeterUniqueness
/-- L-MC excludes any altered numerical reading of the same input table. -/
theorem same_quantity_same_estimate (V W : Meter) (xs : Rows) : V.v xs = W.v xs := by
  rw [lmc,lmc]

/-- A scalar clipping transformation is not a calibrated estimator unless it
is the identity. This is a theorem of the EXISTING Meter fields. -/
theorem no_scalar_cut (V W : Meter) (cut : Rat → Rat)
    (isCut : ∀ xs : Rows, W.v xs = cut (V.v xs)) (q : Rat) : cut q = q := by
  have h := isCut [(1,q)]
  rw [W.certain,V.certain] at h
  exact h.symm

/-- Even an action-dependent transformation cannot erase an actual strict
estimate difference while both readers estimate the same respective rows. -/
theorem no_pair_cut (V W : Meter) (xs ys : Rows)
    (h : V.v xs < V.v ys) : W.v xs < W.v ys := by
  rw [← same_quantity_same_estimate V W xs, ← same_quantity_same_estimate V W ys]
  exact h
end MeterUniqueness
end
end ATI.Reconstruction.NoTruncation
