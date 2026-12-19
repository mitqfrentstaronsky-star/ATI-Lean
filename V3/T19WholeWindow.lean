import V3.FourWitness

/- A test of the existing interfaces. Every predicate below reads just
   the total at the same endpoint. No test of an intermediate cut or
   of membership of a particular physical event is used in the choice. -/
namespace ATI.Reconstruction.HistoricalReversal.Process.WholeWindow
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity Realization NoTruncationTrace
noncomputable section

def tailMass (d : Law Rat) (t : Rat) :=
  mean d (fun x => if t ≤ x then (1 : Rat) else 0)
def ahead (d f : Law Rat) :=
  mean f id < mean d id ∧ ∀ t, tailMass f t ≤ tailMass d t

theorem at_certainty (a b : Rat) : ahead (point a) (point b) ↔ b < a := by
  simp only [ahead,tailMass,pointE,id_eq]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro t
  split <;> split <;> grind

theorem at_cuts {S G I P E : Type} (R : RootReadout S G I P E) (a b : S) :
    ahead (point (rootAccumulated R a)) (point (rootAccumulated R b)) ↔
      historicalBetter R a b := by
  rw [at_certainty,factual_judge,progress_iff]

local notation "R0" => Example.src
local notation "round0" => Example.preview
def forecastLaw (m : Bool) := push Example.coin (Example.full m)
theorem law_mean (m : Bool) : mean (forecastLaw m) id = Example.q m := by
  cases m <;> decide +kernel

theorem terminal_law (W : Meter) (m : Bool) (f : Rat → Rat) :
    mean (records (round0 W) m) (fun C => f (Joint.endRead (round0 W) C)) =
      mean (forecastLaw m) f := by
  unfold records laws forecastLaw
  rw [tower,pushE]
  simp only [Example.preview, Joint.endRead,pointE,pushE]
  change mean Example.coin (fun z => f (Q (Example.branch m z) 1)) = _
  have e : (fun z => Q (Example.branch m z) 1) = Example.full m :=
    funext fun z => (Example.single m z).2.1
  exact congrArg (fun g => mean Example.coin (fun z => f (g z))) e

theorem crossing : ¬ ahead (forecastLaw false) (forecastLaw true) ∧
    ¬ ahead (forecastLaw true) (forecastLaw false) := by
  constructor
  · intro h
    have k := h.2 9
    revert k
    decide +kernel
  · intro h
    have k := h.1
    rw [law_mean,law_mean] at k
    revert k
    decide +kernel

/- A fixed tie-break selects true unless false strictly advances it. -/
def pick := @ite Bool (ahead (forecastLaw false) (forecastLaw true))
  (Classical.propDecidable _) false true
theorem picked : pick = true := ite_eq_right crossing.1

def agency : PurposeStructure.Model Nat Bool (Law Rat) where
  present := fun _ _ => True
  predicts := fun _ => forecastLaw
  selected := fun _ m => m = pick
  selected_present := fun _ _ _ => True.intro
def readCut (y : Nat) := point (rootAccumulated R0 y)
def purpose : AdvancePurpose agency where
  purpose := {
    target := fun d => mean d id = rootAccumulated R0 (Example.src.stage Example.src.finish)
    condition := fun _ _ => True
    necessary := fun _ _ _ => True.intro
    directs := fun _ _ => True
    evaluation := fun _ _ _ => Iff.rfl
  }
  advances := fun x m n => ahead (agency.predicts x m) (agency.predicts x n)
def family : Unit → AdvancePurpose agency := fun _ => purpose
theorem update : Updated R0 family readCut 0 () := by
  have j : Normative.Equivalent (contentOf family readCut 0 ()) (jointContent R0) := by
    intro y
    change mean (point (rootAccumulated R0 y)) id = _ ↔ _
    rw [pointE,id_eq]
    exact (Identity.full R0 y).symm
  refine ⟨⟨rfl,j⟩,fun p _ => by cases p; rfl,?_⟩
  intro y
  rw [j]
  constructor
  · intro h
    obtain ⟨t,_,seen,hit⟩ := h () eligible
    exact ⟨t,Nat.zero_le _,seen,hit⟩
  · rintro ⟨t,_,seen,hit⟩
    intro p hp
    cases p
    change t ≤ y at seen
    change min t 1 = 1 at hit
    exact ⟨1,⟨hp,Nat.zero_le _,Nat.le_refl 1⟩,show 1 ≤ y by omega,rfl⟩

theorem conforms : Conforms purpose 0 := by
  intro c hc
  have e := (show c = pick from hc).trans picked
  clear hc
  subst c
  refine ⟨True.intro,True.intro,?_⟩
  rintro ⟨m,_,h⟩
  change ahead (forecastLaw m) (forecastLaw true) at h
  cases m
  · exact crossing.1 h
  · have k := h.1
    grind only

theorem gap (W : Meter) :
    OpenCut R0 ∧ Updated R0 family readCut 0 () ∧
    Example.src.N.ought Example.src.x (tokenDone R0 ()) ∧
    FourAudit.CompleteCode R0 (status R0) ∧ SameO R0 (rootAccumulated R0) ∧
    (∀ a b, ahead (readCut a) (readCut b) ↔ historicalBetter R0 a b) ∧
    Conforms (family ()) 0 ∧ agency.selected 0 true ∧
    (∀ m z, U (Example.branch m z) 1 = 0) ∧
    (∀ m, mean (records (round0 W) m) (fun C => Q C (round0 W).start) =
      Joint.past R0 (round0 W)) ∧
    (∀ m, Joint.sameLaw (Example.queryRows W m)
      (Joint.table (Joint.startLaw (round0 W))
        (fun y => rootRemaining R0 y + rootAccumulated R0 y))) ∧
    Joint.sameLaw (Example.queryRows W true)
      (Joint.table (records (round0 W) true) (Joint.endRead (round0 W))) ∧
    ¬ GeneralChoice.Top (agency.present 0) (Joint.total (round0 W)) true ∧
    ¬ BoundEquivalenceGoal R0 (round0 W) family readCut 0 () := by
  have a := self_application R0 family readCut 0 () update
  refine ⟨Example.open_cut,update,a.2.2.2.1,
    ⟨⟨id,fun _ => rfl⟩,fun C _ => ⟨C,fun _ => Iff.rfl⟩⟩,
    fun i j => source_value R0 i j,at_cuts R0,conforms,picked.symm,
    fun m z => (Example.single m z).2.2,Example.common W,fun _ _ => rfl,
    Example.aligned W,?_,?_⟩
  · intro top
    have k := top.2 false True.intro
    rw [Joint.total_split R0 _ false (Example.common W false),
      Joint.total_split R0 _ true (Example.common W true),Example.measured,Example.measured] at k
    have h : Example.q true < Example.q false := by decide +kernel
    grind only
  · intro eq
    apply crossing.1
    apply ((adopted_equivalence_iff R0 (round0 W) family readCut 0 () update.adopted).mp eq
      false true True.intro True.intro).mpr
    rw [Example.measured,Example.measured]
    decide +kernel

#print axioms gap
#print axioms terminal_law
end
end ATI.Reconstruction.HistoricalReversal.Process.WholeWindow
