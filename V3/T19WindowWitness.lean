import V3.T19LocalAuthority
namespace ATI.Reconstruction.HistoricalReversal.Process.WindowWitness
open ATI.PStarWindow
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open ZeroDecision ProjectedSpan
noncomputable section

open WindowProof NoTruncationTrace RootAuthority
/-! A nonconstant numerical purpose and a responsive rule. It agrees with
every one-case calibration. The model also computes the unaltered D10 mean.
Only the post-measurement step imposes a dispersion penalty. -/
inductive A | low | sure | risky
  deriving DecidableEq
open A

def casesOf (a : A) (z : Bool) : Chain Event :=
  match a with
  | low => Example.branch false false
  | sure => Example.branch true z
  | risky => Example.branch false z

def trial : PreviewRound Nat Event Unit Bool A where
  meter := Example.Arithmetic.meter
  background := point ()
  base := fun _ => 0
  kernel := fun _ _ => Example.coin
  history := fun m _ z => casesOf m z
  start := 0
  length := 1
  represented := fun _ => True

def pay (a : A) (z : Bool) : Rat :=
  match a with
  | low => 6
  | sure => 9
  | risky => if z then 15 else 6

def law (a : A) := push Example.coin (pay a)
def table (d : Law Rat) := Joint.table d id
def quantity (a : A) := weighted (table (law a))
def penalty (xs : Subdivision.Table) : Rat :=
  let mu := weighted xs
  weighted (xs.map fun z => (z.1, max (z.2-mu) (mu-z.2))) / 3
def price (xs : Subdivision.Table) : Rat := weighted xs - penalty xs
def v (a : A) := price (table (law a))

theorem certain (u : Rat) : price [(1,u)] = u := by
  change 1*u+0 - (1*max (u-(1*u+0)) (1*u+0-u)+0)/3 = u
  have h : u-(1*u+0) = 1*u+0-u := by grind
  rw [h]
  have e : 1*u+0-u = 0 := by grind
  rw [e, show max (0:Rat) 0 = 0 by decide +kernel]
  grind

theorem values :
    quantity low = 6 ∧ quantity sure = 9 ∧ quantity risky = 21/2 ∧
    v low = 6 ∧ v sure = 9 ∧ v risky = 9 := by decide +kernel

/-- The very same target is applied to the factual and projected observations.
    No amount from the known actual future figures in the target. -/
structure Obs where
  leftOver : Bool → Rat
  amounts : Law Rat

def fulfilled (o : Obs) := ∀ z, o.leftOver z = 0
def display (o : Obs) := table o.amounts
def predictionAt (a : A) : Obs := ⟨fun z => U (casesOf a z) 1,law a⟩
def actualAt (y : Nat) : Obs :=
  ⟨fun _ => rootRemaining Example.src y,point (rootAccumulated Example.src y)⟩

theorem actual_goal (y : Nat) : fulfilled (actualAt y) ↔ jointContent Example.src y := by
  rw [jointContent,joint_zero]
  exact ⟨fun h => h true,fun h _ => h⟩

theorem actual_token (y : Nat) : fulfilled (actualAt y) ↔ Self.tokenDone Example.src () y :=
  (actual_goal y).trans (((WholeWindow.update.adopted.2 y).symm).trans (WholeWindow.update.token y))

def agency : PurposeStructure.Model Nat A Obs where
  present := fun _ _ => True
  predicts := fun _ => predictionAt
  selected := fun _ c => Value.scan [risky,low] sure v = c
  selected_present := fun _ _ _ => trivial

def purpose : Value.Valued agency where
  purpose := {
    target := fulfilled
    condition := fun _ _ => True
    necessary := fun _ _ _ => True.intro
    directs := fun _ _ => True
    evaluation := fun _ _ _ => Iff.rfl
  }
  value := fun _ => v
def team : Unit → AdvancePurpose agency := fun _ => purpose.general

theorem causal : Value.GovernsWhile purpose (fun y => y = 0)
    (fun _ => Value.scan [risky,low] sure) :=
  Value.scan_governs purpose _ (fun _ => sure) (fun _ => [risky,low])
    (by intro y _ m; cases m <;> exact iff_of_true trivial (by simp))
    (fun _ _ => trivial) (fun _ _ _ => Iff.rfl)

theorem command : agency.selected 0 sure ∧
    Value.scan [risky,low] sure quantity = risky := by
  change Value.scan [risky,low] sure v = sure ∧ _
  decide +kernel

theorem raw (a : A) (z : Bool) : Q (casesOf a z) 0 = 0 ∧
    Q (casesOf a z) 1 = pay a z ∧ U (casesOf a z) 1 = 0 := by
  cases a
  · exact Example.single false false
  · exact Example.single true z
  · exact Example.single false z

theorem model_law : Subdivision.ModelLaw (M := agency) 0 trial display resolved := by
  intro a _
  have f : d10 trial resolved a = Joint.endRead trial := by
    funext C
    rw [d10_read,resolved_full]
  rw [f]
  have h : display (agency.predicts 0 a) =
      Joint.table (records trial a) (Joint.endRead trial) := by
    change table (law a) = _
    simp only [table,Joint.table,law,push,records,laws,trial,mix,mixRows,point,Example.coin,
      List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      id_eq,Joint.endRead, Nat.zero_add,Rat.one_mul,Rat.mul_one,(raw a true).2.1,(raw a false).2.1]
  rw [h]
  exact fun _ => rfl

theorem base (a : A) : mean (records trial a) (fun C => Q C trial.start) = 0 := by
  unfold records laws
  rw [tower]
  simp only [trial,pushE,pointE]
  change mean Example.coin (fun z => Q (casesOf a z) 0) = 0
  have e : (fun z => Q (casesOf a z) 0) = (fun _ => 0) := funext fun z => (raw a z).1
  rw [e,fixed]

theorem prediction (a : A) : prior trial resolved a = quantity a := by
  have h := trial.meter.invariant _ _ (model_law a trivial)
  rw [lmc,lmc] at h
  let T : Instruments trial := fun b => Indicator.standard (records trial b).rows
  rw [←prior_unique trial T resolved a,eval_eq]
  exact h.symm

theorem metering (a : A) : eventReport trial a = quantity a := by
  let T : Instruments trial := fun b => Indicator.standard (records trial b).rows
  have e := forward trial T a
  rw [prior_unique, prediction,base,Rat.zero_add] at e
  exact e.symm

theorem updated : Governance.Updated Example.src Check.noneCalled 0 () trial team actualAt := by
  have baseU : Self.Updated Example.src team actualAt 0 () :=
    ⟨⟨WholeWindow.update.adopted.1, actual_goal⟩,
      WholeWindow.update.sole,actual_token⟩
  refine ⟨baseU,fun _ => Iff.rfl,?_⟩
  intro a b _ _ d
  refine ⟨(),?_⟩
  apply (Permission.direction Example.src trial Example.open_cut a b).mpr _
    _ (at_root Example.src Check.noneCalled 0 trial baseU.adopted.1)
  rw [metering,metering]
  change v b < v a at d
  revert d
  cases a <;> cases b <;> decide +kernel

def block : Block A := ⟨1,some quantity⟩
def wnd : Window A := ⟨0,0,Nat.le_refl _,0,[block],by exact ⟨by decide,trivial⟩,[]⟩
def edge (a b : A) : Entry A := ⟨0,0,1,a,b,quantity a,quantity b,some true⟩
def log := [edge risky sure,edge sure low,edge risky low]

theorem front1 : wnd.b (agency.present 0) = 1 := by
  have s : separates (agency.present 0) block :=
    ⟨risky,sure,True.intro,True.intro,by decide +kernel⟩
  have ends : SameEnds wnd (agency.present 0) [1] := by
    intro k
    constructor
    · intro h
      have h' := List.mem_singleton.mp h
      subst k
      exact ⟨block,List.mem_cons_self,s,rfl⟩
    · rintro ⟨j,hj,_,rfl⟩
      have hj' : j = block := List.mem_singleton.mp hj
      subst j
      exact List.mem_cons_self
  rw [front_eq wnd (agency.present 0) ends]
  rfl

theorem bound : wnd.B (agency.present 0) = 1 := by
  unfold Window.B
  rw [front1]
  rfl

theorem measured : Measured (M := agency) 0 trial wnd := by
  refine ⟨⟨rfl,bound⟩,?_⟩
  intro m _
  rw [bound]
  change Metered (records trial m) m 1 0 [block]
  exact .step (j := block) (js := []) (by decide) (by decide) trial.meter quantity rfl
    (metering m).symm (.stop rfl (fun _ h => (List.not_mem_nil h).elim))

theorem replay (a b : A) : Replay 1 a b wnd.rows (quantity a) (quantity b) := by
  have e := ATI.PStarWindow.canonical 1 a b wnd.rows
  have q (m : A) : sumTo 1 m wnd.rows = quantity m := by cases m <;> decide +kernel
  rwa [q a,q b] at e

theorem audit : Audit wnd 1 log := by
  constructor
  · intro e h _
    simp only [log,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  · intro e h _
    simp only [log,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> exact replay _ _
  · intro e h _
    simp only [log,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel

theorem all_pairs (a b : A) (h : a ≠ b) : Compared log a b := by
  cases a <;> cases b <;> first
    | exact (h rfl).elim
    | exact ⟨edge risky sure,by simp [log],by decide,.inl ⟨rfl,rfl⟩⟩
    | exact ⟨edge risky sure,by simp [log],by decide,.inr ⟨rfl,rfl⟩⟩
    | exact ⟨edge sure low,by simp [log],by decide,.inl ⟨rfl,rfl⟩⟩
    | exact ⟨edge sure low,by simp [log],by decide,.inr ⟨rfl,rfl⟩⟩
    | exact ⟨edge risky low,by simp [log],by decide,.inl ⟨rfl,rfl⟩⟩
    | exact ⟨edge risky low,by simp [log],by decide,.inr ⟨rfl,rfl⟩⟩

theorem dates : ActualSpan.born Example.src onlyRoot = wnd.gen ∧
    ActualSpan.finish Example.src onlyRoot = wnd.tauR (agency.present 0) [] := by
  refine ⟨rfl,?_⟩
  unfold Window.tauR
  rw [bound]
  rfl

theorem no_effect : ¬ Effective ((team ()).advances 0) log := by
  intro h
  have e := h (edge risky sure) List.mem_cons_self rfl
  change v sure < v risky ∨ v risky < v sure at e
  revert e
  decide +kernel

theorem no_revision : ¬ WindowChoice.Revision Example.src 0 () trial team log := by
  intro h
  have seen : WindowChoice.seen (agency.present 0) log risky sure :=
    ⟨True.intro,True.intro,edge risky sure,List.mem_cons_self,rfl,.inl ⟨rfl,rfl,by decide +kernel⟩⟩
  have reject := Fidelity.no_reopen Example.src 0 trial (team ()) (WindowChoice.seen (agency.present 0) log)
    (WindowChoice.valid Example.src 0 trial wnd 1 log Example.open_cut (aligned 0 trial wnd measured)
      (Nat.le_of_eq front1) audit) h sure trivial ⟨risky,trivial,seen⟩
  exact ((causal 0 rfl).1 sure command.1).2.2 reject

theorem bad : prior trial resolved sure < prior trial resolved risky := by
  rw [prediction,prediction]
  decide +kernel

theorem fails_weak :
    Governance.Updated Example.src Check.noneCalled 0 () trial team actualAt ∧
    Value.GovernsWhile purpose (fun y => y = 0) (fun _ => Value.scan [risky,low] sure) ∧
    Subdivision.ModelLaw (M := agency) 0 trial display resolved ∧
    Measured (M := agency) 0 trial wnd ∧ Audit wnd 1 log ∧
    (∀ a b, a ≠ b → Compared log a b) ∧
    (∀ a, mean (records trial a) (fun C => Q C trial.start) = wnd.past) ∧
    (∀ a, purpose.purpose.target (agency.predicts 0 a)) ∧
    (∀ a z, U (casesOf a z) 1 = 0) ∧
    (∀ u, price [(1,u)] = u) ∧ v low < v sure ∧
    agency.selected 0 sure ∧
    ¬ GeneralChoice.Top (agency.present 0) (prior trial resolved) sure ∧
    ¬ Effective ((team ()).advances 0) log ∧
    ¬ WindowChoice.Revision Example.src 0 () trial team log := by
  refine ⟨updated,causal,model_law,measured,audit,all_pairs,base,fun a z => (raw a z).2.2,
    fun a z => (raw a z).2.2,
    certain,by decide +kernel,command.1,?_,no_effect,no_revision⟩
  intro top
  have h := top.2 risky trivial
  have e := bad
  grind only

/-- Splitting the two cases gives the exact place where D23 additivity
    fails. This is testable without comparing two alternatives. -/
theorem fails_local :
    price [(1/2,6),(1/2,15)] ≠ price [(1/2,6)] + price [(1/2,15)] ∧
    ¬ Subdivision.Check price 9 (table (law risky)) := by
  refine ⟨by decide +kernel,?_⟩
  intro h
  have e := Subdivision.value (by decide +kernel : (9:Rat) ≠ 0) (certain 9) h
  change v risky = quantity risky at e
  revert e
  decide +kernel

end
end ATI.Reconstruction.HistoricalReversal.Process.WindowWitness
