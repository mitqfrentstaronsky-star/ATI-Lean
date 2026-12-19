import V3.T19ZeroDecision

/-! 小例及公理检查入口。预期行为由下列定理写明。 -/
namespace ATI.PStarWindow.Examples
open ATI.Reconstruction.HistoricalReversal.Process.ZeroDecision

inductive Act where
  | directA | directB | compute
open Act

def everyone (_ : Act) : Prop := True
def near : Block Act :=
  ⟨1,some (fun m => match m with | compute => 1/2 | _ => 1)⟩
def far : Block Act :=
  ⟨400,some (fun m => match m with | compute => 6 | _ => 4)⟩
def trial : Window Act :=
  ⟨0,0,Nat.le_refl _,0,[near,far],by
    change 0 < 1 ∧ 1 < 400 ∧ True
    decide,[]⟩

theorem computation_matters :
    amount far directA = amount far directB ∧
    trial.q 1 compute - trial.q 1 directA = -(1/2 : Rat) ∧
    trial.q 400 compute - trial.q 400 directA = (3/2 : Rat) := by
  decide +kernel

theorem year_400 : trial.b everyone = 400 := by
  have upper : trial.b everyone ≤ 400 := by
    apply (front_le everyone 0 400 [near,far]).mpr
    refine ⟨by decide,?_⟩
    intro j hj _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> decide
  have lower : 400 ≤ trial.b everyone := by
    have mem : far ∈ trial.rows := List.mem_cons_of_mem _ List.mem_cons_self
    have s : separates everyone far :=
      ⟨compute,directA,trivial,trivial,by decide +kernel⟩
    exact forced_end (t := 0) mem s (Nat.le_refl _)
  exact Nat.le_antisymm upper lower

/-- 前沿看逐项支撑，两个区块的总和可恰好相消。 -/
def opposed : List (Block Bool) :=
  [⟨1,some (fun b => if b then 9 else 6)⟩,
   ⟨2,some (fun b => if b then 6 else 9)⟩]
theorem cancellation :
    sumTo 2 true opposed = sumTo 2 false opposed ∧
    sumTo 1 true opposed ≠ sumTo 1 false opposed := by
  decide +kernel

/-- 真实做过 9/6 数值比较，但把差异丢弃的下游关系。 -/
def sixNine : Window Bool :=
  ⟨0,0,Nat.le_refl _,0,[⟨1,some (fun b => if b then 9 else 6)⟩],
    by exact ⟨by decide,trivial⟩,[]⟩
def receipt : Entry Bool := ⟨0,0,1,true,false,9,6,some true⟩
def clipped (a b : Bool) :=
  min (sixNine.q 1 b) 6 < min (sixNine.q 1 a) 6

theorem receipt_ok : Audit sixNine 1 [receipt] := by
  constructor
  · intro e he _
    have h : e = receipt := List.mem_singleton.mp he
    subst e
    exact ⟨rfl,rfl,rfl⟩
  · intro e he _
    have h : e = receipt := List.mem_singleton.mp he
    subst e
    have replayRun := canonical 1 true false sixNine.rows
    have a : sumTo 1 true sixNine.rows = receipt.left := by decide +kernel
    have b : sumTo 1 false sixNine.rows = receipt.right := by decide +kernel
    rw [a,b] at replayRun
    exact replayRun
  · intro e he _
    have h : e = receipt := List.mem_singleton.mp he
    subst e
    decide +kernel

theorem using_vs_dropping :
    Compared [receipt] true false ∧
    Effective (generated [receipt]) [receipt] ∧
    ¬ Effective clipped [receipt] := by
  refine ⟨⟨receipt,List.mem_cons_self,by decide,.inl ⟨rfl,rfl⟩⟩,
    generated_effective receipt_ok,?_⟩
  intro bad
  have e := bad receipt List.mem_cons_self rfl
  have no : ¬ (clipped receipt.a receipt.b ∨ clipped receipt.b receipt.a) := by
    unfold clipped
    decide +kernel
  exact no e

#print axioms ATI.PStarWindow.minimal
#print axioms ATI.PStarWindow.too_short
#print axioms ATI.PStarWindow.Window.at_terminal
#print axioms ATI.PStarWindow.omitted_of_tie
#print axioms ATI.PStarWindow.no_false_tie
#print axioms effective_iff
#print axioms strict_on_record
#print axioms full_order
#print axioms issued
#print axioms using_vs_dropping
end ATI.PStarWindow.Examples
