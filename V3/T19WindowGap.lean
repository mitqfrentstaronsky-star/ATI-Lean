import V3.T19WindowChoice
import V3.T19WholeWindow

/-!
同步反例。把旧 WholeWindow 的投射、评价和发令放回新的记录模型。
追加一个确实使用均值判断再作额外检验的两项程序。证明在此输入上的输出相符，
不由一致的记录反推原主体在事实中调用过这段程序。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.WindowGap
open ATI.PStarWindow ATI.WindowOnly
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer ZeroDecision ProjectedSpan WindowChoice
open NoTruncationTrace WholeWindow RootAuthority
noncomputable section

def row : Block Bool := ⟨1,some Example.q⟩
def w : Window Bool :=
  ⟨0,0,Nat.le_refl _,0,[row],by exact ⟨by decide,trivial⟩,[]⟩
def receipt : Entry Bool := ⟨0,0,1,false,true,21/2,9,some true⟩
def log : List (Entry Bool) := [receipt]

theorem cut : w.b (agency.present 0) = 1 := by
  have s : separates (agency.present 0) row :=
    ⟨false,true,True.intro,True.intro,by decide +kernel⟩
  have ends : SameEnds w (agency.present 0) [1] := by
    intro k
    constructor
    · intro h
      have h' := List.mem_singleton.mp h
      subst k
      exact ⟨row,List.mem_cons_self,s,rfl⟩
    · rintro ⟨j,hj,_,rfl⟩
      have hj' : j = row := List.mem_singleton.mp hj
      subst j
      exact List.mem_cons_self
  rw [front_eq w (agency.present 0) ends]
  rfl

theorem bound : w.B (agency.present 0) = 1 := by
  unfold Window.B
  rw [cut]
  rfl

theorem dates :
    History 0 [1] 1 ∧
    ActualSpan.born Example.src onlyRoot = w.gen ∧
    ActualSpan.finish Example.src onlyRoot = w.tauR (agency.present 0) [] := by
  refine ⟨.push .initial (by rw [update_iff]; decide),rfl,?_⟩
  unfold Window.tauR
  rw [bound]
  rfl

theorem metered (W : Meter) : Measured (M := agency) 0 (Example.preview W) w := by
  refine ⟨⟨rfl,bound⟩,?_⟩
  intro m _
  rw [bound]
  change Metered (records (Example.preview W) m) m 1 0 [row]
  exact .step (j := row) (js := []) (by decide) (by decide) W Example.q rfl
    (Example.measured W m).symm (.stop rfl (fun _ h => (List.not_mem_nil h).elim))

theorem receipt_ok : Audit w 1 log := by
  constructor
  · intro e he _
    have h : e = receipt := List.mem_singleton.mp he
    subst e
    exact ⟨rfl,rfl,rfl⟩
  · intro e he _
    have h : e = receipt := List.mem_singleton.mp he
    subst e
    have run := ATI.PStarWindow.canonical 1 false true w.rows
    have a : sumTo 1 false w.rows = receipt.left := by decide +kernel
    have b : sumTo 1 true w.rows = receipt.right := by decide +kernel
    rw [a,b] at run
    exact run
  · intro e he _
    have h : e = receipt := List.mem_singleton.mp he
    subst e
    decide +kernel

theorem connected : ∀ a b, Governance.Survivor (family ()) 0 a →
    Governance.Survivor (family ()) 0 b →
    Joined (Governance.Survivor (family ()) 0) log a b := by
  intro a b ha hb
  cases a <;> cases b
  · exact .stay _
  · exact .step ha hb ⟨receipt,List.mem_cons_self,by decide,.inl ⟨rfl,rfl⟩⟩ (.stay _)
  · exact .step ha hb ⟨receipt,List.mem_cons_self,by decide,.inr ⟨rfl,rfl⟩⟩ (.stay _)
  · exact .stay _

/-- 明确实现这一轮的两级检验。乙的均值严格大于甲，9 的门槛使它被否决。
    该单门槛程序只在这一输入上和原例一致。 -/
def issue (left right reachLeft reachRight : Rat) : Bool :=
  if right < left then (if reachRight ≤ reachLeft then false else true) else true

theorem two_tests :
    receipt.right < receipt.left ∧
    issue receipt.left receipt.right (tailMass (forecastLaw false) 9)
      (tailMass (forecastLaw true) 9) = true ∧
    issue receipt.left receipt.right 1 1 = false ∧ issue 9 9 1 1 = true := by
  decide +kernel

theorem gap (W : Meter) :
    Governance.Updated Example.src Check.noneCalled 0 () (Example.preview W) family readCut ∧
    AdvanceDefinition.Conforms (family ()) 0 ∧ agency.selected 0 true ∧
    Measured (M := agency) 0 (Example.preview W) w ∧
    Audit w 1 log ∧ seen (agency.present 0) log false true ∧
    ¬ Revision Example.src 0 () (Example.preview W) family log ∧
    ¬ GeneralChoice.Top (agency.present 0) (Joint.total (Example.preview W)) true := by
  have u := (Governance.old_fails W).1
  have d := (Governance.old_fails W).2.1
  have seenBA : seen (agency.present 0) log false true :=
    ⟨True.intro,True.intro,receipt,List.mem_cons_self,rfl,.inl ⟨rfl,rfl,by decide +kernel⟩⟩
  refine ⟨u,d,picked.symm,metered W,receipt_ok,seenBA,?_,?_⟩
  · intro h
    have finite : ∃ xs : List Bool, ∀ m, agency.present 0 m → m ∈ xs :=
      ⟨[true,false],by intro m _; cases m <;> decide⟩
    have top := (revision_iff Example.src Check.noneCalled 0 () (Example.preview W)
      family readCut w 1 log Check.original_consistent u Example.open_cut
      (aligned 0 (Example.preview W) w (metered W)) (Nat.le_of_eq cut) receipt_ok
      finite connected).mp h true ⟨True.intro,(d true picked.symm).2.2⟩
    have le := top.2 false True.intro
    rw [Example.measured, Example.measured] at le
    revert le
    decide +kernel
  · intro top
    have le := top.2 false True.intro
    rw [Joint.total_split Example.src _ false (Example.common W false),
      Joint.total_split Example.src _ true (Example.common W true),Example.measured,Example.measured] at le
    have lt : Example.q true < Example.q false := by decide +kernel
    grind only

#print axioms dates
#print axioms two_tests
#print axioms gap
end
end ATI.Reconstruction.HistoricalReversal.Process.WindowGap
