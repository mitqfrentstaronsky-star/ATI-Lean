import T19PresentWindow

/-!
同一条实际历史到 t 的输入相同，任何后续延拓都不能改变这次读数。
模型预测允许包含未发生的结果。对同一根的历次前沿用原棘轮递推。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound
open Coupling ForwardDefinition AdvanceDefinition LocalDecision
open ATI.FourScore.Empirical
noncomputable section
variable {Z S G E A O : Type}

/-- 输入只含从首次记录到本轮的信号，外部历史的类型不会传给形成程序。 -/
def capture (h : Nat → Z) (t : Nat) := (List.range (t+1)).map h

theorem same_capture {h h' : Nat → Z} {t : Nat}
    (same : ∀ i, i ≤ t → h i = h' i) : capture h t = capture h' t :=
  List.map_congr_left fun i hi => same i (Nat.le_of_lt_succ (List.mem_range.mp hi))

/-- 从固定 P* 生成起，用相对序号 t 运行。首条信号可以包含生成时已拥有的记忆。模型形成、菜单和实际比较日志由同一份截至当下的输入生成。
    这描述一种实现，不把任意给定的 M 都当成确实这样运行过。 -/
structure Machine (Z S G E A O : Type) where
  born : Nat
  model : PurposeStructure.Model S A O
  state : Nat → List Z → S
  data : Nat → List Z → Data S G E
  generated : ∀ t obs, (data t obs).birth = born
  clock : ∀ t obs, (data t obs).now = born + t
  menu : Nat → List Z → List A
  domain : ∀ t obs m, model.present (state t obs) m ↔ m ∈ menu t obs
  log : Nat → List Z → List (A × A)
  decode : O → Law (Row E)
  reader : ATI.FourScore.Reader
  rule : (A → Rat) → A

variable (L : Machine Z S G E A O)
def live (h : Nat → Z) (t : Nat) := L.data t (capture h t)
def stateAt (h : Nat → Z) (t : Nat) := L.state t (capture h t)
def menuAt (h : Nat → Z) (t : Nat) := L.menu t (capture h t)
def prediction (h : Nat → Z) (t : Nat) := beliefs L.model (stateAt L h t) L.decode
def boundary (h : Nat → Z) (t : Nat) := first (live L h t) (prediction L h t) (menuAt L h t)
def B (h : Nat → Z) (t : Nat) := WindowRatchet.ratchet (boundary L h) t
def previous (h : Nat → Z) : Nat → Nat
  | 0 => 0
  | t+1 => B L h t

theorem ratchet_eq (h : Nat → Z) (t : Nat) :
    B L h t = endpoint (live L h t) (prediction L h t) (menuAt L h t) (previous L h t) := by
  cases t with
  | zero =>
    change boundary L h 0 = max 0 (boundary L h 0)
    omega
  | succ t => rfl

def sheet (h : Nat → Z) (t : Nat) :=
  tables (live L h t) (prediction L h t) (B L h t)
def readout (h : Nat → Z) (t : Nat) := readTable L.reader (sheet L h t)
def command (h : Nat → Z) (t : Nat) := L.rule (readout L h t)

/-- 用逐时点归纳处理棘轮记忆，不能只把最新的前沿误作 B。 -/
theorem same_ratchet {h h' : Nat → Z} {t : Nat} (same : ∀ i, i ≤ t → h i = h' i) :
    B L h t = B L h' t := by
  have localEq (i : Nat) (hi : i ≤ t) : boundary L h i = boundary L h' i := by
    have cap := same_capture (h := h) (h' := h') (t := i)
      (fun j hj => same j (Nat.le_trans hj hi))
    unfold boundary live prediction stateAt menuAt
    rw [cap]
  unfold B
  clear same
  induction t with
  | zero => exact localEq 0 (Nat.le_refl 0)
  | succ t ih =>
    rw [WindowRatchet.ratchet,WindowRatchet.ratchet,localEq (t+1) (Nat.le_refl _)]
    rw [ih (fun i hi => localEq i (Nat.le_trans hi (Nat.le_succ t)))]

theorem extension_invariant {h h' : Nat → Z} {t : Nat}
    (same : ∀ i, i ≤ t → h i = h' i) :
    past (live L h t) = past (live L h' t) ∧
    B L h t = B L h' t ∧ sheet L h t = sheet L h' t ∧
    readout L h t = readout L h' t ∧ command L h t = command L h' t ∧
    L.log t (capture h t) = L.log t (capture h' t) := by
  have cap := same_capture same
  have b := same_ratchet L same
  have frame : live L h t = live L h' t := by unfold live; rw [cap]
  have pred : prediction L h t = prediction L h' t := by unfold prediction stateAt; rw [cap]
  have tableEq : sheet L h t = sheet L h' t := by unfold sheet; rw [frame,pred,b]
  have scoreEq : readout L h t = readout L h' t := congrArg (readTable L.reader) tableEq
  exact ⟨congrArg past frame,b,tableEq,scoreEq,congrArg L.rule scoreEq,congrArg (L.log t) cap⟩

/-- 在指定的实际决策点，回到支配此轮选择的目的。
    输入日志是有向比较，不用“同时在场”推断真的比较过。
    结论同时保留本轮校准以及到任何更远端点的选择最优性。 -/
theorem t19_replay (h : Nat → Z) (t : Nat) (p : AdvancePurpose L.model)
    (calls : G → G → Prop) (c : A)
    (fold : ATI.FourScore.Fold.Fold L.reader) (units : UnitChange L.reader)
    (resp : ATI.FourScore.Fold.ProbabilityMatters L.reader)
    (src : supported (live L h t) (prediction L h t) calls L.reader (B L h t)
      (L.model.present (stateAt L h t)) (L.log t (capture h t)) (p.advances (stateAt L h t)) id)
    (veto : supported (live L h t) (prediction L h t) calls L.reader (B L h t)
      (L.model.present (stateAt L h t)) (L.log t (capture h t)) (p.advances (stateAt L h t)) Not)
    (covered : ∀ m, L.model.present (stateAt L h t) m → m ≠ c → tested (L.log t (capture h t)) m c)
    (dom : Conforms p (stateAt L h t)) (sel : L.model.selected (stateAt L h t) c)
    (issued : GeneralChoice.Uses L.rule (readout L h t) c) :
    let x := stateAt L h t
    let v := expected (live L h t) (prediction L h t)
    let F := fullHat (live L h t) (prediction L h t) L.reader (B L h t) L.rule
    L.born + t ≤ B L h t ∧ command L h t = c ∧
    (∀ m n, L.model.present x m → L.model.present x n → tested (L.log t (capture h t)) m n →
      (p.advances x m n ↔ v (B L h t) n < v (B L h t) m)) ∧
    GeneralChoice.Top (L.model.present x) (v (B L h t)) c ∧ F = v (B L h t) c ∧
    (∀ m, L.model.present x m → 0 ≤ F - v (B L h t) m) ∧
    (∀ H, boundary L h t ≤ H → GeneralChoice.Top (L.model.present x) (v H) c) ∧
    (∀ h' : Nat → Z, (∀ i, i ≤ t → h i = h' i) →
      B L h' t = B L h t ∧ sheet L h' t = sheet L h t ∧ command L h' t = c) := by
  have cmd : command L h t = c := (GeneralChoice.same_command issued).symm
  have ext (h' : Nat → Z) (same : ∀ i, i ≤ t → h i = h' i) :
      B L h' t = B L h t ∧ sheet L h' t = sheet L h t ∧ command L h' t = c := by
    obtain ⟨_,be,se,_,ce,_⟩ := extension_invariant L same
    exact ⟨be.symm,se.symm,ce.symm.trans cmd⟩
  have use : GeneralChoice.Uses L.rule
      (score (live L h t) (prediction L h t) L.reader (B L h t)) c := issued
  dsimp only
  rw [ratchet_eq L h t] at src veto use
  have res := t19_present_window (live L h t) (menuAt L h t) L.decode (previous L h t)
    (L.domain t (capture h t)) calls (L.log t (capture h t)) fold units resp src veto
    covered dom sel use
  obtain ⟨now,ord,top,cal,nn,_,_,stable⟩ := res
  refine ⟨?_,cmd,?_,?_,?_,?_,stable,ext⟩
  · rw [ratchet_eq L h t]
    exact Nat.le_trans (Nat.le_of_eq (L.clock t (capture h t)).symm) now
  · rw [ratchet_eq L h t]; exact ord
  · rw [ratchet_eq L h t]; exact top
  · rw [ratchet_eq L h t]; exact cal
  · rw [ratchet_eq L h t]; exact nn

#print axioms extension_invariant
#print axioms t19_replay
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound
