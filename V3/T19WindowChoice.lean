import V3.T19ProjectedSpan
import V3.T19Fidelity
import V3.T19Recognition

/-!
同一轮的原量比较与实际发令。把 ZeroDecision 的算术记录接上 Fidelity 的修改历史。
不假定 Effective，不要求改变后仍然保留原来那一对的严格判断。
同时给出反向界限，防止把与结论等价的历史存在性冒充独立证明。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.WindowChoice
open ATI.PStarWindow
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer ZeroDecision ProjectedSpan
noncomputable section

variable {S G I P E B X Act Out : Type} {M : PurposeStructure.Model S Act Out}
variable (R : RootReadout S G I P E) (calls : S → G → G → Prop)
  (x : S) (star : G) (r : PreviewRound S E B X Act)
  (gs : G → AdvancePurpose M) (read : S → Out)
  (w : Window Act) (H : Nat) (L : List (Entry Act))

/-- 只记录在场候选之间，确有已完成比较的数值胜负。 -/
def seen (menu : Act → Prop) (log : List (Entry Act)) (a b : Act) :=
  menu a ∧ menu b ∧ ZeroDecision.generated log a b

theorem read_difference (sync : Aligned (M := M) x r w)
    (cover : w.b (M.present x) ≤ H) (audit : Audit w H L)
    {e : Entry Act} (he : e ∈ L) (done : e.answer ≠ none)
    (ha : M.present x e.a) (hb : M.present x e.b) :
    e.left - e.right = eventReport r e.a - eventReport r e.b := by
  have run := audit.replay e he done
  rw [(audit.same e he done).2.2] at run
  have eq := (conserved run).trans (invariant_diff
    (w.quiet (M.present x) cover ha hb)
    (w.quiet (M.present x) (w.b_le_B (M.present x)) ha hb))
  rw [(report_iff r e.a _).mp (sync.source e.a ha),
      (report_iff r e.b _).mp (sync.source e.b hb)] at eq
  exact eq

theorem seen_iff (sync : Aligned (M := M) x r w)
    (cover : w.b (M.present x) ≤ H) (audit : Audit w H L)
    {a b : Act} (ha : M.present x a) (hb : M.present x b) :
    seen (M.present x) L a b ↔ Compared L a b ∧ eventReport r b < eventReport r a := by
  constructor
  · rintro ⟨_,_,e,he,yes,pair⟩
    have closed : e.answer ≠ none := by simp [yes]
    rcases pair with ⟨rfl,rfl,lt⟩ | ⟨rfl,rfl,lt⟩
    · have eq := read_difference x r w H L sync cover audit he closed ha hb
      exact ⟨⟨e,he,closed,.inl ⟨rfl,rfl⟩⟩,by grind only⟩
    · have eq := read_difference x r w H L sync cover audit he closed hb ha
      exact ⟨⟨e,he,closed,.inr ⟨rfl,rfl⟩⟩,by grind only⟩
  · rintro ⟨⟨e,he,closed,pair⟩,lt⟩
    have answer (ne : e.left ≠ e.right) : e.answer = some true := by
      rw [audit.result e he closed]
      simp [ne]
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have eq := read_difference x r w H L sync cover audit he closed ha hb
      exact ⟨ha,hb,e,he,answer (by grind only),.inl ⟨rfl,rfl,by grind only⟩⟩
    · have eq := read_difference x r w H L sync cover audit he closed hb ha
      exact ⟨ha,hb,e,he,answer (by grind only),.inr ⟨rfl,rfl,by grind only⟩⟩

/-- 把旧工程的撤销审查用在已经看见的实际记录上。 -/
def Revision :=
  Fidelity.audited R x r (gs star) (seen (M.present x) L)

theorem valid (op : OpenCut R) (sync : Aligned (M := M) x r w)
    (cover : w.b (M.present x) ≤ H) (audit : Audit w H L)
    (a b : Act) (s : seen (M.present x) L a b) : Self.warranted R r a b := by
  have lt := ((seen_iff x r w H L sync cover audit s.1 s.2.1).mp s).2
  exact (Permission.intersection R r a b).mp ((Permission.direction R r op a b).mpr lt)

/-- 两个最终留存项若比较过，则其原始读数相等。只要最后一条反对理由不能
    被无依据地删除，原来的胜者可以换成另一候选。 -/
theorem edge_eq (op : OpenCut R) (sync : Aligned (M := M) x r w)
    (cover : w.b (M.present x) ≤ H) (audit : Audit w H L)
    (edits : Revision R x star r gs L) {a b : Act}
    (ha : Governance.Survivor (gs star) x a) (hb : Governance.Survivor (gs star) x b)
    (pair : Compared L a b) : eventReport r a = eventReport r b := by
  have stays := Fidelity.no_reopen R x r (gs star) (seen (M.present x) L)
    (valid R x r w H L op sync cover audit) edits
  have nab : ¬ eventReport r b < eventReport r a := by
    intro lt
    exact hb.2 (stays b hb.1 ⟨a,ha.1,
      (seen_iff x r w H L sync cover audit ha.1 hb.1).mpr ⟨pair,lt⟩⟩)
  have nba : ¬ eventReport r a < eventReport r b := by
    intro lt
    obtain ⟨e,he,closed,ab⟩ := pair
    have rev : Compared L b a := ⟨e,he,closed,ab.elim Or.inr Or.inl⟩
    exact ha.2 (stays a ha.1 ⟨b,hb.1,
      (seen_iff x r w H L sync cover audit hb.1 ha.1).mpr ⟨rev,lt⟩⟩)
  grind only

/-- 强度界限。给定下列背景，把“存在某个合格修改史”当作自由假设，
    恰等价于所有留存项读数最优。独立依据须来自实际修改规则或实现。 -/
theorem revision_iff (ok : ¬ RootAuthority.Der R (fun _ => False))
    (u : Governance.Updated R calls x star r gs read)
    (op : OpenCut R) (sync : Aligned (M := M) x r w)
    (cover : w.b (M.present x) ≤ H) (audit : Audit w H L)
    (finite : ∃ xs : List Act, ∀ m, M.present x m → m ∈ xs)
    (connected : ∀ a b, Governance.Survivor (gs star) x a →
      Governance.Survivor (gs star) x b → Joined (Governance.Survivor (gs star) x) L a b) :
    Revision R x star r gs L ↔
      ∀ c, Governance.Survivor (gs star) x c →
        GeneralChoice.Top (M.present x) (eventReport r) c := by
  constructor
  · intro edits c hc
    refine ⟨hc.1,?_⟩
    intro m hm
    obtain ⟨xs,domain⟩ := finite
    obtain ⟨a,ha,le⟩ :=
      Governance.reach_survivor R calls x star r gs read ok u xs m hm
        (fun i hi _ => domain i hi)
    have eq : eventReport r a = eventReport r c :=
      transmit (f := eventReport r)
        (fun _ _ hi hj e => edge_eq R x star r gs w H L op sync cover audit edits hi hj e)
        (connected a c ha hc)
    rw [eq] at le
    exact le
  · intro top
    unfold Revision Fidelity.audited
    apply Fidelity.cost.mpr
    rintro c hc ⟨a,ha,earlier⟩ live
    have lt := ((seen_iff x r w H L sync cover audit ha hc).mp earlier).2
    have le := (top c ⟨hc,live⟩).2 a ha
    exfalso
    grind only

/-- 无需任何编辑假设的失败定位。只看最后仍被允许的手段。 -/
theorem lost_objection (ok : ¬ RootAuthority.Der R (fun _ => False))
    (u : Governance.Updated R calls x star r gs read)
    (op : OpenCut R) (sync : Aligned (M := M) x r w)
    (cover : w.b (M.present x) ≤ H) (audit : Audit w H L)
    (finite : ∃ xs : List Act, ∀ m, M.present x m → m ∈ xs)
    (connected : ∀ a b, Governance.Survivor (gs star) x a →
      Governance.Survivor (gs star) x b → Joined (Governance.Survivor (gs star) x) L a b)
    {c : Act} (live : Governance.Survivor (gs star) x c)
    (bad : ¬ GeneralChoice.Top (M.present x) (eventReport r) c) :
    ∃ a b, Governance.Survivor (gs star) x b ∧ seen (M.present x) L a b ∧
      ¬ Verdict.Rejected R r a b := by
  apply Classical.byContradiction
  intro no
  apply bad
  refine (revision_iff R calls x star r gs read w H L ok u op sync cover audit finite connected).mp
    ?_ c live
  unfold Revision Fidelity.audited
  apply Fidelity.cost.mpr
  intro b hb _ free a _ ab
  exact Classical.byContradiction fun n => no ⟨a,b,⟨hb,free⟩,ab,n⟩

/-- 同时得到同轮任一覆盖窗口上的表征最优、工程总量最优及 D10 门控先验最优。
    最后一项只对被选手段做 NoLostMass 检查。 -/
theorem issued_prior (ok : ¬ RootAuthority.Der R (fun _ => False))
    (u : Governance.Updated R calls x star r gs read)
    (op : OpenCut R) (measure : Measured (M := M) x r w)
    (base : ∀ m, M.present x m → mean (records r m) (fun C => Q C r.start) = w.past)
    (cover : w.b (M.present x) ≤ H) (audit : Audit w H L)
    (finite : ∃ xs : List Act, ∀ m, M.present x m → m ∈ xs)
    (connected : ∀ a b, Governance.Survivor (gs star) x a →
      Governance.Survivor (gs star) x b → Joined (Governance.Survivor (gs star) x) L a b)
    (edits : Revision R x star r gs L) (dom : AdvanceDefinition.Conforms (gs star) x)
    {c : Act} (sel : M.selected x c) (status : Act → Chain E → ATI.Quantity.Outcome)
    (safe : NoLostMass r status c) :
    (∀ K, w.b (M.present x) ≤ K → GeneralChoice.Top (M.present x) (w.q K) c) ∧
    GeneralChoice.Top (M.present x) (Joint.total r) c ∧
    GeneralChoice.Top (M.present x) (prior r status) c := by
  have sync := aligned x r w measure
  have hc : Governance.Survivor (gs star) x c := ⟨(dom _ sel).1,(dom _ sel).2.2⟩
  have top := (revision_iff R calls x star r gs read w H L ok u op sync cover audit
    finite connected).mp edits c hc
  have window : ∀ K, w.b (M.present x) ≤ K → GeneralChoice.Top (M.present x) (w.q K) c := by
    intro K hk
    refine ⟨hc.1,?_⟩
    intro m hm
    have eq := w.windowDiff (M.present x) hk (w.b_le_B (M.present x)) hm hc.1
    rw [as_report x r w sync hm,as_report x r w sync hc.1] at eq
    have le := top.2 m hm
    grind only
  have whole : GeneralChoice.Top (M.present x) (Joint.total r) c := by
    refine ⟨hc.1,?_⟩
    intro m hm
    have le := (window _ (w.b_le_B (M.present x))).2 m hm
    rw [total_eq x r w measure hm (base m hm),total_eq x r w measure hc.1 (base c hc.1)] at le
    exact le
  exact ⟨window,whole,transfer_top x r status whole safe⟩

/-- 一个具体的充分实现。用本轮任一完备区间逐个比较候选并立即更新暂存手段。
    issued 只连接实际命令和程序输出。没有用 Revision 或“所有留存项同量”。
    这说明能构造这种发令器，不能据此断言每个主体都按这一算法发令。 -/
theorem scan_issued (measure : Measured (M := M) x r w)
    (base : ∀ m, M.present x m → mean (records r m) (fun C => Q C r.start) = w.past)
    (cover : w.b (M.present x) ≤ H)
    (a : Act) (xs : List Act) (menu : ∀ m, M.present x m ↔ m ∈ a :: xs)
    {c : Act} (issued : c = (Recognition.scan (w.q H) a xs).1)
    (status : Act → Chain E → ATI.Quantity.Outcome) (safe : NoLostMass r status c) :
    GeneralChoice.Top (M.present x) (Joint.total r) c ∧
    GeneralChoice.Top (M.present x) (prior r status) c := by
  have spec := Recognition.scan_spec (w.q H) a xs
  generalize Recognition.scan (w.q H) a xs = result at spec issued
  obtain ⟨winner,log⟩ := result
  obtain ⟨hw,_,acc,paths⟩ := spec
  change c = winner at issued
  subst c
  have live := (menu winner).mpr hw
  have top : GeneralChoice.Top (M.present x) (Joint.total r) winner := by
    refine ⟨live,?_⟩
    intro m hm
    have le := Recognition.order acc (paths m ((menu m).mp hm))
    have e := w.windowDiff (M.present x) cover (w.b_le_B (M.present x)) hm live
    rw [total_eq x r w measure hm (base m hm),
      total_eq x r w measure live (base winner live)] at e
    grind only
  exact ⟨top,transfer_top x r status top safe⟩

#print axioms scan_issued
#print axioms seen_iff
#print axioms revision_iff
#print axioms lost_objection
#print axioms issued_prior
end
end ATI.Reconstruction.HistoricalReversal.Process.WindowChoice
