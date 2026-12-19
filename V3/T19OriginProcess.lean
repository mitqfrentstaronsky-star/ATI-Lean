import V3.T19OriginAudit
import V3.T19FourChoice

/-!
# 生成本轮发令的全量预测
不把选中的候选塞进全量定义。先由程序 G 和整张实参表 v 发令，
再预测该命令的执行。既不读取事后终局，也不把未选手段当作事实。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.Origin
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan
noncomputable section
variable {S E B X A O : Type}
variable (r : PreviewRound S E B X A)
variable {G : (A → Rat) → A} {v : A → Rat} {c : A}
variable {V : ATI.FourScore.Reader} {status : Flags E A}

/-- 一个固定发令器和一个已形成的实参。噪声是对实际输出轨道的事前预测。
transition 为预测和执行读数共同服从的物理关系，不要求全局全定义。 -/
structure Production (G : (A → Rat) → A) (v : A → Rat) where
  noise : B → Law X
  out : B → X → Chain E
  transition : B → A → X → Chain E → Prop
  determinate : ∀ b a z C D, transition b a z C → transition b a z D → C = D
  forecast : ∀ b a z, transition b a z (r.history a b z)
  sourced : ∀ b z, transition b (G v) z (out b z)
  sameNoise : ∀ b, noise b = r.kernel b (G v)

/-- 存在构造。用同一模拟器预测发令后的执行。对外给主体仍需检验实际来源。 -/
def simulate (G : (A → Rat) → A) (v : A → Rat) : Production r G v where
  noise b := r.kernel b (G v)
  out b z := r.history (G v) b z
  transition b a z C := C = r.history a b z
  determinate _ _ _ _ _ h k := h.trans k.symm
  forecast _ _ _ := rfl
  sourced _ _ := rfl
  sameNoise _ := rfl

variable (e : Production r G v)

def outputLaw := mix r.background (fun b => push (e.noise b) (e.out b))

/-- 两端都是完整的记录预测。此处既不看分数高低，也不看目的量。 -/
theorem generated : outputLaw r e = records r (G v) := by
  have same : e.out = r.history (G v) := by
    funext b z
    exact e.determinate b (G v) z _ _ (e.sourced b z) (e.forecast b (G v) z)
  have n : e.noise = fun b => r.kernel b (G v) := funext e.sameNoise
  unfold outputLaw records laws
  rw [same,n]

theorem selected_law (call : GeneralChoice.Uses G v c) :
    outputLaw r e = records r c := by
  rw [generated,GeneralChoice.same_command call]

/-- 给全量预测使用与候选相同的计量器 V，尚未认定它是期望。
status 对每条记录逐行应用 D10 结果。 -/
def fullHat (V : ATI.FourScore.Reader) (status : Flags E A) :=
  V.run (ATI.FourScore.profile (Joint.table (outputLaw r e) (d10 r status (G v))))

theorem raw_selected (V : ATI.FourScore.Reader) (status : Flags E A)
    (call : GeneralChoice.Uses G v c) :
    fullHat r e V status =
    V.run (ATI.FourScore.profile (Joint.table (records r c) (d10 r status c))) := by
  unfold fullHat
  rw [generated,GeneralChoice.same_command call]

/-- 只用同令同轨和已证的评分忠实性。最优性在本引理之后才会使用。 -/
theorem calibrated (h : ATI.FourScore.Origin.Audit V)
    (status : Flags E A) (call : GeneralChoice.Uses G v c) :
    fullHat r e V status = prior r status c := by
  rw [raw_selected r e V status call,
      ATI.FourScore.unique_value (ATI.FourScore.Origin.direct_four h) _
        (FourChoice.good_table _ _ (FourChoice.amount_nn r status c)),
      FourChoice.table_prior]

open EstimateFix.Conditional in
/-- 试问手段 m 不是观察已经发出的命令。允许由查询字样导致的公共重标。
只用权重恒等式，不用外来的线性期望唯一性或预设全量相同。 -/
theorem neutral_query (V : ATI.FourScore.Reader) (status : Flags E A)
    (L : A → Chain E × Rat → Rat)
    (noNews : Neutral (outputLaw r e).rows Prod.snd L) (m : A) :
    V.run (ATI.FourScore.profile ((outputLaw r e).rows.map fun z =>
      (posterior (outputLaw r e).rows Prod.snd L m z, d10 r status (G v) z.1))) =
      fullHat r e V status := by
  unfold fullHat Joint.table
  apply congrArg V.run
  apply congrArg ATI.FourScore.profile
  apply List.map_congr_left
  intro z hz
  rw [posterior_eq (outputLaw r e).norm noNews m z hz]

/-- 一轮比较中，上游只核验同一份条件分布和实际调用。
D7 的合规性只在从评分转到最优性时进入。 -/
theorem selected_zero {M : PurposeStructure.Model S A O} (x : S)
    {display : O → T19Closure.Rows}
    (h : ATI.FourScore.Origin.Audit V)
    (law : Subdivision.ModelLaw (M := M) x r display status)
    (g : Value.Valued M)
    (atInput : ∀ m, M.present x m →
      g.value x m = V.run (ATI.FourScore.profile (display (M.predicts x m))))
    (dom : AdvanceDefinition.Conforms g.general x) (sel : M.selected x c)
    (exec : Production r G (g.value x)) (call : GeneralChoice.Uses G (g.value x) c) :
    (∀ m, M.present x m → g.value x m = prior r status m) ∧
    Value.Represents g.general x (prior r status) ∧
    GeneralChoice.Top (M.present x) (prior r status) c ∧
    fullHat r exec V status - prior r status c = 0 ∧
    ∀ m, M.present x m → 0 ≤ fullHat r exec V status - prior r status m := by
  obtain ⟨eq,rep,top⟩ := FourChoice.actual_choice x r
    (ATI.FourScore.Origin.direct_four h) law g atInput dom sel
  have link := calibrated r exec h status call
  refine ⟨eq,rep,top,by grind only,?_⟩
  intro m hm
  have le := top.2 m hm
  grind only

/-- 单独处理两项菜单中保留选择权的版本。在该信号格确实保留重选，
且已严格比较时，D7 决定执行哪一项。 -/
theorem retain (P Q Z : ATI.FourScore.Profile) (V : ATI.FourScore.Reader)
    (win : V.run Q < V.run P)
    (pick : Bool)
    (d7 : GeneralChoice.Governed (fun _ : Bool => True)
      (fun b => if b then V.run P else V.run Q) pick) :
    pick = true ∧
    ATI.FourScore.half (if pick then P else Q) Z = ATI.FourScore.half P Z := by
  have s := (GeneralChoice.governed_iff_top.mp d7).2 true True.intro
  cases pick with
  | true => exact ⟨rfl,rfl⟩
  | false =>
    change V.run P ≤ V.run Q at s
    exfalso
    grind only

/-- 从弱局部检验得到保留选择与事先锁定之间的严格关系。
此处保留和锁定没有任何额外后果，用同一窗口的同一条件表。 -/
theorem retention_gain (t : ATI.FourScore.Origin.Tests V)
    (k : ATI.FourScore.Origin.Local V) {P Q Z : ATI.FourScore.Profile}
    (hp : ATI.FourScore.Simple P) (hq : ATI.FourScore.Simple Q)
    (hz : ATI.FourScore.Simple Z) (win : V.run Q < V.run P) :
    V.run (ATI.FourScore.half P Z) - V.run (ATI.FourScore.half Q Z) =
      (V.run P - V.run Q)/2 ∧
    V.run (ATI.FourScore.half Q Z) < V.run (ATI.FourScore.half P Z) := by
  have f := ATI.FourScore.Origin.derive_four t k
  rw [ATI.FourScore.average_half f hp hz,ATI.FourScore.average_half f hq hz]
  grind

#print axioms raw_selected
#print axioms calibrated
#print axioms neutral_query
#print axioms selected_zero
#print axioms retain
#print axioms retention_gain
end
end ATI.Reconstruction.HistoricalReversal.Process.Origin
