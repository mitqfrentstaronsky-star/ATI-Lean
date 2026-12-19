import V3.T19OriginProcess
import V3.T19PureChoice

/-!
# 共同前缀、发令轨道、试评增量和旧接口
下游复用旧工程的窗口计量和连续记录。其依赖与评分唯一性分开。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.Origin
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan
noncomputable section
variable {S H I P E B X A O : Type}
variable (r : PreviewRound S E B X A)
variable {G : (A → Rat) → A} {v : A → Rat} {c : A}
variable {V : ATI.FourScore.Reader} {menu : A → Prop} {pastQ : B → Rat}

/-- 共同前缀在背景状态上逐一核对，不要求各命令的后续噪声分布相同。 -/
def SamePast (menu : A → Prop) (pastQ : B → Rat) :=
  ∀ a, menu a → ∀ b z, Q (r.history a b z) r.start = pastQ b

theorem prefix_mean (base : SamePast r menu pastQ) :
    Applied.Prefix r menu (mean r.background pastQ) := by
  intro a ha
  unfold records laws
  rw [tower]
  apply congrArg (mean r.background)
  funext b
  rw [pushE]
  have eq : (fun z => Q (r.history a b z) r.start) = fun _ => pastQ b :=
    funext (base a ha b)
  rw [eq,fixed]

variable (e : Production r G v)

/-- 从发令后预测的同一记录上，测量从现在到本轮窗口末端的未实现量之差。
窗口可能早于记录终点，因此这里没有擅自丢弃 U C (r.start+r.length)。 -/
def opening := mean (outputLaw r e) (fun C => U C r.start - U C (r.start+r.length))

def remainder (a : A) := opening r e - eventReport r a

theorem opening_eq (call : GeneralChoice.Uses G v c) :
    opening r e = eventReport r c := by
  unfold opening
  rw [selected_law r e call]
  have t := trial_drop r r.meter c
  rw [estimate_mean] at t
  exact t

/-- 选中项归零来自命令。共同前缀和最优性都不参与。 -/
theorem issued_zero (call : GeneralChoice.Uses G v c) : remainder r e c = 0 := by
  unfold remainder
  rw [opening_eq r e call]
  grind only

theorem physical_balance (h : ATI.FourScore.Origin.Audit V)
    (call : GeneralChoice.Uses G v c) (base : SamePast r menu pastQ) (hc : menu c)
    {a : A} (ha : menu a) :
    remainder r e a = fullHat r e V resolved - prior r resolved a := by
  have prefixE := prefix_mean r base
  unfold remainder
  rw [opening_eq r e call,calibrated r e h resolved call,
      Applied.prior_formula r prefixE hc,Applied.prior_formula r prefixE ha]
  grind only

/-- 综合结论使用实际评分，不需要给未选手段配一份事实全量。
彩票结论要求条件输出规律不因抽签改变。 -/
theorem t19 {M : PurposeStructure.Model S A O} (x : S)
    {display : O → T19Closure.Rows}
    (h : ATI.FourScore.Origin.Audit V)
    (law : Subdivision.ModelLaw (M := M) x r display resolved)
    (g : Value.Valued M)
    (atInput : ∀ m, M.present x m →
      g.value x m = V.run (ATI.FourScore.profile (display (M.predicts x m))))
    (dom : AdvanceDefinition.Conforms g.general x) (sel : M.selected x c)
    (exec : Production r G (g.value x)) (call : GeneralChoice.Uses G (g.value x) c)
    (base : SamePast r (M.present x) pastQ) :
    Value.Represents g.general x (prior r resolved) ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    fullHat r exec V resolved = prior r resolved c ∧
    remainder r exec c = 0 ∧
    (∀ m, M.present x m →
      remainder r exec m = fullHat r exec V resolved - prior r resolved m ∧
      0 ≤ remainder r exec m) ∧
    (∀ π : Law A, Applied.Supported (M.present x) π →
      Applied.returnQ r resolved π ≤ fullHat r exec V resolved) := by
  obtain ⟨_,rep,top,_,nn⟩ := selected_zero r x h law g atInput dom sel exec call
  have eq := calibrated r exec h resolved call
  refine ⟨rep,top,eq,issued_zero r exec call,?_,?_⟩
  · intro a ha
    have link := physical_balance r exec h call base top.1 ha
    exact ⟨link,by rw [link]; exact nn a ha⟩
  · rw [eq]
    exact ((Applied.best_against_lotteries r (M.present x) resolved c).mp top).2

section Legacy
variable (R : RootReadout S H I P E)

/-- 一个固定的事实事件清单在任何切口上的“剩余+已有”都等于同一个终端值。
对切口的概率表取均值，并不能制造对不同终局的预测。 -/
theorem fixed_record :
    Joint.full R r = rootAccumulated R (R.stage R.finish) := by
  have sum : (fun y => rootRemaining R y + rootAccumulated R y) =
      fun _ => rootAccumulated R (R.stage R.finish) := by
    funext y
    have b := Identity.balance R y (R.stage R.finish)
    have z := (joint_zero R _).mp (factual_finish R)
    grind only
  unfold Joint.full
  rw [estimate_mean,sum,fixed]

theorem old_balance (pre : Applied.Prefix r menu (Joint.past R r))
    {a : A} (ha : menu a) :
    forecastRemaining R r a = Joint.full R r - prior r resolved a := by
  have start := Joint.full_split R r
  rw [estimate_mean] at start
  have eq := ascent_eq R r a
  unfold ascent at eq
  rw [Applied.prior_formula r pre ha]
  grind only

/-- 旧余量和新余量在全菜单仅差一个固定常数。 -/
theorem offset (h : ATI.FourScore.Origin.Audit V)
    (call : GeneralChoice.Uses G v c) (hc : menu c)
    (common : SamePast r menu pastQ) (pre : Applied.Prefix r menu (Joint.past R r))
    {a : A} (ha : menu a) :
    forecastRemaining R r a - remainder r e a =
      rootAccumulated R (R.stage R.finish) - fullHat r e V resolved := by
  rw [old_balance r R pre ha,fixed_record,physical_balance r e h call common hc ha]
  grind only

theorem old_zero_iff (h : ATI.FourScore.Origin.Audit V)
    (call : GeneralChoice.Uses G v c) (hc : menu c)
    (pre : Applied.Prefix r menu (Joint.past R r)) :
    forecastRemaining R r c = 0 ↔
      rootAccumulated R (R.stage R.finish) = fullHat r e V resolved := by
  rw [old_balance r R pre hc,fixed_record,calibrated r e h resolved call]
  grind only

end Legacy
#print axioms prefix_mean
#print axioms issued_zero
#print axioms physical_balance
#print axioms t19
#print axioms fixed_record
#print axioms old_zero_iff
end
end ATI.Reconstruction.HistoricalReversal.Process.Origin
