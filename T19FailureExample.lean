import T19PresentAssembly
import V3.T19FourWitness

/-!
非空实例。两个手段有相同的、正的已见起点。true 的物理累计量恒为 9，
但有一半的预测质量对应失败。false 一定实现 6。实际发令是 false。
比较记录覆盖所有有向对。示例只检验接口，不断言作者的 P* 一定允许这样的失败行。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound.FailureExample
open ForwardDefinition AdvanceDefinition LocalDecision Coupling
open ATI.FourScore.Empirical
noncomputable section

def d : Data Nat Unit Nat where
  birth := 0
  now := 1
  active := by decide
  time := fun e => if e = 1 then 1 else 2
  weight := fun e => if e = 1 then 1 else if e = 3 then 5 else 8
  positive := by intro e; split <;> try split
                 all_goals decide +kernel
  observed := [1]
  unique := by decide
  position := id
  root := fun _ => True
  operative := fun _ => True

def winNine : Row Nat := ⟨[2],by decide,.succeeded⟩
def loseNine : Row Nat := ⟨[4],by decide,.failed⟩
def winSix : Row Nat := ⟨[3],by decide,.succeeded⟩
def risk : Law (Row Nat) where
  rows := [(winNine,1/2),(loseNine,1/2)]
  norm := by decide +kernel
  pos := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> decide +kernel

def f (m : Bool) : Law (Row Nat) := if m then risk else point winSix
def ms := [false,true]
def log := [(false,false),(false,true),(true,false),(true,true)]
def judge (a b : Bool) := a = false ∧ b = true

theorem readings : raw d f 2 true = 9 ∧ raw d f 2 false = 6 ∧
    expected d f 2 true = 9/2 ∧ expected d f 2 false = 6 ∧ loss d f 2 true = 9/2 ∧
    loss d f 2 false = 0 := by decide +kernel

theorem actual_front : first d f ms = 2 := by
  have upper : first d f ms ≤ 2 := by
    refine (first_iff d f ms 2).mpr ⟨by decide,?_⟩
    intro m n hm hn i hi
    have far : ATI.PStarWindow.peak (dates d f ms) ≤ i :=
      Nat.le_trans (by decide +kernel : ATI.PStarWindow.peak (dates d f ms) ≤ 2) hi
    rw [bounded d f ms hm far,bounded d f ms hn far]
  have lower : ¬ first d f ms ≤ 1 := by
    intro h
    have bad := ((first_iff d f ms 1).mp h).2 true false
      (by decide) (by decide) 1 (Nat.le_refl 1)
    exact (by decide +kernel :
      expected d f 2 true - expected d f 2 false ≠
      expected d f 1 true - expected d f 1 false) bad
  omega

theorem reversed : expected d f 2 true < expected d f 2 false ∧
    raw d f 2 false < raw d f 2 true := by decide +kernel

def model : PurposeStructure.Model Nat Bool (Law (Row Nat)) where
  present := fun _ _ => True
  predicts := fun _ => f
  selected := fun _ m => m = false
  selected_present := fun _ _ _ => trivial

def purpose : AdvancePurpose model where
  purpose := {
    target := fun law => ∀ z ∈ law.rows, z.1.status = .succeeded
    condition := fun _ _ => True
    necessary := fun _ _ _ => trivial
    directs := fun _ _ => True
    evaluation := fun _ _ _ => Iff.rfl
  }
  advances := fun _ => judge

theorem row_target (b : Row Nat) :
    purpose.purpose.target (point b) ↔ b.status = .succeeded := by
  change (∀ z ∈ [(b,(1 : Rat))], z.1.status = .succeeded) ↔ _
  simp

abbrev reader := ATI.FourScore.Witness.expected
theorem fold : ATI.FourScore.Fold.Fold reader :=
  fun _ _ a b => ATI.FourScore.recurse ATI.FourScore.Witness.satisfies a b

theorem units : UnitChange reader := by
  intro a q ha hq
  rw [ATI.FourScore.midpoint ATI.FourScore.Witness.satisfies a (a+q) ha (by grind only),
    ATI.FourScore.midpoint ATI.FourScore.Witness.satisfies 0 1 (by decide) (by decide)]
  grind

theorem resp : ATI.FourScore.Fold.ProbabilityMatters reader := by
  apply (ATI.FourScore.Fold.probability_iff fold units).mpr
  unfold Noncollapse
  rw [ATI.FourScore.midpoint ATI.FourScore.Witness.satisfies 0 1 (by decide) (by decide)]
  decide +kernel

def calls : Unit → Unit → Prop := fun _ _ => False
theorem moving : Moving (observedTape d) :=
  observed_step d (a := 0) (b := 1) (e := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem direction (a b : Bool) :
    judge a b ↔ score d f reader 2 b < score d f reader 2 a := by
  rw [score_faithful d f fold units resp,score_faithful d f fold units resp]
  unfold judge
  cases a <;> cases b <;> decide +kernel

theorem sources (tag : Prop → Prop) :
    supported d f calls reader 2 (model.present 1) log (purpose.advances 1) tag := by
  intro a b _ _ _ j
  refine ⟨(),(certificate_shape (observedTape d) calls).mpr ?_⟩
  exact ⟨.start () trivial,⟨0,by change 0 ≤ 0 ∧ 0 ≤ 1; decide⟩,fun _ => moving,
    Eq.mp (congrArg tag (propext (direction a b))) j⟩

theorem d7 : Conforms purpose 1 := by
  intro m sel
  change m = false at sel
  subst m
  refine ⟨trivial,trivial,?_⟩
  rintro ⟨b,_,h⟩
  exact Bool.false_ne_true h.2

def rule (v : Bool → Rat) := decide (v false < v true)
theorem issued : GeneralChoice.Uses rule (score d f reader 2) false := by
  have eq : rule (score d f reader 2) = false := by
    unfold rule
    rw [score_faithful d f fold units resp,score_faithful d f fold units resp]
    decide +kernel
  have h : GeneralChoice.Uses rule (score d f reader 2) (rule (score d f reader 2)) :=
    .applyScore _ rfl
  rw [eq] at h
  exact h

/-- 满足两条来源要求、估计条件、D7 和实际调用的实例。
    按 D10 选中 6，若只看物理累计量则会选 9。 -/
theorem example_checked :
    GeneralChoice.Top (model.present 1) (expected d f 2) false ∧
    fullHat d f reader 2 rule = 6 ∧
    ¬ GeneralChoice.Top (model.present 1) (raw d f 2) false := by
  have cov (m : Bool) (_ : model.present 1 m) (_ : m ≠ false) : tested log m false := by
    unfold tested
    cases m <;> decide
  have h := t19_present d f (p := purpose) (x := 1) calls log fold units resp
    (sources id) (sources Not) cov d7 (by rfl : model.selected 1 false) issued
  exact ⟨h.2.1,h.2.2.1.trans readings.2.2.2.1,
    fun top => (Rat.not_lt.mpr (top.2 true trivial)) reversed.2⟩

theorem old_order_fails (R : OpenHistory.OpenRoot Nat Unit I P Nat) (W : T19Closure.Meter) :
    ¬ (∀ m n, model.present 1 m → model.present 1 n →
      (purpose.advances 1 m n ↔
        (OpenHistory.descent R (view d f W 1 (model.present 1) 2)).better m n)) := by
  intro h
  have bad := (h false true trivial trivial).mp ⟨rfl,rfl⟩
  change OpenHistory.forecast R _ false < OpenHistory.forecast R _ true at bad
  rw [signed_value d f W 1 (model.present 1) 2 R (by decide),
      signed_value d f W 1 (model.present 1) 2 R (by decide)] at bad
  have lt := reversed.2
  grind only

#print axioms readings
#print axioms actual_front
#print axioms example_checked
#print axioms old_order_fails
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound.FailureExample
