import V3.T19ActualSpan
import V3.T19ZeroDecision

/-!
承接独立端点证明与已有 P* 记录模型。全窗量值需要每个相邻区间有可核验来源。
只在同一候选内沿同一张概率表消去中间项。不同手段的概率分布可以不同。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.ProjectedSpan
open ATI.PStarWindow ATI.WindowOnly
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer ZeroDecision
noncomputable section

variable {A : Type} (w : Window A) (menu : A → Prop)

def SameEnds (ends : List Nat) :=
  ∀ k, k ∈ ends ↔ ∃ j ∈ w.rows, separates menu j ∧ j.stop = k

theorem front_eq {ends : List Nat} (hs : SameEnds w menu ends) :
    w.b menu = lastOf w.now ends := by
  have hi := (exists_exact w.now ends).1
  have lo := (front_le menu w.now (w.b menu) w.rows).mp (Nat.le_refl _)
  apply Nat.le_antisymm
  · apply (front_le menu w.now _ w.rows).mpr
    exact ⟨hi.1,fun j hj sj => hi.2 j.stop ((hs j.stop).mpr ⟨j,hj,sj,rfl⟩)⟩
  · apply covers_iff.mp
    refine ⟨lo.1,?_⟩
    intro k hk
    obtain ⟨j,hj,sj,rfl⟩ := (hs k).mp hk
    exact lo.2 j hj sj

/-- 旧史、当轮、后续各轮按新在前的顺序排列。已覆盖持有前的前沿时取初值 0。 -/
theorem terminal (future : List Nat) {T : Nat}
    (hist : History 0 (future ++ (w.b menu :: w.previous)) T) :
    T = w.tauR menu future := by
  rw [history_exact hist]
  have hi := (w.tau_le_iff menu future (w.tauR menu future)).mp (Nat.le_refl _)
  have lo := (exists_exact 0 (future ++ (w.b menu :: w.previous))).1
  apply Nat.le_antisymm
  · apply covers_iff.mp
    refine ⟨Nat.zero_le _,?_⟩
    intro k hk
    rcases List.mem_append.mp hk with f | g
    · exact hi.2 k f
    · rcases List.mem_cons.mp g with rfl | m
      · exact hi.1.1
      · exact hi.1.2 k m
  · apply (w.tau_le_iff menu future _).mpr
    exact ⟨⟨lo.2 _ (List.mem_append.mpr (.inr List.mem_cons_self)),
      fun k hk => lo.2 k (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hk)))⟩,
      fun k hk => lo.2 k (List.mem_append.mpr (.inl hk))⟩

variable {E S B X Act Out : Type} {M : PurposeStructure.Model S Act Out}

/-- 对每个相邻区块分别核查已形成的数值。窗口外的行不必给出计量。
    可换等价计量器。禁止使用另一个候选或另一轮投射来填中间缺项。 -/
inductive Metered (d : Law (Chain E)) (m : Act) (H : Nat) :
    Nat → List (Block Act) → Prop where
  | stop {i : Nat} {js : List (Block Act)} (atEnd : i = H) (rest : ∀ j ∈ js, H < j.stop) : Metered d m H i js
  | step {i : Nat} {j : Block Act} {js : List (Block Act)}
      (lo : i ≤ j.stop) (hi : j.stop ≤ H)
      (V : Meter) (f : Act → Rat)
      (formed : j.formed = some f)
      (read : f m = V.v (eventRows d i j.stop))
      (tail : Metered d m H j.stop js) : Metered d m H i (j :: js)

theorem beyond_zero (m : Act) (H : Nat) (js : List (Block Act))
    (rest : ∀ j ∈ js, H < j.stop) : sumTo H m js = 0 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have far := Nat.not_le_of_gt (rest j List.mem_cons_self)
    have tail := ih (fun k hk => rest k (List.mem_cons_of_mem _ hk))
    rw [sumTo,part,ite_eq_right far,tail,Rat.add_zero]

theorem telescopes {d : Law (Chain E)} {m : Act} {i H : Nat} {js : List (Block Act)}
    (run : Metered d m H i js) :
    sumTo H m js = mean d (fun C => Q C H) - mean d (fun C => Q C i) := by
  induction run with
  | @stop i js eq rest =>
    rw [beyond_zero m H js rest,eq]
    grind only
  | @step i j js lo hi V f formed read _ ih =>
    have head : amount j m = mean d (fun C => Q C j.stop) - mean d (fun C => Q C i) := by
      rw [← meter_reads_gain V d lo]
      simpa only [amount,formed] using read
    rw [sumTo,part,ite_eq_left hi,head,ih]
    grind only

variable (x : S) (r : PreviewRound S E B X Act) (v : Window Act)

structure Measured : Prop where
  clock : v.now = r.start ∧ v.B (M.present x) = r.start + r.length
  blocks : ∀ m, M.present x m →
    Metered (records r m) m (v.B (M.present x)) r.start v.rows

/-- 从局部事件读数得到旧接口的整段 Report，避免假定整段总和。 -/
theorem aligned (h : Measured (M := M) x r v) : Aligned (M := M) x r v := by
  refine ⟨h.clock,?_⟩
  intro m hm
  apply (report_iff r m _).mpr
  rw [telescopes (h.blocks m hm),h.clock.2]
  exact (meter_reads_gain r.meter (records r m) (Nat.le_add_right r.start r.length)).symm

/-- 共同前缀只按均值对齐。绝对总量在此处才识别为 Joint.total。 -/
theorem total_eq (h : Measured (M := M) x r v)
    {m : Act} (hm : M.present x m)
    (base : mean (records r m) (fun C => Q C r.start) = v.past) :
    v.q (v.B (M.present x)) m = Joint.total r m := by
  unfold Window.q Joint.total
  rw [telescopes (h.blocks m hm),h.clock.2,base,estimate_mean]
  unfold Joint.endRead
  grind only

/-- 按 D10 成败分类的投射。fail 不赋给所列候选以第二条事实历史。
    只有输入链确实枚举了正确物理域中的计量时，才能作物理解读。 -/
def prior (status : Act → Chain E → ATI.Quantity.Outcome) (m : Act) : Rat :=
  mean (records r m) (fun C => match status m C with
    | .failed => 0
    | .succeeded => Joint.endRead r C)

/-- 允许正概率失败行，只要其未门控的端点读数也为零。
    这是一项显式的充分条件，未从“事实历史中成功”外推到所有候选。 -/
def NoLostMass (status : Act → Chain E → ATI.Quantity.Outcome) (m : Act) : Prop :=
  ∀ z ∈ (records r m).rows, 0 < z.2 → status m z.1 = .failed → Joint.endRead r z.1 = 0

theorem prior_eq (status : Act → Chain E → ATI.Quantity.Outcome) (m : Act)
    (ok : NoLostMass r status m) : prior r status m = Joint.total r m := by
  unfold prior Joint.total
  rw [estimate_mean]
  unfold mean Coupling.E avg weighted
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp_apply]
  by_cases hp : z.2 = 0
  · rw [hp]; grind
  · have nn := (records r m).pos z hz
    have pos : 0 < z.2 := by grind only
    cases hh : status m z.1 with
    | failed => simp [ok z hz pos hh]
    | succeeded => rfl

theorem accumulated_nonneg (f : E → Rat) (p : E → Bool) (es : List E)
    (pos : ∀ e ∈ es, 0 < f e) : 0 ≤ accumulated f p es := by
  induction es with
  | nil => exact Rat.le_refl
  | cons e es ih =>
    have a := pos e List.mem_cons_self
    have b := ih (fun i hi => pos i (List.mem_cons_of_mem e hi))
    rw [accumulated]
    split <;> grind only

/-- 去掉非负的失败行不会增加均值。 -/
theorem prior_le (status : Act → Chain E → ATI.Quantity.Outcome) (m : Act) :
    prior r status m ≤ Joint.total r m := by
  unfold prior Joint.total
  rw [estimate_mean]
  apply ActionTransfer.monotone_rows _ _ _ (records r m).pos
  intro z _ _
  have h : 0 ≤ Joint.endRead r z.1 :=
    accumulated_nonneg _ _ _ z.1.positive
  cases status m z.1 with
  | failed => exact h
  | succeeded => exact Rat.le_refl

/-- 仅为排除劣势选择时，可以只检查实际发令项。无需断言所有候选都成功。 -/
theorem transfer_top (status : Act → Chain E → ATI.Quantity.Outcome)
    {c : Act} (top : GeneralChoice.Top (M.present x) (Joint.total r) c)
    (safe : NoLostMass r status c) :
    GeneralChoice.Top (M.present x) (prior r status) c := by
  refine ⟨top.1,?_⟩
  intro m hm
  rw [prior_eq r status c safe]
  have a := prior_le r status m
  have b := top.2 m hm
  grind only

#print axioms front_eq
#print axioms terminal
#print axioms aligned
#print axioms total_eq
#print axioms prior_eq
#print axioms transfer_top
end
end ATI.Reconstruction.HistoricalReversal.Process.ProjectedSpan
