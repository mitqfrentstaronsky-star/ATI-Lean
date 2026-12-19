import T19RevisionIff

/-!
# 同一信号下两份读数的合计修正

一次信号揭晓后，第一部分已结算，或仍按原读数器读条件表。
第二部分随信号结算成 z 或 0。两个部分在同一窗口，使用同一计量单位。
只审查第一部分不降、第二部分下降得更多的表，因此两种合计读数严格不同。
不规定两项之和等于整体的读数，不要求信号发生前后读数不变。

下列检验是对 O-FC 如何管到数值估计的一种解释，需单独辩护。证明中不预设
折回、单位换算、概率响应、期望公式、指示量校准或一般的读数可加性。
-/
namespace ATI.FourScore.Signal
open Origin Empirical Revision
variable {V : Reader}

/-- 同一信号的两种核验方式。结算时读物理事实，仍待估计时读条件表。 -/
inductive Report (V : Reader) : Profile → Profile → Rat → Rat → Prop
  | settled (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) : Report V (atom a) (atom b) a b
  | pending (X Y : Profile) (hx : Simple X) (hy : Simple Y) :
      Report V X Y (V.run (posterior (1/2) X Y false)) (V.run (posterior (1/2) X Y true))

theorem conditional {X Y : Profile} (hx : Simple X) (hy : Simple Y) :
    Report V X Y (V.run X) (V.run Y) := by
  have h := Report.pending (V := V) X Y hx hy
  simp only [bayes (by decide +kernel : (0:Rat) < 1/2) (by decide +kernel),
    Bool.false_eq_true,ite_true,ite_false] at h
  exact h

/-- 同一行的两项修正相加。没有把两种信号下的结果加在一起。 -/
def totalChange (V : Reader) (X Y : Profile) (u v z : Rat) (s : Bool) : Rat :=
  ((if s then v else u) - V.run (half X Y)) + ((if s then 0 else z) - pair V z 0)

/-- 只禁止在两个开放信号下都严格上修，或都严格下修。 -/
def Test (V : Reader) : Prop :=
  ∀ {X Y u v}, Report V X Y u v → u ≤ v → ∀ z : Rat, v-u < z →
    Balanced (totalChange V X Y u v z)

/-- 对照部分取 z 时，当前两个读数的和必须在两种事后合计值之间。 -/
theorem interval (h : Test V) {X Y : Profile} {u v z : Rat}
    (rep : Report V X Y u v) (le : u ≤ v) (lt : v-u < z) :
    v ≤ V.run (half X Y) + pair V 0 z ∧ V.run (half X Y) + pair V 0 z ≤ u+z := by
  obtain ⟨⟨i,lo⟩,⟨j,hi⟩⟩ := h rep le z lt
  unfold totalChange at lo hi
  rw [pair_comm V z 0] at lo hi
  cases i <;> cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] at lo hi <;>
    constructor <;> grind only

/-- 两张已结算表。差距严格不等，所以没有互补恒和测试。 -/
theorem cross (h : Test V) {d e : Rat} (hd : 0 ≤ d) (lt : d < e) :
    d ≤ pair V 0 d + pair V 0 e ∧ pair V 0 d + pair V 0 e ≤ e := by
  have a := interval (z := e) h (.settled 0 d Rat.le_refl hd) hd (by grind only)
  rw [Rat.zero_add] at a
  exact a

/-- 三份不同差距的交叉检验锁定两点读数。只取有限个有理数。 -/
theorem binary (h : Test V) (d : Rat) (hd : 0 ≤ d) : 2*pair V 0 d = d := by
  have bound (ε : Rat) (he : 0 < ε) :
      d-2*ε ≤ 2*pair V 0 d ∧ 2*pair V 0 d ≤ d+2*ε := by
    have x := cross (e := d+ε) h hd (by grind only)
    have y := cross (e := d+2*ε) h hd (by grind only)
    have z := cross (d := d+ε) (e := d+2*ε) h (by grind only) (by grind only)
    constructor <;> grind only
  by_cases lo : 2*pair V 0 d < d
  · have b := bound ((d-2*pair V 0 d)/3) (by grind)
    grind
  by_cases hi : d < 2*pair V 0 d
  · have b := bound ((2*pair V 0 d-d)/3) (by grind)
    grind
  grind only

/-- 事前读数由两项事后读数锁定。即使 u = v，也只测试 z > 0。 -/
theorem center (h : Test V) {X Y : Profile} {u v : Rat} (rep : Report V X Y u v)
    (le : u ≤ v) : V.run (half X Y) = (u+v)/2 := by
  have bound (ε : Rat) (he : 0 < ε) :
      u+v-ε ≤ 2*V.run (half X Y) ∧ 2*V.run (half X Y) ≤ u+v+ε := by
    have t := interval (z := v-u+ε) h rep le (by grind only)
    have b := binary h (v-u+ε) (by grind only)
    constructor <;> grind only
  let w := V.run (half X Y)
  by_cases lo : 2*w < u+v
  · have b := bound ((u+v-2*w)/2) (by grind)
    unfold w at *
    grind
  by_cases hi : u+v < 2*w
  · have b := bound ((2*w-u-v)/2) (by grind)
    unfold w at *
    grind
  unfold w at *
  grind

theorem sure (h : Test V) (a : Rat) (ha : 0 ≤ a) : V.run (atom a) = a := by
  have t := center h (.settled a a ha ha) Rat.le_refl
  have eq : half (atom a) (atom a) = atom a := by
    funext z
    unfold half
    grind
  rw [eq] at t
  grind

theorem halves (h : Test V) {X Y : Profile} (hx : Simple X) (hy : Simple Y) :
    V.run (half X Y) = (V.run X + V.run Y)/2 := by
  by_cases le : V.run X ≤ V.run Y
  · exact center h (conditional hx hy) le
  rw [half_comm,Rat.add_comm]
  exact center h (conditional hy hx) (by grind only)

theorem pairs (h : Test V) (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pair V a b = (a+b)/2 := by
  unfold pair
  rw [halves h (.one _ ha) (.one _ hb),sure h a ha,sure h b hb]

theorem four (h : Test V) : Four V where
  certain := sure h
  inside a b ha lt := by rw [pairs h a b ha (by grind only)]; constructor <;> grind
  shift a d ha hd := by
    rw [pairs h _ _ ha (by grind only),pairs h _ _ Rat.le_refl hd]
    grind
  twice d hd := by
    rw [pairs h _ _ Rat.le_refl (by grind only),pairs h _ _ Rat.le_refl hd]
    grind
  sub_half X Y Z hx hy hz e := by rw [halves h hx hz,halves h hy hz,e]

theorem three (h : Test V) :
    Fold.Fold V ∧ UnitChange V ∧ Fold.ProbabilityMatters V := by
  have f : Fold.Fold V := by
    intro X Y hx hy
    rw [halves h hx hy,pairs h _ _ (V.range _ hx) (V.range _ hy)]
  have u : UnitChange V := by
    intro a d ha hd
    rw [pairs h _ _ ha (by grind only),pairs h _ _ Rat.le_refl (by decide)]
    grind
  have a : Simple (atom 0) := .one _ Rat.le_refl
  have b : Simple (atom 1) := .one _ (by decide)
  refine ⟨f,u,atom 0,atom 1,1/4,3/4,a,b,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_⟩
  rw [mix_value (four h) a b (1/4) (by decide +kernel) (by decide +kernel),
    mix_value (four h) a b (3/4) (by decide +kernel) (by decide +kernel),
    sure h 0 Rat.le_refl,sure h 1 (by decide)]
  decide +kernel

/-- 由二元检验推广到所有有限非负有理表，未假设通用期望公式。 -/
theorem expected (h : Test V) (xs : Entries) (g : Good xs) :
    V.run (profile xs) = weighted xs := unique_value (four h) xs g

/-- 反向核对真实逻辑强度。 -/
theorem test_of_four (h : Four V) : Test V := by
  intro X Y u v rep le z lt
  have m : V.run (half X Y) = (u+v)/2 := by
    cases rep with
    | settled _ _ ha hb => exact midpoint h _ _ ha hb
    | pending X Y hx hy =>
      simp only [bayes (by decide +kernel : (0:Rat) < 1/2) (by decide +kernel),
        Bool.false_eq_true,ite_false,ite_true]
      exact average_half h hx hy
  refine ⟨⟨true,?_⟩,⟨false,?_⟩⟩ <;>
    simp only [totalChange,Bool.false_eq_true,ite_false,ite_true,m,
      midpoint h z 0 (by grind only) Rat.le_refl] <;> grind

theorem test_iff_three : Test V ↔ Fold.Fold V ∧ UnitChange V ∧ Fold.ProbabilityMatters V :=
  ⟨three,fun hh => test_of_four (Revision.four (exact_strength.mpr hh))⟩

theorem compatible : Test Witness.expected := test_of_four Witness.satisfies

/-- 6 或 9，加上同信号下的 4 或 0。两行实际合计为 10 或 9。
    最大读数器把两项读成 9 与 4，于是两种信号都会让合计向下修正。 -/
theorem max_fails_open :
    totalChange maxReader (atom 6) (atom 9) 6 9 4 false = -3 ∧
    totalChange maxReader (atom 6) (atom 9) 6 9 4 true = -4 ∧ ¬Test maxReader := by
  have a : maxReader.run (half (atom 6) (atom 9)) = 9 :=
    (max_pair (by decide : (0:Rat) ≤ 6) (by decide : (0:Rat) ≤ 9)).trans (by decide)
  have b : pair maxReader 4 0 = 4 :=
    (max_pair (by decide : (0:Rat) ≤ 4) Rat.le_refl).trans (by decide)
  have low : totalChange maxReader (atom 6) (atom 9) 6 9 4 false = -3 := by
    simp only [totalChange,Bool.false_eq_true,ite_false,a,b]
    decide +kernel
  have high : totalChange maxReader (atom 6) (atom 9) 6 9 4 true = -4 := by
    simp only [totalChange,ite_true,a,b]
    decide +kernel
  refine ⟨low,high,?_⟩
  intro h
  obtain ⟨j,hj⟩ := (h (.settled 6 9 (by decide) (by decide)) (by decide) 4 (by decide +kernel)).2
  cases j
  · rw [low] at hj; exact (by decide : ¬(0:Rat) ≤ -3) hj
  · rw [high] at hj; exact (by decide : ¬(0:Rat) ≤ -4) hj

#print axioms binary
#print axioms center
#print axioms three
#print axioms expected
#print axioms test_iff_three
end ATI.FourScore.Signal
