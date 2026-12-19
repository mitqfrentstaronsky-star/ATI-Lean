import FoldReduction

/-!
D22 / L-OS / D25 的有限二元信号特例，及两项另需辩护的读数检验。
这里不使用 D24 中的期望等式或 L-MC 两项。比较的是同一信号前后的修正，
不涉及手段选择、选中项、事实全量或两个物理世界。
-/
namespace ATI.FourScore.Revision
open Origin Empirical
variable {V : Reader}

/-- p 是信号为 true 的概率。X、Y 是收到相应信号后对同一量的条件表。 -/
def prob (p : Rat) (s : Bool) := if s then p else 1-p
def joint (p : Rat) (X Y : Profile) (s : Bool) : Profile :=
  fun z => prob p s * (if s then Y z else X z)
def posterior (p : Rat) (X Y : Profile) (s : Bool) : Profile :=
  fun z => joint p X Y s z / prob p s

theorem open_support {p : Rat} (lo : 0 < p) (hi : p < 1) (s : Bool) :
    0 < prob p s ∧ prob p s < 1 := by
  unfold prob
  split <;> constructor <;> grind only

theorem marginal (p : Rat) (X Y : Profile) (z : Rat) :
    joint p X Y false z + joint p X Y true z = mixP p X Y z := rfl

theorem bayes {p : Rat} (lo : 0 < p) (hi : p < 1) (X Y : Profile) (s : Bool) :
    posterior p X Y s = if s then Y else X := by
  have ne : prob p s ≠ 0 := Rat.ne_of_gt (open_support lo hi s).1
  funext z
  unfold posterior joint
  rw [Rat.mul_comm,Rat.mul_div_cancel ne]
  split <;> rfl

/-- 事后新读数减去事前旧读数。信号不改变被估计的物理量或计量单位。 -/
def changeAt (V : Reader) (X Y : Profile) (s : Bool) : Rat :=
  V.run (posterior (1/2) X Y s) - V.run (half X Y)

/-- 对照记录只在同一信号的第二格产生 z，信号一到其值便已确定。
    pair V 0 z 完全未知。k 只取 1 或 2。 -/
def diff (V : Reader) (X Y : Profile) (k z : Rat) (s : Bool) :=
  changeAt V X Y s - k * ((if s then z else 0) - pair V 0 z)

def straddle (a b : Rat) : Prop := (a ≤ 0 ∨ b ≤ 0) ∧ (0 ≤ a ∨ 0 ≤ b)
def opposite (a b : Rat) : Prop := (a < 0 ∨ b < 0) ∧ (0 < a ∨ 0 < b)

theorem before (X Y : Profile) (k z : Rat) :
    diff V X Y k z false = V.run X - V.run (half X Y) + k * pair V 0 z := by
  unfold diff changeAt
  rw [bayes (by decide +kernel : (0:Rat) < 1/2) (by decide +kernel)]
  simp
  <;> grind

theorem after (X Y : Profile) (k z : Rat) :
    diff V X Y k z true = V.run Y - V.run (half X Y) - k * (z - pair V 0 z) := by
  unfold diff changeAt
  rw [bayes (by decide +kernel : (0:Rat) < 1/2) (by decide +kernel)]
  rfl

/-- O-FC 的确定值检验。 -/
def Sure (V : Reader) : Prop :=
  ∀ a : Rat, 0 ≤ a → Balanced (fun _ : Unit => a - V.run (atom a))

/-- 新的相对修正检验。刻意不测试两种条件读数差恰好等于 k*z 的情形。
    只禁止两个信号下相对修正都严格同号，不要求它们等大。 -/
def Relative (V : Reader) : Prop :=
  ∀ X Y, Simple X → Simple Y → ∀ k z : Rat, (k = 1 ∨ k = 2) → 0 < z →
    V.run Y - V.run X ≠ k*z →
    straddle (diff V X Y k z false) (diff V X Y k z true)

theorem certain (s : Sure V) (a : Rat) (ha : 0 ≤ a) : V.run (atom a) = a := by
  obtain ⟨⟨_,l⟩,⟨_,u⟩⟩ := s a ha
  grind only

/-- 把对照量设为 d+ε，只测试未来修正差不相等的情形。 -/
theorem bracket (r : Relative V) {X Y : Profile} (hx : Simple X) (hy : Simple Y)
    {k d : Rat} (hk : k = 1 ∨ k = 2) (hd : 0 ≤ d)
    (gap : V.run Y = V.run X + k*d) (ε : Rat) (hε : 0 < ε) :
    0 ≤ V.run X - V.run (half X Y) + k * pair V 0 (d+ε) ∧
    V.run X - V.run (half X Y) + k * pair V 0 (d+ε) ≤ k*ε := by
  have ne : V.run Y - V.run X ≠ k*(d+ε) := by rcases hk with rfl|rfl <;> grind
  have t := r X Y hx hy k (d+ε) hk (by grind only) ne
  rw [before,after] at t
  unfold straddle at t
  rcases hk with rfl|rfl <;> grind

/-- 两个误差区间压到同一点。ε 只取一个与假设偏差相关的正有理数。
    无须连续性，也没有对恰好同差的两份报告提出检验。 -/
theorem translate (s : Sure V) (r : Relative V) {X Y : Profile}
    (hx : Simple X) (hy : Simple Y) {k d : Rat} (hk : k = 1 ∨ k = 2) (hd : 0 ≤ d)
    (gap : V.run Y = V.run X + k*d) :
    V.run (half X Y) = V.run X + k * pair V 0 d := by
  have bound (ε : Rat) (e : 0 < ε) :
      - (k*ε) ≤ V.run (half X Y) - (V.run X + k*pair V 0 d) ∧
      V.run (half X Y) - (V.run X + k*pair V 0 d) ≤ k*ε := by
    have x := bracket r hx hy hk hd gap ε e
    have y := bracket (k := 1) r (.one 0 Rat.le_refl) (.one d hd) (Or.inl rfl) hd
      (by rw [certain s 0 Rat.le_refl,certain s d hd]; grind) ε e
    rw [certain s 0 Rat.le_refl] at y
    change 0 ≤ 0 - pair V 0 d + 1 * pair V 0 (d+ε) ∧
      0 - pair V 0 d + 1 * pair V 0 (d+ε) ≤ 1*ε at y
    rcases hk with rfl|rfl <;> grind
  by_cases h : V.run (half X Y) = V.run X + k * pair V 0 d
  · exact h
  rcases (show V.run (half X Y) < V.run X + k * pair V 0 d ∨
    V.run X + k * pair V 0 d < V.run (half X Y) by grind only) with l|l
  · have b := bound ((V.run X + k*pair V 0 d - V.run (half X Y))/3) (by grind)
    rcases hk with rfl|rfl <;> grind
  · have b := bound ((V.run (half X Y) - (V.run X + k*pair V 0 d))/3) (by grind)
    rcases hk with rfl|rfl <;> grind

theorem shift (s : Sure V) (r : Relative V) (a d : Rat) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    pair V a (a+d) = a + pair V 0 d := by
  have hab : 0 ≤ a+d := by grind only
  have t := translate (k := 1) s r (.one a ha) (.one (a+d) hab) (Or.inl rfl)
    hd (by rw [certain s _ ha,certain s _ hab]; grind)
  rw [certain s _ ha,Rat.one_mul] at t
  exact t

theorem twice (s : Sure V) (r : Relative V) (d : Rat) (hd : 0 ≤ d) :
    pair V 0 (2*d) = 2 * pair V 0 d := by
  have h : 0 ≤ 2*d := by grind only
  have t := translate (k := 2) s r (.one 0 Rat.le_refl) (.one (2*d) h)
    (Or.inr rfl) hd (by rw [certain s _ Rat.le_refl,certain s _ h]; grind)
  rw [certain s _ Rat.le_refl,Rat.zero_add] at t
  exact t

theorem folded (s : Sure V) (r : Relative V) : Fold.Fold V := by
  have f {X Y : Profile} (hx : Simple X) (hy : Simple Y) (le : V.run X ≤ V.run Y) :
      V.run (half X Y) = pair V (V.run X) (V.run Y) := by
    have hd : 0 ≤ V.run Y - V.run X := by grind only
    have eq : V.run X + (V.run Y - V.run X) = V.run Y := by grind only
    have t := translate (k := 1) s r hx hy (Or.inl rfl)
      hd (by grind)
    have sh := shift s r _ _ (V.range _ hx) hd
    rw [eq] at sh
    rw [t,Rat.one_mul,sh]
  intro X Y hx hy
  by_cases le : V.run X ≤ V.run Y
  · exact f hx hy le
  rw [half_comm,pair_comm]
  exact f hy hx (by grind only)

/-- 相邻对照量的读数变化在零与实际增加量之间。 -/
theorem probe_bounds (s : Sure V) (r : Relative V) {x y : Rat} (hx : 0 ≤ x) (le : x ≤ y) :
    pair V 0 x ≤ pair V 0 y ∧ pair V 0 y - pair V 0 x ≤ y-x := by
  rcases Rat.le_iff_lt_or_eq.mp le with lt | eq
  · have b := bracket (k := 1) r (.one 0 Rat.le_refl) (.one x hx) (Or.inl rfl) hx
      (by rw [certain s _ Rat.le_refl,certain s _ hx]; grind) (y-x) (by grind only)
    rw [show x+(y-x) = y by grind only,certain s _ Rat.le_refl] at b
    unfold pair at *
    constructor <;> grind
  · rw [eq]; constructor <;> grind only

private theorem copies_bound (d x : Rat) (hd : 0 < d) : ∃ n : Nat, x ≤ (n:Rat) * d := by
  let a := (x/d).ceil
  have l : x/d ≤ (a : Rat) := Rat.le_ceil
  have m : (a : Rat) ≤ (a.toNat : Rat) := by
    rw [← Rat.intCast_natCast]
    exact Rat.intCast_le_intCast.mpr (by omega)
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans l m) (Rat.le_of_lt hd)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)] at h
  exact ⟨_,h⟩

/-- 对非负范围内单调且倍增的函数，在一个正点取零就处处取零。 -/
private theorem spread (g : Rat → Rat) (zero : g 0 = 0)
    (mono : ∀ a b, 0 ≤ a → a ≤ b → g a ≤ g b)
    (dbl : ∀ a, 0 ≤ a → g (2*a) = 2*g a)
    (d : Rat) (hd : 0 < d) (hit : g d = 0) (x : Rat) (hx : 0 ≤ x) : g x = 0 := by
  have grow (n : Nat) : ∃ y : Rat, (n:Rat)*d ≤ y ∧ g y = 0 := by
    induction n with
    | zero => exact ⟨d,by simp; grind only,hit⟩
    | succ n ih =>
      obtain ⟨y,hy,gy⟩ := ih
      have l := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt hd)
      rw [Rat.natCast_add]
      change ∃ y : Rat, ((n:Rat)+1)*d ≤ y ∧ g y = 0
      rw [Rat.add_mul,Rat.one_mul]
      by_cases le : d ≤ y
      · exact ⟨2*y,by grind only,by rw [dbl y (by grind only),gy,Rat.mul_zero]⟩
      · exact ⟨2*d,by grind only,by rw [dbl d (by grind only),hit,Rat.mul_zero]⟩
  obtain ⟨n,hn⟩ := copies_bound d x hd
  obtain ⟨y,hy,gy⟩ := grow n
  have l := mono 0 x Rat.le_refl hx
  have u := mono x y hx (Rat.le_trans hn hy)
  grind only

theorem poles (s : Sure V) (r : Relative V) :
    (∀ d : Rat, 0 ≤ d → pair V 0 d = 0) ∨
    (∀ d : Rat, 0 ≤ d → pair V 0 d = d) ∨
    (∀ d : Rat, 0 < d → 0 < pair V 0 d ∧ pair V 0 d < d) := by
  have z : pair V 0 0 = 0 := by
    have h := twice s r 0 Rat.le_refl
    rw [Rat.mul_zero] at h
    grind only
  by_cases l : ∃ d : Rat, 0 < d ∧ pair V 0 d = 0
  · obtain ⟨d,hd,t⟩ := l
    exact Or.inl (spread (fun x => pair V 0 x) z
      (fun _ _ ha le => (probe_bounds s r ha le).1) (twice s r) d hd t)
  right
  by_cases u : ∃ d : Rat, 0 < d ∧ pair V 0 d = d
  · obtain ⟨d,hd,t⟩ := u
    left
    intro x hx
    have h := spread (fun y => y - pair V 0 y) (by rw [z]; grind only)
      (fun a b ha le => by have := (probe_bounds s r ha le).2; grind only)
      (fun a ha => by rw [twice s r a ha]; grind) d hd (by rw [t]; grind only) x hx
    grind only
  right
  intro d hd
  have b := probe_bounds s r (x := 0) Rat.le_refl (Rat.le_of_lt hd)
  have nl : pair V 0 d ≠ 0 := fun h => l ⟨d,hd,h⟩
  have nu : pair V 0 d ≠ d := fun h => u ⟨d,hd,h⟩
  constructor <;> grind only

theorem four_of_interior (s : Sure V) (r : Relative V)
    (i : ∀ d : Rat, 0 < d → 0 < pair V 0 d ∧ pair V 0 d < d) : Four V where
  certain := certain s
  inside a b ha lt := by
    have t := i (b-a) (by grind only)
    have e := shift s r a (b-a) ha (by grind only)
    rw [show a+(b-a) = b by grind only] at e
    constructor <;> grind only
  shift := shift s r
  twice := twice s r
  sub_half X Y Z hx hy hz e := by
    rw [folded s r X Z hx hz,folded s r Y Z hy hz,e]

/-- 单位换算甚至不需要排除两个端点读数器。 -/
theorem units (s : Sure V) (r : Relative V) : UnitChange V := by
  intro a d ha hd
  rcases poles s r with low | high | i
  · rw [shift s r a d ha hd,low d hd,low 1 (by decide),Rat.mul_zero]
  · rw [shift s r a d ha hd,high d hd,high 1 (by decide),Rat.mul_one]
  · have h := four_of_interior s r i
    rw [midpoint h _ _ ha (by grind only),midpoint h _ _ Rat.le_refl (by decide)]
    grind

#print axioms folded
#print axioms units
end ATI.FourScore.Revision
