import Std

/-!
# 原单位评分的四项条件

固定一轮信息和窗口。Profile 只记录各目的量的概率质量，不记录分组树。
概率表只使用有理数。表中的量与评分均为非负有理数。
本文件不导入 ATI、D7、D24、计量器或任何期望唯一性定理。
-/
namespace ATI.FourScore

abbrev Profile := Rat → Rat

def atom (x : Rat) : Profile := fun z => if x = z then 1 else 0

/-- 第二张表的权重为 p。此处相加的是概率质量。 -/
def mixP (p : Rat) (X Y : Profile) : Profile :=
  fun z => (1-p)*X z + p*Y z

def half (X Y : Profile) : Profile := fun z => (X z + Y z)/2

inductive Simple : Profile → Prop where
  | one (x : Rat) (hx : 0 ≤ x) : Simple (atom x)
  | mix {X Y : Profile} (p : Rat) (hp : 0 ≤ p) (hu : p ≤ 1) :
      Simple X → Simple Y → Simple (mixP p X Y)

theorem half_ok {X Y : Profile} (hx : Simple X) (hy : Simple Y) :
    Simple (half X Y) := by
  have h : half X Y = mixP (1/2) X Y := by
    funext z
    unfold half mixP
    grind
  rw [h]
  exact .mix _ (by decide +kernel) (by decide +kernel) hx hy

theorem half_comm (X Y : Profile) : half X Y = half Y X := by
  funext z
  unfold half
  grind

/-- range 是类型范围。任意实作在未归一的表上如何运行与证明无关。 -/
structure Reader where
  run : Profile → Rat
  range : ∀ X, Simple X → 0 ≤ run X

def pair (V : Reader) (a b : Rat) := V.run (half (atom a) (atom b))

/-- 第一条拆为确定校准和严格响应。第二条只需平移 (0,d)。
第三条只需同步复制 (0,d)。第四条只要求等分混合时可以替换同分子表。 -/
structure Four (V : Reader) : Prop where
  certain : ∀ x : Rat, 0 ≤ x → V.run (atom x) = x
  inside : ∀ a b : Rat, 0 ≤ a → a < b → a < pair V a b ∧ pair V a b < b
  shift : ∀ c d : Rat, 0 ≤ c → 0 ≤ d → pair V c (c+d) = c + pair V 0 d
  twice : ∀ d : Rat, 0 ≤ d → pair V 0 (2*d) = 2*pair V 0 d
  sub_half : ∀ X Y Z, Simple X → Simple Y → Simple Z → V.run X = V.run Y →
    V.run (half X Z) = V.run (half Y Z)

variable {V : Reader}

theorem pair_comm (V : Reader) (x y : Rat) : pair V x y = pair V y x :=
  congrArg V.run (half_comm _ _)

theorem same (h : Four V) (x : Rat) (hx : 0 ≤ x) : pair V x x = x := by
  have e : half (atom x) (atom x) = atom x := by
    funext z
    unfold half
    grind
  unfold pair
  rw [e,h.certain x hx]

/-- 从同分替换推导递归，并未指定外层运算的数值公式。 -/
theorem recurse (h : Four V) {X Y : Profile} (hx : Simple X) (hy : Simple Y) :
    V.run (half X Y) = pair V (V.run X) (V.run Y) := by
  have a := V.range X hx
  have b := V.range Y hy
  unfold pair
  rw [h.sub_half X (atom (V.run X)) Y hx (.one _ a) hy (h.certain _ a).symm]
  rw [half_comm (atom (V.run X)) Y]
  rw [h.sub_half Y (atom (V.run Y)) (atom (V.run X)) hy (.one _ b) (.one _ a)
    (h.certain _ b).symm, half_comm (atom (V.run Y)) (atom (V.run X))]

/-- 同一张四格表，两个分组的质量函数逐点相同。 -/
theorem regroup (A B C D : Profile) :
    half (half A B) (half C D) = half (half A D) (half B C) := by
  funext z
  simp only [half]
  grind

theorem four_cells (h : Four V) (d : Rat) (hd : 0 ≤ d) :
    2 * pair V 0 d = d := by
  have hz : Simple (atom 0) := .one _ (by decide +kernel)
  have hx : Simple (atom d) := .one _ hd
  have hy : Simple (atom (2*d)) := .one _ (by grind only)
  have eq := congrArg V.run (regroup (atom 0) (atom d) (atom d) (atom (2*d)))
  rw [recurse h (half_ok hz hx) (half_ok hx hy),
      recurse h (half_ok hz hy) (half_ok hx hx)] at eq
  let r := pair V 0 d
  have hr : 0 ≤ r := V.range _ (half_ok hz hx)
  have step : pair V d (2*d) = d+r := by
    rw [show 2*d = d+d by grind only, h.shift d d hd hd]
  change pair V r (pair V d (2*d)) = pair V (pair V 0 (2*d)) (pair V d d) at eq
  rw [step, show d+r = r+d by grind only, h.shift r d hr hd,h.twice d hd,same h d hd] at eq
  change r+r = pair V (2*r) d at eq
  change 2*r = d
  by_cases lt : 2*r < d
  · have lo := (h.inside (2*r) d (by grind only) lt).1
    grind only
  by_cases gt : d < 2*r
  · have hi := (h.inside d (2*r) hd gt).2
    rw [pair_comm V d (2*r)] at hi
    grind only
  grind only

theorem midpoint (h : Four V) (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pair V a b = (a+b)/2 := by
  have ordered (x y : Rat) (hx : 0 ≤ x) (le : x ≤ y) : pair V x y = (x+y)/2 := by
    have hd : 0 ≤ y-x := by grind only
    have t := h.shift x (y-x) hx hd
    rw [show x+(y-x) = y by grind only] at t
    have m := four_cells h (y-x) hd
    grind
  by_cases le : a ≤ b
  · exact ordered a b ha le
  rw [pair_comm, show a+b = b+a by grind only]
  exact ordered b a hb (by grind only)

theorem average_half (h : Four V) {X Y : Profile} (hx : Simple X) (hy : Simple Y) :
    V.run (half X Y) = (V.run X + V.run Y)/2 :=
  (recurse h hx hy).trans (midpoint h _ _ (V.range _ hx) (V.range _ hy))

/- 在闭区间 [0,1] 中证明有理插值。整个过程中没有负概率或超单位概率。 -/
private theorem cast_step (n : Nat) : ((n+1 : Nat) : Rat) = n+1 := by
  rw [Rat.natCast_add]
  rfl

private theorem nat_nn (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih => rw [cast_step]; grind only

private theorem copies (g : Rat → Rat) (zero : g 0 = 0)
    (step : ∀ a b : Rat, 0 ≤ a → 0 ≤ b → a+b ≤ 1 → g (a+b) = g a + g b)
    (u : Rat) (hu : 0 ≤ u) (n : Nat) (limit : u*n ≤ 1) :
    g (u*n) = g u * n := by
  induction n with
  | zero =>
    change g (u*0) = g u * 0
    rw [Rat.mul_zero,zero,Rat.mul_zero]
  | succ n ih =>
    have e : u*((n+1 : Nat) : Rat) = u*n+u := by
      rw [cast_step,Rat.mul_add,Rat.mul_one]
    rw [e] at limit
    have prev := ih (by grind only)
    rw [e, step _ _ (Rat.mul_nonneg hu (nat_nn n)) hu limit, prev, cast_step]
    grind

private theorem line (g : Rat → Rat) (zero : g 0 = 0)
    (step : ∀ a b : Rat, 0 ≤ a → 0 ≤ b → a+b ≤ 1 → g (a+b) = g a + g b)
    (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) : g p = p * g 1 := by
  have nz : (p.den : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp p.den_nz
  have e := Rat.num_divInt_den p
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at e
  have prod : p*p.den = (p.num : Rat) :=
    (congrArg (fun v : Rat => v * p.den) e.symm).trans (Rat.div_mul_cancel nz)
  let u : Rat := 1 / p.den
  have unit : u * p.den = 1 := Rat.div_mul_cancel nz
  have hu : 0 ≤ u := by
    apply Classical.byContradiction
    intro h
    have bad := Rat.mul_nonneg (show 0 ≤ -u by grind only) (nat_nn p.den)
    rw [Rat.neg_mul,unit] at bad
    grind only
  have part : u * p.num.toNat = p := by
    rw [← Rat.intCast_natCast p.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr lo), ← prod]
    calc
      u * (p * p.den) = (u * p.den) * p := by grind
      _ = p := by rw [unit,Rat.one_mul]
  have m := copies g zero step u hu p.num.toNat (by rw [part]; exact hi)
  have n := copies g zero step u hu p.den (by rw [unit]; exact Rat.le_refl)
  rw [part] at m
  rw [unit] at n
  rw [m,n]
  calc
    g u * p.num.toNat = (u * p.den) * (g u * p.num.toNat) := by rw [unit,Rat.one_mul]
    _ = (u * p.num.toNat) * (g u * p.den) := by grind
    _ = p * (g u * p.den) := by rw [part]

theorem mix_value (h : Four V) {X Y : Profile} (hx : Simple X) (hy : Simple Y)
    (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) :
    V.run (mixP p X Y) = (1-p)*V.run X + p*V.run Y := by
  let g := fun t => V.run (mixP t X Y) - V.run X
  have bottom : mixP 0 X Y = X := by funext z; unfold mixP; grind
  have top : mixP 1 X Y = Y := by funext z; unfold mixP; grind
  have zero : g 0 = 0 := by unfold g; rw [bottom]; grind only
  have step (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) (l : a+b ≤ 1) :
      g (a+b) = g a + g b := by
    have eq : half (mixP a X Y) (mixP b X Y) = half X (mixP (a+b) X Y) := by
      funext z
      simp only [half,mixP]
      grind
    have s := congrArg V.run eq
    rw [average_half h (.mix a ha (by grind only) hx hy)
          (.mix b hb (by grind only) hx hy),
        average_half h hx (.mix (a+b) (by grind only) l hx hy)] at s
    unfold g
    grind
  have e := line g zero step p lo hi
  unfold g at e
  rw [top] at e
  grind

/- 任意有限表。每行先写概率，再写目的量，与 T19Closure.Rows 同序。 -/
abbrev Entries := List (Rat × Rat)
def mass (xs : Entries) : Rat := (xs.map Prod.fst).sum
def profile (xs : Entries) : Profile := fun z =>
  ((xs.filter fun a => a.2 == z).map Prod.fst).sum
def weighted (xs : Entries) : Rat := (xs.map fun a => a.1 * a.2).sum
def Good (xs : Entries) : Prop :=
  mass xs = 1 ∧ ∀ a ∈ xs, 0 ≤ a.1 ∧ 0 ≤ a.2

theorem profile_cons (p a : Rat) (xs : Entries) (z : Rat) :
    profile ((p,a)::xs) z = p * atom a z + profile xs z := by
  by_cases e : a = z
  · subst a
    simp [profile,atom,Rat.mul_one]
  · simp [profile,atom,e,Rat.mul_zero,Rat.zero_add]

private theorem ratio {p q : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ t*(p+q) = q := by
  by_cases e : p+q = 0
  · exact ⟨0, Rat.le_refl, by decide +kernel, by grind⟩
  have pos : 0 < p+q := by grind only
  let t := q/(p+q)
  have eq : t*(p+q) = q := Rat.div_mul_cancel e
  refine ⟨t,?_,?_,eq⟩
  · apply Classical.byContradiction
    intro h
    have l := Rat.mul_lt_mul_of_pos_right (show t < 0 by grind only) pos
    rw [eq,Rat.zero_mul] at l
    grind only
  · apply Classical.byContradiction
    intro h
    have l := Rat.mul_lt_mul_of_pos_right (show 1 < t by grind only) pos
    rw [eq,Rat.one_mul] at l
    grind only

private theorem combine (p q t a b c : Rat) (e : t*(p+q) = q) :
    p*a + (q*b + c) = (1-t)*((p+q)*a+c) + t*((p+q)*b+c) := by
  have s : (1-t)*(p+q) = p := by grind
  calc
    p*a + (q*b + c) = ((1-t)*(p+q))*a + ((t*(p+q))*b + c) := by rw [s,e]
    _ = (1-t)*((p+q)*a+c) + t*((p+q)*b+c) := by grind

/-- 分别把前两行的全部质量放在 a 和 b 上，构成两张较短的归一化表。
按 q/(p+q) 混合即可复原原表。两行质量均为零时允许取 t=0。 -/
theorem finite_table (h : Four V) (xs : Entries) (good : Good xs) :
    Simple (profile xs) ∧ V.run (profile xs) = weighted xs := by
  suffices ∀ n : Nat, ∀ ys : Entries, ys.length ≤ n → Good ys →
      Simple (profile ys) ∧ V.run (profile ys) = weighted ys from
    this _ xs (Nat.le_refl _) good
  intro n
  induction n with
  | zero =>
    intro ys len valid
    have nil : ys = [] := List.length_eq_zero_iff.mp (by omega)
    subst ys
    have k := valid.1
    change (0 : Rat) = 1 at k
    contradiction
  | succ n ih =>
    intro ys len valid
    obtain ⟨norm,nn⟩ := valid
    cases ys with
    | nil =>
      change (0 : Rat) = 1 at norm
      contradiction
    | cons z tail =>
      obtain ⟨p,a⟩ := z
      have hp : 0 ≤ p ∧ 0 ≤ a := nn (p,a) List.mem_cons_self
      cases tail with
      | nil =>
        change p+0 = 1 at norm
        have e : p = 1 := by grind only
        subst p
        have singleton : profile [(1,a)] = atom a := by
          funext z
          rw [profile_cons]
          change 1 * atom a z + 0 = atom a z
          grind
        rw [singleton,h.certain a hp.2]
        exact ⟨.one _ hp.2,by change a = 1*a+0; grind⟩
      | cons z zs =>
        obtain ⟨q,b⟩ := z
        have hq : 0 ≤ q ∧ 0 ≤ b := nn (q,b) (List.mem_cons_of_mem _ List.mem_cons_self)
        change p + (q + mass zs) = 1 at norm
        have shorter (x : Rat) (hx : 0 ≤ x) : Good ((p+q,x)::zs) := by
          constructor
          · change (p+q) + mass zs = 1
            grind only
          · intro y hy
            rcases List.mem_cons.mp hy with eq|mem
            · subst y
              exact ⟨show 0 ≤ p+q by grind only,hx⟩
            · exact nn y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
        simp only [List.length_cons] at len
        obtain ⟨A,va⟩ := ih ((p+q,a)::zs) (by simp only [List.length_cons]; omega) (shorter a hp.2)
        obtain ⟨B,vb⟩ := ih ((p+q,b)::zs) (by simp only [List.length_cons]; omega) (shorter b hq.2)
        obtain ⟨t,lo,hi,eq⟩ := ratio hp.1 hq.1
        have e : profile ((p,a)::(q,b)::zs) =
            mixP t (profile ((p+q,a)::zs)) (profile ((p+q,b)::zs)) := by
          funext z
          simp only [mixP,profile_cons]
          exact combine p q t (atom a z) (atom b z) (profile zs z) eq
        rw [e,mix_value h A B t lo hi,va,vb]
        exact ⟨.mix t lo hi A B,(combine p q t a b (weighted zs) eq).symm⟩

theorem unique_value (h : Four V) (xs : Entries) (good : Good xs) :
    V.run (profile xs) = weighted xs :=
  (finite_table h xs good).2

theorem six_fifteen (h : Four V) : pair V 6 15 = 21/2 :=
  (midpoint h 6 15 (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)

#print axioms four_cells
#print axioms midpoint
#print axioms mix_value
#print axioms unique_value
#print axioms six_fifteen
end ATI.FourScore
