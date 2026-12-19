import V3.T19FourScore

/-!
# 从严格分支判断的不反转到等分递归
不假设同分可替换，也不假设正概率的非零表一定得正分。
V 用原单位并只看已形成的分布。新假设都列在 Tests 和 Local 中。
-/
namespace ATI.FourScore.Origin

variable {V : Reader} {X Y Z : Profile}

/-- 原量的确定校准。在任一确定的共同另一支下，确定改进仍严格。
两个变换只测试原先有严格胜负的赌局与确定项，不要求变换后仍严格。 -/
structure Tests (V : Reader) : Prop where
  unit : ∀ a : Rat, 0 ≤ a → V.run (atom a) = a
  oneGain : ∀ a b z : Rat, 0 ≤ a → a < b → 0 ≤ z → pair V a z < pair V b z
  plusTest : ∀ c d a : Rat, 0 ≤ c → 0 ≤ d → 0 ≤ a →
    (a < pair V 0 d → c+a ≤ pair V c (c+d)) ∧
    (pair V 0 d < a → pair V c (c+d) ≤ c+a)
  copyTest : ∀ d a : Rat, 0 ≤ d → 0 ≤ a →
    (a < pair V 0 d → 2*a ≤ pair V 0 (2*d)) ∧
    (pair V 0 d < a → pair V 0 (2*d) ≤ 2*a)

/-- 局部严格胜出，整个计划至少不差。只测试与确定项的严格比较，不涵盖局部平局。 -/
def Local (V : Reader) : Prop :=
  ∀ X Z a, Simple X → Simple Z → 0 ≤ a →
    (V.run X < a → V.run (half X Z) ≤ V.run (half (atom a) Z)) ∧
    (a < V.run X → V.run (half (atom a) Z) ≤ V.run (half X Z))

theorem diagonal (h : Tests V) (a : Rat) (ha : 0 ≤ a) : pair V a a = a := by
  have e : half (atom a) (atom a) = atom a := by
    funext z
    unfold half
    grind
  unfold pair
  rw [e,h.unit a ha]

theorem interior (h : Tests V) (a b : Rat) (ha : 0 ≤ a) (lt : a < b) :
    a < pair V a b ∧ pair V a b < b := by
  have l := h.oneGain a b a ha lt ha
  have u := h.oneGain a b b ha lt (by grind only)
  rw [diagonal h a ha,pair_comm V b a] at l
  rw [diagonal h b (by grind only)] at u
  exact ⟨l,u⟩

private theorem pair_nn (V : Reader) (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ pair V a b := V.range _ (half_ok (.one _ ha) (.one _ hb))

theorem translate (h : Tests V) (c d : Rat) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    pair V c (c+d) = c + pair V 0 d := by
  have nn := pair_nn V 0 d (by decide +kernel) hd
  have low : c ≤ pair V c (c+d) := by
    by_cases e : d = 0
    · rw [e,Rat.add_zero,diagonal h c hc] <;> exact Rat.le_refl
    have j := (interior h c (c+d) hc (by grind only)).1
    grind only
  let a := (pair V c (c+d) - c + pair V 0 d)/2
  have pos : 0 ≤ a := by unfold a; grind
  obtain ⟨l,u⟩ := h.plusTest c d a hc hd pos
  unfold a at l u
  grind

theorem double (h : Tests V) (d : Rat) (hd : 0 ≤ d) :
    pair V 0 (2*d) = 2 * pair V 0 d := by
  have nn := pair_nn V 0 d (by decide +kernel) hd
  have nb := pair_nn V 0 (2*d) (by decide +kernel) (by grind only)
  let a := (pair V 0 (2*d)/2 + pair V 0 d)/2
  have pos : 0 ≤ a := by unfold a; grind
  obtain ⟨l,u⟩ := h.copyTest d a hd pos
  unfold a at l u
  grind

theorem both_shift (h : Tests V) (a b e : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) : pair V (a+e) (b+e) = pair V a b + e := by
  have ordered (x y : Rat) (hx : 0 ≤ x) (le : x ≤ y) :
      pair V (x+e) (y+e) = pair V x y + e := by
    have k := translate h (x+e) (y-x) (by grind only) (by grind only)
    have j := translate h x (y-x) hx (by grind only)
    rw [show x+e+(y-x) = y+e by grind only] at k
    rw [show x+(y-x) = y by grind only] at j
    grind only
  by_cases le : a ≤ b
  · exact ordered a b ha le
  rw [pair_comm V (a+e) (b+e),pair_comm V a b]
  exact ordered b a hb (by grind only)

private theorem mono (h : Tests V) {a b c d : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ac : a ≤ c) (bd : b ≤ d) : pair V a b ≤ pair V c d := by
  have step (x y z : Rat) (hx : 0 ≤ x) (hz : 0 ≤ z) (xy : x ≤ y) :
      pair V x z ≤ pair V y z := by
    by_cases e : x = y
    · rw [e] <;> exact Rat.le_refl
    have := h.oneGain x y z hx (by grind only) hz
    grind only
  have j := step a c b ha hb ac
  have k := step b d c hb (by grind only) bd
  rw [pair_comm V b c,pair_comm V d c] at k
  grind only

/-- 不论零分表是否唯一，先得到上界。 -/
theorem upper (h : Tests V) (localOK : Local V) (hx : Simple X) (hy : Simple Y) :
    V.run (half X Y) ≤ pair V (V.run X) (V.run Y) := by
  apply Classical.byContradiction
  intro no
  let e := (V.run (half X Y) - pair V (V.run X) (V.run Y))/2
  have pos : 0 < e := by unfold e; grind
  have ax := V.range X hx
  have ay := V.range Y hy
  have a : 0 ≤ V.run X+e := by grind only
  have b : 0 ≤ V.run Y+e := by grind only
  have l := (localOK X Y _ hx hy a).1 (by grind only)
  have u := (localOK Y _ _ hy (.one _ a) b).1 (by grind only)
  rw [half_comm Y _,half_comm (atom (V.run Y+e)) _] at u
  change _ ≤ pair V (V.run X+e) (V.run Y+e) at u
  rw [both_shift h _ _ e ax ay (by grind only)] at u
  unfold e at l u
  grind

/-- 只在归纳过程中使用。它最终会对全部 Simple 表成立。 -/
def Regular (V : Reader) (X : Profile) := 0 < V.run X ∨ X = atom 0

private def floorAt (a e : Rat) := if a ≤ e then 0 else a-e

private theorem lower_one (h : Tests V) (localOK : Local V)
    (hx : Simple X) (hy : Simple Y) (rx : Regular V X) {e : Rat} (he : 0 < e) :
    V.run (half (atom (floorAt (V.run X) e)) Y) ≤ V.run (half X Y) := by
  rcases rx with pos | rfl
  · have nn : 0 ≤ floorAt (V.run X) e := by unfold floorAt; split <;> grind only
    apply (localOK X Y _ hx hy nn).2
    unfold floorAt
    split <;> grind only
  · have eq : floorAt (V.run (atom 0)) e = 0 := by
      rw [h.unit 0 (by decide +kernel)]
      unfold floorAt
      split <;> grind only
    rw [eq] <;> exact Rat.le_refl

theorem on_regular (h : Tests V) (localOK : Local V) (hx : Simple X) (hy : Simple Y)
    (rx : Regular V X) (ry : Regular V Y) :
    V.run (half X Y) = pair V (V.run X) (V.run Y) := by
  have up := upper h localOK hx hy
  apply Classical.byContradiction
  intro no
  let e := (pair V (V.run X) (V.run Y) - V.run (half X Y))/2
  have pos : 0 < e := by unfold e; grind
  have ax := V.range X hx
  have ay := V.range Y hy
  have part (x : Rat) : 0 ≤ floorAt x e ∧ x ≤ floorAt x e + e := by
    unfold floorAt
    split <;> grind only
  obtain ⟨a,ea⟩ := part (V.run X)
  obtain ⟨b,eb⟩ := part (V.run Y)
  have l := lower_one h localOK hx hy rx pos
  have u := lower_one h localOK hy (.one _ a) ry pos
  rw [half_comm _ (atom (floorAt (V.run X) e)),half_comm Y _] at u
  change pair V (floorAt (V.run X) e) (floorAt (V.run Y) e) ≤ _ at u
  have t := mono h ax ay ea eb
  rw [both_shift h _ _ e a b (by grind only)] at t
  unfold e at t l u
  grind

/-- 四格的内层全是确定两点表。d > 0 时两个外层都只合并正分表。 -/
theorem cells (h : Tests V) (k : Local V) (d : Rat) (hd : 0 ≤ d) :
    2*pair V 0 d = d := by
  by_cases z : d = 0
  · rw [z,diagonal h 0 (by decide +kernel)]; grind only
  have pd : 0 < d := by grind only
  have s : Simple (atom 0) := .one _ (by decide +kernel)
  have a : Simple (atom d) := .one _ hd
  have b : Simple (atom (2*d)) := .one _ (by grind only)
  have r1 : Regular V (half (atom 0) (atom d)) :=
    Or.inl (interior h 0 d (by decide +kernel) pd).1
  have r2 : Regular V (half (atom d) (atom (2*d))) := by
    left
    change 0 < pair V d (2*d)
    have := (interior h d (2*d) hd (by grind only)).1
    grind only
  have r3 : Regular V (half (atom 0) (atom (2*d))) :=
    Or.inl (interior h 0 (2*d) (by decide +kernel) (by grind only)).1
  have r4 : Regular V (half (atom d) (atom d)) := by
    left
    change 0 < pair V d d
    rw [diagonal h d hd]
    exact pd
  have eq := congrArg V.run (regroup (atom 0) (atom d) (atom d) (atom (2*d)))
  rw [on_regular h k (half_ok s a) (half_ok a b) r1 r2,
      on_regular h k (half_ok s b) (half_ok a a) r3 r4] at eq
  let r := pair V 0 d
  have hr : 0 ≤ r := pair_nn V 0 d (by decide +kernel) hd
  have step : pair V d (2*d) = d+r := by
    rw [show 2*d = d+d by grind only,translate h d d hd hd]
  change pair V r (pair V d (2*d)) = pair V (pair V 0 (2*d)) (pair V d d) at eq
  rw [step,show d+r = r+d by grind only,translate h r d hr hd,
      double h d hd,diagonal h d hd] at eq
  change r+r = pair V (2*r) d at eq
  change 2*r = d
  by_cases lt : 2*r < d
  · have := (interior h (2*r) d (by grind only) lt).1
    grind only
  by_cases gt : d < 2*r
  · have hi := (interior h d (2*r) hd gt).2
    rw [pair_comm V d (2*r)] at hi
    grind only
  grind only

theorem fair (h : Tests V) (k : Local V) (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pair V a b = (a+b)/2 := by
  have ordered (x y : Rat) (hx : 0 ≤ x) (le : x ≤ y) : pair V x y = (x+y)/2 := by
    have hd : 0 ≤ y-x := by grind only
    have t := translate h x (y-x) hx hd
    rw [show x+(y-x) = y by grind only] at t
    have m := cells h k (y-x) hd
    grind
  by_cases le : a ≤ b
  · exact ordered a b ha le
  rw [pair_comm V a b,show a+b = b+a by grind only]
  exact ordered b a hb (by grind only)

#print axioms on_regular
#print axioms fair
end ATI.FourScore.Origin
