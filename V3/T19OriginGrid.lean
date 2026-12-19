import V3.T19OriginLocal

/-!
# 包含零分的有理表
只使用上半不等式先证明凸性。在两端已知中点精确时，
用 p 和 1-p 互补得到整条线段的精确性。由此去掉 Regular 条件。
-/
namespace ATI.FourScore.Origin
variable {V : Reader} {X Y : Profile}

private theorem staircase (g : Nat → Rat) (n : Nat)
    (z : g 0 ≤ 0) (last : g n ≤ 0)
    (conv : ∀ i, i+2 ≤ n → 2*g (i+1) ≤ g i + g (i+2))
    (i : Nat) (hi : i ≤ n) : g i ≤ 0 := by
  have up (j : Nat) (hj : j+1 ≤ n) (p : 0 < g (j+1)) : g j < g (j+1) := by
    induction j with
    | zero => grind only
    | succ j ih =>
      have a := conv j (by omega)
      change 0 < g (j+2) at p
      change g (j+1) < g (j+2)
      by_cases e : 0 < g (j+1)
      · have b := ih (by omega) e
        grind only
      grind only
  have tail (k j : Nat) (stop : j+k = n) : g j ≤ 0 := by
    induction k generalizing j with
    | zero =>
      have t : j = n := by omega
      rw [t]
      exact last
    | succ k ih =>
      cases j with
      | zero => exact z
      | succ j =>
        have bound := ih (j+2) (by omega)
        have a := conv j (by omega)
        change g (j+1) ≤ 0
        by_cases p : 0 < g (j+1)
        · have b := up j (by omega) p
          grind only
        grind only
  exact tail (n-i) i (by omega)

private theorem nat_step (u : Rat) (n : Nat) :
    u*((n+1 : Nat) : Rat) = u*n+u := by
  rw [Rat.natCast_add]
  change u*((n : Rat)+1) = _
  rw [Rat.mul_add,Rat.mul_one]

private theorem walk {u : Rat} (hu : 0 ≤ u) {i j : Nat} (h : i ≤ j) :
    u*i ≤ u*j := by
  induction j with
  | zero =>
    have t : i = 0 := by omega
    rw [t] <;> exact Rat.le_refl
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e] <;> exact Rat.le_refl
    have t := ih (by omega)
    rw [nat_step]
    grind only

private theorem grid (p : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ (u : Rat) (n i : Nat), 0 ≤ u ∧ u*n = 1 ∧ u*i = p ∧ i ≤ n := by
  have nz : (p.den : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp p.den_nz
  have e := Rat.num_divInt_den p
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at e
  have prod : p*p.den = (p.num : Rat) :=
    (congrArg (fun v : Rat => v * p.den) e.symm).trans (Rat.div_mul_cancel nz)
  let u : Rat := 1 / p.den
  have unit : u * p.den = 1 := Rat.div_mul_cancel nz
  have nn (n : Nat) : (0 : Rat) ≤ n := by
    induction n with
    | zero => exact Rat.le_refl
    | succ n ih =>
      have k : ((n+1 : Nat) : Rat) = n+1 := by rw [Rat.natCast_add]; rfl
      rw [k]
      grind only
  have hu : 0 < u := by
    apply Classical.byContradiction
    intro h
    have bad := Rat.mul_nonneg (show 0 ≤ -u by grind only) (nn p.den)
    rw [Rat.neg_mul,unit] at bad
    grind only
  have part : u * p.num.toNat = p := by
    rw [← Rat.intCast_natCast p.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp), ← prod]
    calc
      u * (p * p.den) = (u * p.den) * p := by grind
      _ = p := by rw [unit,Rat.one_mul]
  refine ⟨u,p.den,p.num.toNat,by grind only,unit,part,?_⟩
  apply Classical.byContradiction
  intro no
  have t := walk (u := u) (by grind only) (show p.den+1 ≤ p.num.toNat by omega)
  rw [nat_step,unit,part] at t
  grind only

/-- 连续性与任意混合的线性均未假设。 -/
theorem chord_upper (h : Tests V) (k : Local V) (hx : Simple X) (hy : Simple Y)
    (p : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    V.run (mixP p X Y) ≤ (1-p)*V.run X + p*V.run Y := by
  obtain ⟨u,n,i,hu,un,ui,hi⟩ := grid p hp hp'
  let g := fun j : Nat => V.run (mixP (u*j) X Y) - ((1-u*j)*V.run X + (u*j)*V.run Y)
  have good (j : Nat) (hj : j ≤ n) : Simple (mixP (u*j) X Y) := by
    have a := walk hu (Nat.zero_le j)
    change u*0 ≤ _ at a
    have b := walk hu hj
    rw [un] at b
    exact .mix _ (by grind only) b hx hy
  have start : g 0 ≤ 0 := by
    have e : mixP 0 X Y = X := by funext z; unfold mixP; grind
    change V.run (mixP (u*0) X Y) - ((1-u*0)*V.run X + (u*0)*V.run Y) ≤ 0
    rw [Rat.mul_zero,e]
    grind
  have stop : g n ≤ 0 := by
    have e : mixP 1 X Y = Y := by funext z; unfold mixP; grind
    unfold g
    rw [un,e]
    grind
  have convex (j : Nat) (hj : j+2 ≤ n) : 2*g (j+1) ≤ g j + g (j+2) := by
    have a := good j (by omega)
    have b := good (j+2) hj
    have eq : half (mixP (u*j) X Y) (mixP (u*((j+2 : Nat) : Rat)) X Y) =
        mixP (u*((j+1 : Nat) : Rat)) X Y := by
      funext z
      simp only [half,mixP,nat_step u (j+1),nat_step u j]
      grind
    have l := upper h k a b
    rw [fair h k _ _ (V.range _ a) (V.range _ b),eq] at l
    unfold g
    simp only [nat_step u (j+1),nat_step u j] at l ⊢
    grind
  have t := staircase g n start stop convex i hi
  unfold g at t
  rw [ui] at t
  grind only

theorem exact_chord (h : Tests V) (k : Local V) (hx : Simple X) (hy : Simple Y)
    (rx : Regular V X) (ry : Regular V Y)
    (p : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    V.run (mixP p X Y) = (1-p)*V.run X + p*V.run Y := by
  have hp0 : 0 ≤ 1-p := by grind only
  have hp1 : 1-p ≤ 1 := by grind only
  have a := chord_upper h k hx hy p hp hp'
  have b := chord_upper h k hx hy (1-p) hp0 hp1
  have c : Simple (mixP p X Y) := .mix p hp hp' hx hy
  have d : Simple (mixP (1-p) X Y) := .mix (1-p) hp0 hp1 hx hy
  have eq : half (mixP p X Y) (mixP (1-p) X Y) = half X Y := by
    funext z
    simp only [half,mixP]
    grind
  have t := upper h k c d
  rw [eq,on_regular h k hx hy rx ry,
      fair h k _ _ (V.range _ hx) (V.range _ hy),
      fair h k _ _ (V.range _ c) (V.range _ d)] at t
  grind

theorem regular_all (h : Tests V) (k : Local V) (hx : Simple X) : Regular V X := by
  induction hx with
  | one x nn =>
    by_cases z : x = 0
    · exact Or.inr (by rw [z])
    left
    rw [h.unit x nn]
    grind only
  | @mix X Y p hp hp' hx hy rx ry =>
    by_cases z : p = 0
    · have e : mixP p X Y = X := by funext i; unfold mixP; rw [z]; grind
      rw [e]; exact rx
    by_cases o : p = 1
    · have e : mixP p X Y = Y := by funext i; unfold mixP; rw [o]; grind
      rw [e]; exact ry
    have eq := exact_chord h k hx hy rx ry p hp hp'
    have ax := V.range _ hx
    have ay := V.range _ hy
    have lo : 0 < p := by grind only
    have hi : 0 < 1-p := by grind only
    have a := Rat.mul_nonneg (show 0 ≤ 1-p by grind only) ax
    have b := Rat.mul_nonneg hp ay
    rcases rx with px | ex
    · left
      have t := Rat.mul_lt_mul_of_pos_right (show 0 < 1-p by grind only) px
      rw [Rat.zero_mul] at t
      grind only
    rcases ry with py | ey
    · left
      have t := Rat.mul_lt_mul_of_pos_right lo py
      rw [Rat.zero_mul] at t
      grind only
    right
    rw [ex,ey]
    funext i
    unfold mixP
    grind

/-- 首次得到递归同分替换。没有调用 Four 的任何字段或旧唯一性结果。 -/
theorem replace_tie (h : Tests V) (k : Local V) (hx : Simple X) (hy : Simple Y)
    (hz : Simple Z) (tie : V.run X = V.run Y) :
    V.run (half X Z) = V.run (half Y Z) := by
  rw [on_regular h k hx hz (regular_all h k hx) (regular_all h k hz),
      on_regular h k hy hz (regular_all h k hy) (regular_all h k hz),tie]

theorem derive_four (h : Tests V) (k : Local V) : Four V :=
  ⟨h.unit,interior h,translate h,double h,fun _ _ _ => replace_tie h k⟩

theorem amount (h : Tests V) (k : Local V) (xs : Entries) (good : Good xs) :
    V.run (profile xs) = weighted xs := unique_value (derive_four h k) xs good

#print axioms chord_upper
#print axioms regular_all
#print axioms replace_tie
#print axioms derive_four
#print axioms amount
end ATI.FourScore.Origin
