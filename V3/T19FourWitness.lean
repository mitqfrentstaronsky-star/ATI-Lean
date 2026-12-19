import V3.T19FourScore
import V3.T19Boundary

/-! 独立的存在性证明。仅使用原工程中“同质量表有同一加权和”的有限求和引理。
    本模块不被唯一性或选择定理导入。 -/
namespace ATI.FourScore.Witness
noncomputable section
open Classical
open ATI.Reconstruction.HistoricalReversal.Process

private def putAll (c : Rat) : Entries → Entries → Entries
  | [],ys => ys
  | (p,x)::xs,ys => (c*p,x)::putAll c xs ys

private theorem put_profile (c : Rat) (xs ys : Entries) (z : Rat) :
    profile (putAll c xs ys) z = c*profile xs z + profile ys z := by
  induction xs with
  | nil => change profile ys z = c*0+profile ys z; grind
  | cons v vs ih =>
    obtain ⟨p,x⟩ := v
    rw [putAll,profile_cons,profile_cons,ih]
    grind

private theorem put_weight (c : Rat) (xs ys : Entries) :
    weighted (putAll c xs ys) = c*weighted xs + weighted ys := by
  induction xs with
  | nil => change weighted ys = c*0+weighted ys; grind
  | cons v vs ih =>
    obtain ⟨p,x⟩ := v
    change (c*p)*x+weighted (putAll c vs ys) = c*(p*x+weighted vs)+weighted ys
    rw [ih]
    grind

private def joinRows (p : Rat) (xs ys : Entries) :=
  putAll (1-p) xs (putAll p ys [])

private theorem join_profile (p : Rat) (xs ys : Entries) :
    profile (joinRows p xs ys) = mixP p (profile xs) (profile ys) := by
  funext z
  unfold joinRows mixP
  rw [put_profile,put_profile]
  rw [show profile [] z = 0 from rfl,Rat.add_zero]

private theorem join_weight (p : Rat) (xs ys : Entries) :
    weighted (joinRows p xs ys) = (1-p)*weighted xs + p*weighted ys := by
  unfold joinRows
  rw [put_weight,put_weight]
  rw [show weighted [] = 0 from rfl,Rat.add_zero]

private theorem exists_rows {P : Profile} (ok : Simple P) :
    ∃ xs : Entries, profile xs = P ∧ 0 ≤ weighted xs := by
  induction ok with
  | one x hx =>
    refine ⟨[(1,x)],?_,?_⟩
    · funext z
      rw [profile_cons]
      change 1*atom x z + 0 = atom x z
      grind
    · change 0 ≤ 1*x+0
      grind
  | mix p hp hu _ _ left right =>
    obtain ⟨xs,ex,hx⟩ := left
    obtain ⟨ys,ey,hy⟩ := right
    refine ⟨joinRows p xs ys,?_,?_⟩
    · rw [join_profile,ex,ey]
    · rw [join_weight]
      have a := Rat.mul_nonneg (show 0 ≤ 1-p by grind only) hx
      have b := Rat.mul_nonneg hp hy
      grind only

/-- 任意选一份表示同一概率质量的行表。 -/
private def value (P : Profile) :=
  if h : ∃ xs : Entries, profile xs = P then weighted (Classical.choose h) else 0

private theorem on_rows (xs : Entries) : value (profile xs) = weighted xs := by
  have e : ∃ ys : Entries, profile ys = profile xs := ⟨xs,rfl⟩
  unfold value
  rw [dite_eq_left e]
  exact Example.Arithmetic.same_weight _ xs (congrFun (Classical.choose_spec e))

def expected : ATI.FourScore.Reader where
  run := value
  range := by
    intro P ok
    obtain ⟨xs,eq,nn⟩ := exists_rows ok
    rw [← eq,on_rows]
    exact nn

private theorem round_half {X Y : Profile} (hx : Simple X) (hy : Simple Y) :
    expected.run (half X Y) = (expected.run X + expected.run Y)/2 := by
  obtain ⟨xs,ex,_⟩ := exists_rows hx
  obtain ⟨ys,ey,_⟩ := exists_rows hy
  have eq : half X Y = profile (joinRows (1/2) xs ys) := by
    rw [join_profile,ex,ey]
    funext z
    unfold half mixP
    grind
  change value (half X Y) = (value X + value Y)/2
  rw [eq,← ex,← ey,on_rows,on_rows,on_rows,join_weight]
  grind

private theorem certain_amount (x : Rat) : expected.run (atom x) = x := by
  have eq : atom x = profile [(1,x)] := by
    funext z
    rw [profile_cons]
    change atom x z = 1*atom x z + 0
    grind
  change value (atom x) = x
  rw [eq,on_rows]
  change 1*x+0=x
  grind

private theorem fair (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pair expected a b = (a+b)/2 := by
  unfold pair
  rw [round_half (.one _ ha) (.one _ hb),certain_amount,certain_amount]

theorem satisfies : Four expected where
  certain x _ := certain_amount x
  inside a b ha lt := by rw [fair a b ha (by grind only)]; grind
  shift c d hc hd := by
    rw [fair c (c+d) hc (by grind only),fair 0 d (by decide +kernel) hd]
    grind
  twice d hd := by
    rw [fair 0 (2*d) (by decide +kernel) (by grind only),fair 0 d (by decide +kernel) hd]
    grind
  sub_half X Y Z hx hy hz e := by rw [round_half hx hz,round_half hy hz,e]

theorem nonempty : ∃ V : ATI.FourScore.Reader, Four V := ⟨expected,satisfies⟩

#print axioms satisfies
#print axioms nonempty
end
end ATI.FourScore.Witness
