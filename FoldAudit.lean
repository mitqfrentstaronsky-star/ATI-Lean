import FiniteAudit

/- 从“折回读数”推出 masked。
   Fold：半混合的读数 = 把两格各自换成主体在该格实现后将给出的读数，再读一次。
   这是 O-FC 作用于主体对自己日后读数的预计（同一 P* 支配信号之后，L-FIX；只有一条实际历史，Pr2）。
   Direct：对两点表的读数，误差不得在两种结果上同向（O-FC 的基本形式，同 sure）。 -/
namespace ATI.FourScore.Fold
open Origin Empirical
variable {V : Reader}

def Fold (V : Reader) : Prop :=
  ∀ X Z, Simple X → Simple Z → V.run (half X Z) = pair V (V.run X) (V.run Z)

def Direct (V : Reader) : Prop :=
  ∀ a b : Rat, 0 ≤ a → 0 ≤ b →
    Balanced (fun s : Bool => (if s then a else b) - pair V a b)

theorem slope_range (d : Direct V) : 0 ≤ pair V 0 1 ∧ pair V 0 1 ≤ 1 := by
  obtain ⟨⟨s,l⟩,⟨t,u⟩⟩ := d 0 1 (by decide) (by decide)
  constructor
  · cases t <;> simp at u <;> grind only
  · cases s <;> simp at l <;> grind only

theorem pair_formula (units : UnitChange V) {u w : Rat} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    pair V u w = (if u ≤ w then u + (w - u) * pair V 0 1 else w + (u - w) * pair V 0 1) := by
  split
  · have := units u (w - u) hu (by grind only)
    rw [show u + (w - u) = w by grind only] at this
    exact this
  · have := units w (u - w) hw (by grind only)
    rw [show w + (u - w) = u by grind only, pair_comm] at this
    exact this

/-- 确定格替换的单调-利普希茨：换一格的确定值，读数同向变化且不超过该变化量。 -/
theorem lipschitz (units : UnitChange V) (d : Direct V) {u v w : Rat}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (le : u ≤ v) :
    pair V u w ≤ pair V v w ∧ pair V v w - pair V u w ≤ v - u := by
  have sr := slope_range d
  rw [pair_formula units hu hw, pair_formula units hv hw]
  have nn : ∀ p q : Rat, 0 ≤ p → 0 ≤ q → 0 ≤ p * q := fun p q hp hq => Rat.mul_nonneg hp hq
  by_cases h1 : u ≤ w
  · by_cases h2 : v ≤ w
    · simp only [h1, h2, ite_true]
      have a := nn (v - u) (1 - pair V 0 1) (by grind only) (by grind only)
      have b := nn (v - u) (pair V 0 1) (by grind only) sr.1
      constructor <;> grind only
    · simp only [h1, h2, ite_true, ite_false]
      have a := nn (w - u) (1 - pair V 0 1) (by grind only) (by grind only)
      have b := nn (v - w) (pair V 0 1) (by grind only) sr.1
      have c := nn (v - w) (1 - pair V 0 1) (by grind only) (by grind only)
      have e := nn (w - u) (pair V 0 1) (by grind only) sr.1
      constructor <;> grind only
  · have h2 : ¬ v ≤ w := by grind only
    simp only [h1, h2, ite_false]
    have a := nn (v - u) (1 - pair V 0 1) (by grind only) (by grind only)
    have b := nn (v - u) (pair V 0 1) (by grind only) sr.1
    constructor <;> grind only

/-- 主结果：sure（只用于确定值）+ Fold + Direct + UnitChange ⟹ masked。 -/
theorem masked_of_fold (exact : ∀ a : Rat, 0 ≤ a → V.run (atom a) = a)
    (fold : Fold V) (d : Direct V) (units : UnitChange V)
    (X Z : Profile) (a : Rat) (hx : Simple X) (hz : Simple Z) (ha : 0 ≤ a)
    (ne : V.run X ≠ a) : Balanced (auditError V X Z a) := by
  have vx := V.range X hx
  have vz := V.range Z hz
  have e1 := fold X Z hx hz
  have e2 := fold (atom a) Z (Simple.one a ha) hz
  rw [exact a ha] at e2
  rcases (show V.run X < a ∨ a < V.run X by grind only) with lt | gt
  · obtain ⟨m, l⟩ := lipschitz units d vx ha vz (Rat.le_of_lt lt)
    refine ⟨⟨(true, 0), ?_⟩, ⟨(false, 0), ?_⟩⟩
    · rw [active_error, e1, e2]; grind only
    · rw [shared_error, e1, e2]; grind only
  · obtain ⟨m, l⟩ := lipschitz units d ha vx vz (Rat.le_of_lt gt)
    refine ⟨⟨(false, 0), ?_⟩, ⟨(true, 0), ?_⟩⟩
    · rw [shared_error, e1, e2]; grind only
    · rw [active_error, e1, e2]; grind only

/-- 合成：sure + Fold + Direct + UnitChange + Noncollapse ⟹ Audit（不含 masked、complements）。 -/
theorem audit_of_fold (sure : ∀ a : Rat, 0 ≤ a → Balanced (fun _ : Unit => a - V.run (atom a)))
    (fold : Fold V) (d : Direct V) (units : UnitChange V) (ne : Noncollapse V) : Audit V := by
  have exact : ∀ a : Rat, 0 ≤ a → V.run (atom a) = a := by
    intro a ha
    obtain ⟨⟨_,l⟩,⟨_,u⟩⟩ := sure a ha
    grind only
  exact finite_audit ⟨sure, fun X Z a hx hz ha n => masked_of_fold exact fold d units X Z a hx hz ha n⟩
    units ne

#print axioms masked_of_fold
#print axioms audit_of_fold
end ATI.FourScore.Fold
