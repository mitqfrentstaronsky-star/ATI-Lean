import V3.T19OriginGrid

/-!
# 在一次观测上复核读数
三个检验都在同一条样本记录上进行。对分支检验只用一个确定参照，
不测试局部同分。没有先把概率加权和写作评分器。
误差合并的合法性是一项数值预测的校准原则，单独的 D7 不提供它。
-/
namespace ATI.FourScore.Origin
variable {V : Reader}

/-- 一个误差表达式不能保证严格为正，也不能保证严格为负。 -/
def Balanced {Ω : Type} (e : Ω → Rat) : Prop :=
  (∃ w, e w ≤ 0) ∧ (∃ w, 0 ≤ e w)

private theorem flat {Ω : Type} (e : Ω → Rat) (b : Balanced e)
    {d : Rat} (fixed : ∀ w, e w = d) : d = 0 := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := b
  rw [fixed] at hi hj
  grind only

/-- 可把 a,b 看作两个读数。第二读数是已知总量 a+b 减第一读数。
二者分布相同，二者之和逐次固定。 -/
def complementError (V : Reader) (a b : Rat) (s : Bool) : Rat :=
  let x := if s then a else b
  (x - pair V a b) + ((a+b-x) - pair V b a)

/-- true 是改变的信号格，false 是共同格。x 是这一次观测值。
对原始记录、遮挡后的记录及只在 true 格激活的复测，分别计算实际减预测。
取值域放宽到任意 x 是安全的，最后 x 会逐点消去。 -/
def auditError (V : Reader) (X Z : Profile) (a : Rat) (w : Bool × Rat) : Rat :=
  let x := w.2
  let raw := x - V.run (half X Z)
  let masked := (if w.1 then a else x) - V.run (half (atom a) Z)
  let follow := if w.1 then x - V.run X else 0
  raw - masked - follow

theorem shared_error (V : Reader) (X Z : Profile) (a x : Rat) :
    auditError V X Z a (false,x) =
      V.run (half (atom a) Z) - V.run (half X Z) := by
  simp only [auditError, Bool.false_eq_true, ite_false]
  grind only

theorem active_error (V : Reader) (X Z : Profile) (a x : Rat) :
    auditError V X Z a (true,x) =
      V.run (half (atom a) Z) - V.run (half X Z) + (V.run X-a) := by
  simp only [auditError, ite_true]
  grind only

/-- 三类有限检验。这不是“所有预测误差相加都应等于零”。
第三类有意排除确定参照已经与条件读数相等的测试。 -/
structure Audit (V : Reader) : Prop where
  sure : ∀ a : Rat, 0 ≤ a → Balanced (fun _ : Unit => a - V.run (atom a))
  complements : ∀ a b : Rat, 0 ≤ a → 0 ≤ b → Balanced (complementError V a b)
  masked : ∀ X Z a, Simple X → Simple Z → 0 ≤ a → V.run X ≠ a →
    Balanced (auditError V X Z a)

theorem certain (c : Audit V) (a : Rat) (ha : 0 ≤ a) : V.run (atom a) = a := by
  have t : a - V.run (atom a) = 0 := flat _ (c.sure a ha) (fun _ => rfl)
  grind only

theorem mirror (c : Audit V) (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pair V a b = (a+b)/2 := by
  have t : a+b - 2 * pair V a b = 0 := by
    apply flat _ (c.complements a b ha hb)
    intro w
    unfold complementError
    rw [pair_comm V b a]
    grind only
  grind

theorem numerical (c : Audit V) : Tests V where
  unit := certain c
  oneGain a b z ha lt hz := by
    rw [mirror c a z ha hz,mirror c b z (by grind only) hz]
    grind
  plusTest x d a hx hd _ := by
    rw [mirror c 0 d (by decide +kernel) hd,mirror c x (x+d) hx (by grind only)]
    grind
  copyTest d a hd _ := by
    rw [mirror c 0 d (by decide +kernel) hd,mirror c 0 (2*d) (by decide +kernel) (by grind only)]
    grind

/-- 此处只用了第三项和两个逐点恒等式，未调用同分替换或期望公式。 -/
theorem no_reversal (c : Audit V) : Local V := by
  intro X Z a hx hz ha
  constructor
  · intro lt
    obtain ⟨⟨s,x⟩,h⟩ := (c.masked X Z a hx hz ha (by grind only)).2
    cases s with
    | false => rw [shared_error] at h; grind only
    | true => rw [active_error] at h; grind only
  · intro lt
    obtain ⟨⟨s,x⟩,h⟩ := (c.masked X Z a hx hz ha (by grind only)).1
    cases s with
    | false => rw [shared_error] at h; grind only
    | true => rw [active_error] at h; grind only

/-- 更短的独立路线。只把读数上调一点点，不必把任何表下调到负数。
只用两个误差界，连确定校准也没有调用。 -/
theorem bracket_above (c : Audit V) {X Z : Profile} (hx : Simple X) (hz : Simple Z)
    {a : Rat} (ha : V.run X < a) :
    V.run (half X Z) ≤ V.run (half (atom a) Z) ∧
    V.run (half (atom a) Z) ≤ V.run (half X Z) + (a - V.run X) := by
  have pos := V.range X hx
  obtain ⟨⟨⟨s,x⟩,l⟩,⟨⟨t,y⟩,u⟩⟩ :=
    c.masked X Z a hx hz (by grind only) (by grind only)
  constructor
  · cases t with
    | false => rw [shared_error] at u; grind only
    | true => rw [active_error] at u; grind only
  · cases s with
    | false => rw [shared_error] at l; grind only
    | true => rw [active_error] at l; grind only

private theorem tie_le (c : Audit V) {X Y Z : Profile} (hx : Simple X)
    (hy : Simple Y) (hz : Simple Z) (eq : V.run X = V.run Y) :
    V.run (half X Z) ≤ V.run (half Y Z) := by
  apply Classical.byContradiction
  intro no
  let a := V.run X + (V.run (half X Z) - V.run (half Y Z))/2
  have ax : V.run X < a := by unfold a; grind
  have ay : V.run Y < a := by grind only
  have l := (bracket_above c hx hz ax).1
  have u := (bracket_above c hy hz ay).2
  unfold a at l u
  grind

theorem tie_from_errors (c : Audit V) {X Y Z : Profile} (hx : Simple X)
    (hy : Simple Y) (hz : Simple Z) (eq : V.run X = V.run Y) :
    V.run (half X Z) = V.run (half Y Z) := by
  have l := tie_le c hx hy hz eq
  have u := tie_le c hy hx hz eq.symm
  grind only

theorem direct_four (c : Audit V) : Four V :=
  ⟨certain c,interior (numerical c),translate (numerical c),double (numerical c),
    fun _ _ _ => tie_from_errors c⟩

theorem from_audit (c : Audit V) : Four V :=
  derive_four (numerical c) (no_reversal c)

/-- 独立反查。用已满足四条的评分器验证三种检验并非不相容。
反向证明不参与任何正向推导。 -/
theorem audit_of_four (h : Four V) : Audit V where
  sure a ha := by
    refine ⟨⟨(),?_⟩,⟨(),?_⟩⟩ <;> rw [h.certain a ha] <;> grind only
  complements a b ha hb := by
    have t (w : Bool) : complementError V a b w = 0 := by
      unfold complementError
      rw [midpoint h a b ha hb,midpoint h b a hb ha]
      grind
    exact ⟨⟨true,by rw [t] <;> exact Rat.le_refl⟩,⟨false,by rw [t] <;> exact Rat.le_refl⟩⟩
  masked X Z a hx hz ha ne := by
    have u := shared_error V X Z a 0
    have v := active_error V X Z a 0
    rw [average_half h (.one _ ha) hz,average_half h hx hz,h.certain a ha] at u v
    by_cases l : V.run X < a
    · exact ⟨⟨(true,0),by grind⟩,⟨(false,0),by grind⟩⟩
    exact ⟨⟨(false,0),by grind⟩,⟨(true,0),by grind⟩⟩

theorem audit_iff_four : Audit V ↔ Four V := ⟨from_audit,audit_of_four⟩

#print axioms no_reversal
#print axioms tie_from_errors
#print axioms direct_four
#print axioms from_audit
#print axioms audit_iff_four
end ATI.FourScore.Origin
