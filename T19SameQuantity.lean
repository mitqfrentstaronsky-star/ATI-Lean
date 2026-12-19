import T19PStarDecision

/-!
# 同一个量：同一计权泛函作用于不同事件集

各手段的预测行可以含完全不同的后续事件。P* 的读数对每一行都是
“窗口内事件按同一个 D.weight 求和”。过去部分对所有行相同，比较时抵消。

事实只有一条：`actual` 是实际将发生的后续行，决策时未知。本模块证明
1. 事实量与估计量之差只来自未来部分（过去部分误差为 0）；
2. 期望读数在主体自己承认的各行上不单向偏（O-FC 的“无已知偏向”是定理，不是前提）；
3. 若实际后续落在模型承认的范围内，事实量与估计量之差不超过该范围宽度。
没有引入新的前提，没有使用 Origin.simulate。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.SameQuantity
open ForwardDefinition AdvanceDefinition LocalDecision Coupling
open ATI.FourScore.Empirical ATI.FourScore.Origin T19Closure EstimateFix.Conditional
noncomputable section

/-! ## 期望的基本性质（只用非负权重与总和为 1） -/
section Mean
variable {X : Type}

private theorem mass_cons (x : X) (p : Rat) (w : Rows X) :
    mass ((x,p)::w) Prod.snd = p + mass w Prod.snd := rfl

theorem E_nonneg (w : Rows X) (g : X → Rat) (hp : ∀ i ∈ w, 0 ≤ i.2)
    (hg : ∀ i ∈ w, 0 ≤ g i.1) : 0 ≤ E w g := by
  induction w with
  | nil => exact Rat.le_refl
  | cons a w ih =>
    obtain ⟨x,p⟩ := a
    rw [cons]
    have h1 := Rat.mul_nonneg (hp (x,p) (List.mem_cons_self ..)) (hg (x,p) (List.mem_cons_self ..))
    have h2 := ih (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      (fun i hi => hg i (List.mem_cons_of_mem _ hi))
    grind only

theorem E_pos (w : Rows X) (g : X → Rat) (hp : ∀ i ∈ w, 0 ≤ i.2)
    (hg : ∀ i ∈ w, 0 < g i.1) (hm : 0 < mass w Prod.snd) : 0 < E w g := by
  induction w with
  | nil => change (0:Rat) < 0 at hm; exact absurd hm (by decide)
  | cons a w ih =>
    obtain ⟨x,p⟩ := a
    rw [cons]
    rw [mass_cons] at hm
    have hp0 := hp (x,p) (List.mem_cons_self ..)
    have hgx := hg (x,p) (List.mem_cons_self ..)
    have rest := E_nonneg w g (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      (fun i hi => Rat.le_of_lt (hg i (List.mem_cons_of_mem _ hi)))
    rcases Rat.le_iff_lt_or_eq.mp hp0 with pos | zero
    · have := Rat.mul_pos pos hgx
      grind only
    · subst zero
      have ih' := ih (fun i hi => hp i (List.mem_cons_of_mem _ hi))
        (fun i hi => hg i (List.mem_cons_of_mem _ hi)) (by grind only)
      grind only

theorem mean_sub (d : Law X) (g h : X → Rat) :
    mean d (fun x => g x - h x) = mean d g - mean d h :=
  avg_sub d.rows Prod.snd (fun i => g i.1) (fun i => h i.1)

theorem mean_add_const (d : Law X) (a : Rat) (g : X → Rat) :
    mean d (fun x => a + g x) = a + mean d g := by
  have e := mean_sub d (fun x => a + g x) g
  simp only [show ∀ x, a + g x - g x = a from fun x => by grind only, fixed] at e
  grind only

/-- 期望夹在主体自己承认的行之间：至少一行不高于它，至少一行不低于它。 -/
theorem mean_bracket (d : Law X) (g : X → Rat) :
    (∃ i ∈ d.rows, g i.1 ≤ mean d g) ∧ (∃ i ∈ d.rows, mean d g ≤ g i.1) := by
  have norm : 0 < mass d.rows Prod.snd := by rw [d.norm]; decide
  constructor
  · apply Classical.byContradiction
    intro hno
    have all : ∀ i ∈ d.rows, 0 < g i.1 - mean d g := by
      intro i hi
      have : ¬ g i.1 ≤ mean d g := fun le => hno ⟨i,hi,le⟩
      grind only
    have pos := E_pos d.rows (fun x => g x - mean d g) d.pos all norm
    have zero := mean_sub d g (fun _ => mean d g)
    rw [fixed] at zero
    change 0 < mean d (fun x => g x - mean d g) at pos
    grind only
  · apply Classical.byContradiction
    intro hno
    have all : ∀ i ∈ d.rows, 0 < mean d g - g i.1 := by
      intro i hi
      have : ¬ mean d g ≤ g i.1 := fun le => hno ⟨i,hi,le⟩
      grind only
    have pos := E_pos d.rows (fun x => mean d g - g x) d.pos all norm
    have zero := mean_sub d (fun _ => mean d g) g
    rw [fixed] at zero
    change 0 < mean d (fun x => mean d g - g x) at pos
    grind only

/-- 若每一行都落在 [a, a+s]，期望也落在其中。 -/
theorem mean_range (d : Law X) (g : X → Rat) (a s : Rat)
    (h : ∀ i ∈ d.rows, a ≤ g i.1 ∧ g i.1 ≤ a + s) :
    a ≤ mean d g ∧ mean d g ≤ a + s := by
  have lo := E_nonneg d.rows (fun x => g x - a) d.pos
    (fun i hi => by have := (h i hi).1; grind only)
  have hi := E_nonneg d.rows (fun x => a + s - g x) d.pos
    (fun i hi => by have := (h i hi).2; grind only)
  change 0 ≤ mean d (fun x => g x - a) at lo
  change 0 ≤ mean d (fun x => a + s - g x) at hi
  rw [mean_sub, fixed] at lo
  rw [mean_sub, fixed] at hi
  constructor <;> grind only
end Mean

/-! ## 同一泛函：过去共同、未来各异 -/
variable {S G E A : Type}
variable (D : Data S G E) (f : A → Law (Row E))

def pastMass := ATI.Magnitude.total NoTruncationTrace.ratCarrier D.weight (past D)
def laterAt (k : Nat) (b : Row E) := (later D b).filter fun e => decide (D.time e ≤ k)
def laterMass (k : Nat) (b : Row E) :=
  ATI.Magnitude.total NoTruncationTrace.ratCarrier D.weight (laterAt D k b)

/-- 每一行的 P* 读数 = 共同的已观测过去 + 该行自己的后续事件，按同一个 D.weight 计。 -/
theorem split (k : Nat) (hk : D.now ≤ k) (b : Row E) :
    massAt D k b = pastMass D + laterMass D k b := by
  unfold massAt through trace laterMass laterAt
  rw [List.filter_append]
  have a : (past D).filter (fun e => decide (D.time e ≤ k)) = past D :=
    List.filter_eq_self.mpr fun e he =>
      decide_eq_true (Nat.le_trans ((past_iff D e).mp he).2.2 hk)
  rw [a, ATI.Magnitude.total_append]
  rfl

/-- 比较时过去抵消：两手段之差只由各自预测的后续事件决定。 -/
theorem past_cancels (k : Nat) (hk : D.now ≤ k) (m n : A) :
    raw D f k m - raw D f k n =
      mean (f m) (laterMass D k) - mean (f n) (laterMass D k) := by
  unfold raw
  have e : massAt D k = fun b => pastMass D + laterMass D k b := funext (split D k hk)
  rw [e, mean_add_const, mean_add_const]
  grind only

/-- 记错过去不影响手段比较：两份数据只在已观测记录上不同（时间、权重、当前时刻相同），
    比较差值完全相同。过去记录的误差对所有手段共同，在差值中抵消。 -/
theorem record_error_cancels (D' : Data S G E) (hn : D'.now = D.now)
    (ht : D'.time = D.time) (hw : D'.weight = D.weight)
    (k : Nat) (hk : D.now ≤ k) (m n : A) :
    raw D f k m - raw D f k n = raw D' f k m - raw D' f k n := by
  have same : laterMass D' k = laterMass D k := by
    funext b
    unfold laterMass laterAt later
    rw [hn, ht, hw]
  rw [past_cancels D f k hk, past_cancels D' f k (hn ▸ hk), same]

/-! ## 事实只经由估计进入 -/
variable (actual : Row E)

/-- 事实量与估计量之差全部来自未来部分；已观测过去的误差恒为零。 -/
theorem error_future_only (k : Nat) (hk : D.now ≤ k) (c : A) :
    massAt D k actual - raw D f k c =
      laterMass D k actual - mean (f c) (laterMass D k) := by
  rw [split D k hk actual]
  unfold raw
  have e : massAt D k = fun b => pastMass D + laterMass D k b := funext (split D k hk)
  rw [e, mean_add_const]
  grind only

/-- O-FC 的“无已知偏向”：在主体模型承认的各种后续中，期望读数既非处处偏高，
    也非处处偏低。这是期望的定理，不是额外前提。 -/
theorem estimate_balanced (k : Nat) (c : A) :
    Balanced (fun i : {i // i ∈ (f c).rows} => massAt D k i.1.1 - raw D f k c) := by
  obtain ⟨⟨i,hi,le⟩,⟨j,hj,ge⟩⟩ := mean_bracket (f c) (massAt D k)
  refine ⟨⟨⟨i,hi⟩,?_⟩,⟨⟨j,hj⟩,?_⟩⟩
  · change massAt D k i.1 - mean (f c) (massAt D k) ≤ 0; grind only
  · change 0 ≤ massAt D k j.1 - mean (f c) (massAt D k); grind only

/-- 若模型给出的各行读数都在 [a, a+s]，而实际后续也落在这个范围（模型没有排除实际），
    则事实量与估计量之差的绝对值不超过 s。 -/
theorem factual_within (k : Nat) (c : A) (a s : Rat)
    (range : ∀ i ∈ (f c).rows, a ≤ massAt D k i.1 ∧ massAt D k i.1 ≤ a + s)
    (admits : a ≤ massAt D k actual ∧ massAt D k actual ≤ a + s) :
    -s ≤ massAt D k actual - raw D f k c ∧ massAt D k actual - raw D f k c ≤ s := by
  have r := mean_range (f c) (massAt D k) a s range
  unfold raw
  constructor <;> grind only

/-- 范围只需覆盖未来部分：过去部分对所有行与实际相同。 -/
theorem factual_within_later (k : Nat) (hk : D.now ≤ k) (c : A) (a s : Rat)
    (range : ∀ i ∈ (f c).rows, a ≤ laterMass D k i.1 ∧ laterMass D k i.1 ≤ a + s)
    (admits : a ≤ laterMass D k actual ∧ laterMass D k actual ≤ a + s) :
    -s ≤ massAt D k actual - raw D f k c ∧ massAt D k actual - raw D f k c ≤ s := by
  have r := mean_range (f c) (laterMass D k) a s range
  rw [error_future_only D f actual k hk c]
  constructor <;> grind only

/-! ## 若分支各用自己的权重，排序可被“换秤”翻转 -/
/-- 两个事件、两种计权：同一组事件集，统一计权下 n 高，m 改用自己的权重后 m 高。 -/
theorem own_weights_flip :
    let wP : Bool → Rat := fun e => if e then 1 else 2
    let wm : Bool → Rat := fun e => if e then 3 else 2
    wP true < wP false ∧ wP false < wm true := by
  decide +kernel

/-! ## 接回 t19_star -/
section Star
variable {S G I X E A O Z : Type} {M : PurposeStructure.Model S A O}
variable {V : ATI.FourScore.Reader} {x : S} {p : AdvancePurpose M} {c : A}
variable (D : Data S G E) (f : A → Law (Row E)) (ms : List A) (old : Nat)
  (calls : G → G → Prop) (log : List (A × A)) (actual : Row E)

/-- t19_star 的前提不变。结论补上事实一侧：F̂ 是同一量的期望；
    事实量 − F̂ 只来自未来事件；在模型承认的各行上该误差不单向。 -/
theorem t19_star_fact (menu : ∀ m, M.present x m ↔ m ∈ ms)
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (veto : source D f ms old calls log V (M.present x) (p.advances x) Not)
    (dom : Conforms p x) (sel : M.selected x c)
    (covered : ∀ m, M.present x m → m ≠ c → tested log m c)
    {rule : (A → Rat) → A}
    (issued : GeneralChoice.Uses rule (value D f V (endAt D f ms old)) c) :
    let B := endAt D f ms old
    let F := whole D f ms old V rule
    GeneralChoice.Top (M.present x) (raw D f B) c ∧ F = raw D f B c ∧
      massAt D B actual - F = laterMass D B actual - mean (f c) (laterMass D B) ∧
      Balanced (fun i : {i // i ∈ (f c).rows} => massAt D B i.1.1 - F) ∧
      (∀ m n, raw D f B m - raw D f B n =
        mean (f m) (laterMass D B) - mean (f n) (laterMass D B)) := by
  obtain ⟨le,top,same,-,-⟩ := t19_star D f ms old calls log menu fold units resp veto dom sel
    covered issued
  intro B F
  have sF : F = raw D f B c := same
  refine ⟨top,sF,?_,?_,past_cancels D f B le⟩
  · rw [sF]; exact error_future_only D f actual B le c
  · rw [sF]; exact estimate_balanced D f B c

end Star

#print axioms split
#print axioms past_cancels
#print axioms error_future_only
#print axioms estimate_balanced
#print axioms factual_within_later
#print axioms t19_star_fact
#print axioms record_error_cancels
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.SameQuantity
