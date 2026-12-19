import T19PStarReadout
import T19ScopeBridge

/-! T19 的 P* 入口。原始预测 f 带任意局部成败。前沿、证书、选择和发令使用
    同一张物理量表。兼容入口的结论直接引用原 BoundEquivalenceGoal 与原 f。 -/
namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open LocalDecision T19Closure Coupling
open ATI.FourScore.Empirical
noncomputable section
variable {S G I X E A O Z : Type} {M : PurposeStructure.Model S A O}
variable {V : ATI.FourScore.Reader} {x : S} {p : AdvancePurpose M} {c : A}
variable (D : Data S G E) (f : A → Law (Row E)) (ms : List A) (old : Nat)
  (calls : G → G → Prop) (log : List (A × A))

def source (V : ATI.FourScore.Reader) (menu : A → Prop) (rel : A → A → Prop)
    (K : Prop → Prop) :=
  Sourced (observedTape D) (plain (observedTape D)) calls menu (tested log) rel
    (value D f V (endAt D f ms old)) K

theorem t19_star_top (menu : ∀ m, M.present x m ↔ m ∈ ms)
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (veto : source D f ms old calls log V (M.present x) (p.advances x) Not)
    (dom : Conforms p x) (sel : M.selected x c)
    (covered : ∀ m, M.present x m → m ≠ c → tested log m c) :
    ∀ H, frontAt D f ms ≤ H → GeneralChoice.Top (M.present x) (raw D f H) c := by
  have ok : supported D (projected f) calls V (endpoint D (projected f) ms old)
      (M.present x) log (p.advances x) Not := by
    unfold supported
    rw [score_eq]
    exact veto
  intro H le
  rw [← expected_eq]
  exact t19_veto D (projected f) ms calls log old menu fold units resp ok dom sel covered H le

/-- F̂ 取同一个选择程序在同一读数向量上的结果。 -/
def whole (V : ATI.FourScore.Reader) (rule : (A → Rat) → A) :=
  let v := value D f V (endAt D f ms old)
  v (rule v)

/-- D7 + P-SRC(ii) 足以约束选中项。没有给手段添加任何成功条件。 -/
theorem t19_star (menu : ∀ m, M.present x m ↔ m ∈ ms)
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (veto : source D f ms old calls log V (M.present x) (p.advances x) Not)
    (dom : Conforms p x) (sel : M.selected x c)
    (covered : ∀ m, M.present x m → m ≠ c → tested log m c)
    {rule : (A → Rat) → A}
    (issued : GeneralChoice.Uses rule (value D f V (endAt D f ms old)) c) :
    let B := endAt D f ms old
    let F := whole D f ms old V rule
    D.now ≤ B ∧ GeneralChoice.Top (M.present x) (raw D f B) c ∧
      F = raw D f B c ∧ (∀ m, M.present x m → 0 ≤ F - raw D f B m) ∧
      (∀ H, frontAt D f ms ≤ H → GeneralChoice.Top (M.present x) (raw D f H) c) := by
  let B := endAt D f ms old
  have allH := t19_star_top D f ms old calls log menu fold units resp veto dom sel covered
  have best := allH B (Nat.le_max_right _ _)
  have same : whole D f ms old V rule = raw D f B c := by
    change value D f V B (rule (value D f V B)) = _
    rw [← GeneralChoice.same_command issued,faithful D f fold units resp]
  refine ⟨now_le_end D (projected f) ms old,best,same,?_,allH⟩
  intro m hm
  rw [same]
  have le := best.2 m hm
  change 0 ≤ raw D f B c - raw D f B m
  grind only

variable {gs : G → AdvancePurpose M} {read : S → O} {star : G}
  {J : ContentReflection.Reflection S G}

/-- 全域的两两等价需要完成相应比较。直接在原物理预测上证明，
    不添加共同失败损失、调整余量或新目标。 -/
theorem t19_star_open (W : Meter) (R : OpenHistory.OpenRoot S G I X E)
    (target : OpenHistory.TargetMatch R x gs read star J)
    (decode : O → Law (Row E)) (menu : ∀ m, M.present x m ↔ m ∈ ms)
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (src : source D (beliefs M x decode) ms old calls log V (M.present x)
      ((gs star).advances x) id)
    (veto : source D (beliefs M x decode) ms old calls log V (M.present x)
      ((gs star).advances x) Not)
    (checked : ∀ m n, m ∈ ms → n ∈ ms → tested log m n) :
    let pred := beliefs M x decode
    let B := endAt D pred ms old
    OpenHistory.OpenGoal R x (view D pred W x (M.present x) B) gs read star := by
  let pred := beliefs M x decode
  let B := endAt D pred ms old
  have hk : D.now ≤ B := now_le_end D (projected pred) ms old
  refine ⟨OpenHistory.target_iff R x target,?_⟩
  intro m n hm hn
  have ord := ranked (observedTape D) (plain (observedTape D)) calls
    (local_accurate _ (fun _ => 0)) (menu := M.present x) (done := tested log)
    (rel := (gs star).advances x) (score := value D pred V B)
    src veto hm hn (checked m n ((menu m).mp hm) ((menu n).mp hn))
  rw [faithful D pred fold units resp] at ord
  apply ord.trans
  change _ ↔ OpenHistory.forecast R (view D pred W x (M.present x) B) m <
    OpenHistory.forecast R (view D pred W x (M.present x) B) n
  rw [signed_value D pred W x _ B R hk,signed_value D pred W x _ B R hk]
  grind only

theorem t19_star_bound (W : Meter) (R : RootReadout S G I X E)
    (target : OpenHistory.TargetMatch (OpenHistory.forget R) x gs read star J)
    (decode : O → Law (Row E)) (menu : ∀ m, M.present x m ↔ m ∈ ms)
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (src : source D (beliefs M x decode) ms old calls log V (M.present x)
      ((gs star).advances x) id)
    (veto : source D (beliefs M x decode) ms old calls log V (M.present x)
      ((gs star).advances x) Not)
    (checked : ∀ m n, m ∈ ms → n ∈ ms → tested log m n) :
    let pred := beliefs M x decode
    let B := endAt D pred ms old
    BoundEquivalenceGoal R (view D pred W x (M.present x) B) gs read x star :=
  t19_star_open D ms old calls log W (OpenHistory.forget R) target decode menu
    fold units resp src veto checked

/-- 同一物理预测程序的 P* 读数。每轮都这样解码，使历史棘轮也按根目的计算。 -/
def atRoot (L : Machine Z S G E A O) : Machine Z S G E A O :=
  { L with decode := fun o => push (L.decode o) forRoot }

theorem replay (L : Machine Z S G E A O) {h h' : Nat → Z} {t : Nat}
    (same : ∀ i, i ≤ t → h i = h' i) :
    B (atRoot L) h t = B (atRoot L) h' t ∧
    readout (atRoot L) h t = readout (atRoot L) h' t ∧
    command (atRoot L) h t = command (atRoot L) h' t := by
  obtain ⟨_,hb,_,hr,hc,_⟩ := extension_invariant (atRoot L) same
  exact ⟨hb,hr,hc⟩

theorem replay_value (L : Machine Z S G E A O) (h : Nat → Z) (t : Nat)
    (fold : ATI.FourScore.Fold.Fold L.reader) (units : UnitChange L.reader)
    (resp : ATI.FourScore.Fold.ProbabilityMatters L.reader) :
    readout (atRoot L) h t = raw (live L h t) (prediction L h t) (B (atRoot L) h t) := by
  change score (live L h t) (projected (prediction L h t)) L.reader (B (atRoot L) h t) = _
  rw [score_eq,faithful _ _ fold units resp]

/-- 将选择结论直接写到逐行的 D10 上。每行未来还可以产生不同前沿，
    当前棘轮作为共同下界。没有用任何行动成功或对未来前沿的预测假设。 -/
theorem t19_star_process (menu : ∀ m, M.present x m ↔ m ∈ ms)
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (veto : source D f ms old calls log V (M.present x) (p.advances x) Not)
    (dom : Conforms p x) (sel : M.selected x c)
    (covered : ∀ m, M.present x m → m ≠ c → tested log m c)
    (rest : A → Row E → List Nat) :
    let B := endAt D f ms old
    let q := fun m => mean (f m) (d10At D B (rest m) B)
    value D f V B = q ∧ GeneralChoice.Top (M.present x) q c := by
  let B := endAt D f ms old
  have e (m : A) : d10At D B (rest m) B = massAt D B := by
    funext b
    have le := (ATI.WindowOnly.exists_exact B (rest m b)).1.1
    rw [d10At,Nat.min_eq_left le,StarProcess.full]
    rfl
  have qeq : (fun m => mean (f m) (d10At D B (rest m) B)) = raw D f B :=
    funext fun m => congrArg (mean (f m)) (e m)
  dsimp only
  rw [qeq,faithful D f fold units resp]
  exact ⟨rfl,t19_star_top D f ms old calls log menu fold units resp veto dom sel covered B
    (Nat.le_max_right _ _)⟩

/-- 回到原事实域。当仍在持有的根满足有限过程的达成判准，
    自生成至当下的每个可达事实事件都已被联合域覆盖。 -/
theorem covered_past (R : OpenHistory.OpenRoot S G Nat X E) (g : G)
    (life : Lifecycle.Laws R.A R.context.timeline R.stateAt R.context.generated)
    (time : ∀ i j, R.context.timeline.le i j ↔ i ≤ j)
    (t : Nat) (ht : R.horizon t) (held : R.A.root (R.stateAt t) g)
    (base : Nat) (ends : List Nat) (lower : R.context.generated g ≤ base)
    (content : ∀ i, R.context.generated g ≤ i →
      (R.A.history.actual i = R.A.history.target g ↔ ATI.WindowOnly.Covers base ends i))
    (e : E) (start : R.context.generated g ≤ R.context.eventPosition e)
    (seen : R.context.eventPosition e ≤ t) :
    e ∈ R.events.events ↔ R.context.actualUniverseEvent e := by
  have pos := StarProcess.possible_of_content R.A g _ base ends lower
    (fun i hi => (R.context.birth_scope g i).mpr ((time _ _).mpr hi)) content
  exact OpenHistory.active_scope R life ht held pos e ((time _ _).mpr start) ((time _ _).mpr seen)

#print axioms t19_star_process
#print axioms covered_past
#print axioms t19_star
#print axioms t19_star_bound
#print axioms replay_value
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar
