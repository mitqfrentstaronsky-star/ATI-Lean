import T19SEProb
import T19PastError
import T19TargetIdentity

/-!
# 从两项修正检验到原始物理表上的选择

首三个定理不走原 FoldReduction 的期望证明。独立的事实过去只用于事后核对。
最后一个兼容入口保留旧联合闭包模型与两条来源要求。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar
open ForwardDefinition AdvanceDefinition LocalDecision Coupling SameQuantity
open ATI.FourScore.Signal ATI.FourScore.Origin T19Closure EstimateFix.Conditional
noncomputable section
variable {S G I X E A O : Type} {M : PurposeStructure.Model S A O}
variable {V : ATI.FourScore.Reader} {N : ATI.FourScore.Signal.Model}
variable {x : S} {p : AdvancePurpose M} {c : A}
variable (D : Data S G E) (f : A → Law (Row E)) (ms : List A) (old : Nat)
  (calls : G → G → Prop) (log : List (A × A))

theorem signal_reading (h : SEProb V N) (k : Nat) : value D f V k = raw D f k := by
  funext m
  have g : ATI.FourScore.Good (sheetAt D f k m) := by
    rw [← sheet_eq]
    exact good D (projected f) k m
  exact seprob_expected h _ g

/-- 沿真正比较过的否决路径传递。对直接比较的情形，D7 由 direct_routes 接入。 -/
theorem signal_paths (menu : ∀ m, M.present x m ↔ m ∈ ms) (h : SEProb V N)
    (veto : source D f ms old calls log V (M.present x) (p.advances x) Not)
    (sel : M.selected x c)
    (paths : ∀ m, M.present x m → Route (M.present x) (tested log) (p.advances x) m c) :
    ∀ H, frontAt D f ms ≤ H → GeneralChoice.Top (M.present x) (raw D f H) c := by
  have hc := M.selected_present x c sel
  intro H lim
  refine ⟨hc,?_⟩
  intro m hm
  have le : value D f V (endAt D f ms old) m ≤ value D f V (endAt D f ms old) c :=
    route_le (observedTape D) calls veto (paths m hm)
  rw [signal_reading D f h,← expected_eq D f] at le
  rw [← expected_eq D f]
  exact Rat.not_lt.mp fun gt => (Rat.not_lt.mpr le)
    ((window_order D (projected f) ms ((menu m).mp hm) ((menu c).mp hc) old H lim).mpr gt)

/-- 结论同时保留原 T19 的预计最优、发令校准、余量非负和延窗性质。
    hist 量化在结论内，不向事前规则透露事实。 -/
theorem t19_signal_fact (menu : ∀ m, M.present x m ↔ m ∈ ms) (h : SEProb V N)
    (veto : source D f ms old calls log V (M.present x) (p.advances x) Not)
    (dom : Conforms p x) (sel : M.selected x c)
    (covered : ∀ m, M.present x m → m ≠ c → tested log m c)
    {rule : (A → Rat) → A}
    (issued : GeneralChoice.Uses rule (value D f V (endAt D f ms old)) c) :
    let B := endAt D f ms old
    let F := whole D f ms old V rule
    D.now ≤ B ∧ GeneralChoice.Top (M.present x) (raw D f B) c ∧
      F = raw D f B c ∧ (∀ m, M.present x m → 0 ≤ F - raw D f B m) ∧
      (∀ H, frontAt D f ms ≤ H → GeneralChoice.Top (M.present x) (raw D f H) c) ∧
      Balanced (fun i : {i // i ∈ (f c).rows} => massAt D B i.1.1 - F) ∧
      (∀ hist : Record E, endAt (withPast D hist) f ms old = B ∧
        GeneralChoice.Top (M.present x) (raw (withPast D hist) f B) c ∧
        ∀ actual : Row E, massAt (withPast D hist) B actual - F =
          discrepancy D hist + (laterMass D B actual - mean (f c) (laterMass D B))) := by
  intro B F
  have le : D.now ≤ B := now_le_end D (projected f) ms old
  have allH := signal_paths D f ms old calls log menu h veto sel (direct_routes log dom sel covered)
  have top := allH B (Nat.le_max_right _ _)
  have eq : F = raw D f B c := by
    change value D f V B (rule (value D f V B)) = _
    rw [← GeneralChoice.same_command issued,signal_reading D f h]
  refine ⟨le,top,eq,?_,allH,?_,?_⟩
  · intro m hm
    rw [eq]
    have := top.2 m hm
    grind only
  · rw [eq]
    exact estimate_balanced D f B c
  · intro hist
    refine ⟨window_invariant D f hist ms old,⟨top.1,?_⟩,?_⟩
    · intro m hm
      have a := top.2 m hm
      have b := gap_invariant D f hist B le m c
      grind only
    · intro actual
      rw [eq]
      exact actual_error D f hist actual B le c

variable {gs : G → AdvancePurpose M} {read : S → O} {star : G}

/-- 联合闭包的双向等价另需两种来源与全域比较。 -/
theorem t19_signal_held (W : Meter) (R : OpenHistory.OpenRoot S G I X E)
    (held : Normative.Equivalent (Self.contentOf gs read x star) (OpenHistory.joint R))
    (decode : O → Law (Row E)) (menu : ∀ m, M.present x m ↔ m ∈ ms)
    (h : SEProb V N)
    (src : source D (beliefs M x decode) ms old calls log V (M.present x)
      ((gs star).advances x) id)
    (veto : source D (beliefs M x decode) ms old calls log V (M.present x)
      ((gs star).advances x) Not)
    (checked : ∀ m n, m ∈ ms → n ∈ ms → tested log m n) :
    let pred := beliefs M x decode
    let B := endAt D pred ms old
    OpenHistory.OpenGoal R x (view D pred W x (M.present x) B) gs read star := by
  obtain ⟨fold,units,resp⟩ := (seprob_iff N).mp h
  exact t19_star_held D ms old calls log W R held decode menu fold units resp src veto checked

#print axioms signal_reading
#print axioms signal_paths
#print axioms t19_signal_fact
#print axioms t19_signal_held
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar
