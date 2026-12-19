import SourceClosure

/- T1 + T7：窗口固定在棘轮 B t，done 由已形成的试评模型决定。
   只依赖 Std。不引入 τ_R，τ_R 只是最后持有时刻的 B 值。 -/
namespace ATI.Reconstruction.HistoricalReversal.Process.WindowRatchet
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge JournalBoundary FinalBattle SourceClosure
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (R : RootReadout S G I P E) (r : PreviewRound S E B X A)

/-- 同一试评模型，只改窗口长度。 -/
def withLength (L : Nat) : PreviewRound S E B X A := { r with length := L }

/-- 手段 m 在时刻 k 的预计累计实现水平（同一模型、同一规则）。 -/
def level (m : A) (k : Nat) : Rat := mean (records r m) (fun C => Q C k)

/-- 预计余量的显式形式：共同事实参照减去窗口内增量。 -/
theorem forecast_eq (L : Nat) (m : A) :
    forecastRemaining R (withLength r L) m =
      mean r.background (fun b => rootRemaining R (r.base b)) -
        (level r m (r.start + L) - level r m r.start) := by
  unfold forecastRemaining level records withLength
  exact numerical R _ _ _ _ _ _ _ m

/-- 前沿上界：从 b 起，表征域中任意两手段的预计增量相同（严格零差）。 -/
def FrontierBound (represented : A → Prop) (b : Nat) : Prop :=
  ∀ m n, represented m → represented n → ∀ k, b ≤ k →
    level r m (k+1) - level r n (k+1) = level r m k - level r n k

/-- 前沿之后 gap 冻结。 -/
theorem gap_frozen {represented : A → Prop} {b : Nat}
    (fb : FrontierBound r represented b) {m n : A} (hm : represented m) (hn : represented n) :
    ∀ j, level r m (b + j) - level r n (b + j) = level r m b - level r n b := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have := fb m n hm hn (b + j) (Nat.le_add_right b j)
    rw [← Nat.add_assoc, this, ih]

/-- (T1) 窗口不变性：端点越过前沿后，任意两手段的预计余量排序与窗口长度无关。 -/
theorem window_invariant {represented : A → Prop} {b : Nat}
    (fb : FrontierBound r represented b) {m n : A} (hm : represented m) (hn : represented n)
    {L L' : Nat} (hL : b ≤ r.start + L) (hL' : b ≤ r.start + L') :
    (forecastRemaining R (withLength r L) m < forecastRemaining R (withLength r L) n ↔
      forecastRemaining R (withLength r L') m < forecastRemaining R (withLength r L') n) := by
  rw [forecast_eq, forecast_eq, forecast_eq, forecast_eq]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hL
  obtain ⟨j', hj'⟩ := Nat.exists_eq_add_of_le hL'
  have e := gap_frozen r fb hm hn j
  have e' := gap_frozen r fb hm hn j'
  rw [hj, hj']
  grind only

/-- (T7 口子一) 截断即丢失非零预计差：若 k 处两手段增量不同，
    则窗口止于 k 与止于 k+1 给出的两手段余量差不同。 -/
theorem truncation_drops {m n : A} {k L : Nat} (hk : r.start + L = k)
    (differ : level r m (k+1) - level r n (k+1) ≠ level r m k - level r n k) :
    forecastRemaining R (withLength r L) m - forecastRemaining R (withLength r L) n ≠
      forecastRemaining R (withLength r (L+1)) m - forecastRemaining R (withLength r (L+1)) n := by
  rw [forecast_eq, forecast_eq, forecast_eq, forecast_eq, ← Nat.add_assoc, hk]
  intro h; apply differ; grind only

/-- 棘轮：B 0 = b 0，B (t+1) = max (B t) (b (t+1))。 -/
def ratchet (front : Nat → Nat) : Nat → Nat
  | 0 => front 0
  | t+1 => max (ratchet front t) (front (t+1))

theorem front_le_ratchet (front : Nat → Nat) : ∀ t, front t ≤ ratchet front t
  | 0 => Nat.le_refl _
  | _+1 => Nat.le_max_right _ _

theorem ratchet_mono (front : Nat → Nat) {s t : Nat} (h : s ≤ t) :
    ratchet front s ≤ ratchet front t := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)

/-- τ_R 只是记号：最后持有时刻的棘轮值。 -/
def tauR (front : Nat → Nat) (last : Nat) : Nat := ratchet front last

/-- (T1) 在决策时刻 t，窗口取到 B t，与取到任何更远端点（包括 τ_R）排序相同；
    不需要知道 τ_R。 -/
theorem ratchet_window_order (front : Nat → Nat) {t last : Nat} (ht : t ≤ last)
    {represented : A → Prop} (fb : FrontierBound r represented (front t))
    {m n : A} (hm : represented m) (hn : represented n)
    {L : Nat} (hL : r.start + L = ratchet front t)
    {L' : Nat} (hL' : r.start + L' = tauR front last) :
    (forecastRemaining R (withLength r L) m < forecastRemaining R (withLength r L) n ↔
      forecastRemaining R (withLength r L') m < forecastRemaining R (withLength r L') n) :=
  window_invariant R r fb hm hn (hL ▸ front_le_ratchet front t)
    (hL' ▸ Nat.le_trans (front_le_ratchet front t) (ratchet_mono front ht))

/-- (T1) 下降规范的推进关系在 B t 窗口与任何越过前沿的窗口上相同。 -/
theorem descent_window_invariant {represented : A → Prop} {b : Nat}
    (fb : FrontierBound r represented b) {L L' : Nat}
    (hL : b ≤ r.start + L) (hL' : b ≤ r.start + L') {m n : A}
    (hm : represented m) (hn : represented n) :
    (descentV R (withLength r L)).better m n ↔ (descentV R (withLength r L')).better m n :=
  window_invariant R r fb hm hn hL hL'

/-! ## T7 口子二：done 由已形成的试评模型决定 -/

/-- 已完成比较 = 两手段都在同一试评模型的表征域中（模型用同一规则算出两边记录）。
    只依赖 r，不依赖任何推进关系。 -/
def formedDone (m n : A) : Prop := r.represented m ∧ r.represented n

/-- done 不可选：它对推进关系没有任何依赖（定义上只读 r）。 -/
theorem done_not_chosen (D D' : A → A → Prop) (m n : A) :
    (fun (_ : A → A → Prop) => formedDone r m n) D = (fun _ => formedDone r m n) D' := rfl

variable (calls : S → G → G → Prop) (x : S) (V : ATI.FourScore.Reader)

/-- 表征域一致时，模型形成的 done 覆盖全部在场手段，于是来源封闭直接给出 Constitutive；
    不能再靠声明“未完成”逃避约束。 -/
theorem closure_full_of_formed (ok : ¬ RootAuthority.Der R (fun _ => False))
    (audit : ATI.FourScore.Origin.Audit V) {p : AdvancePurpose M}
    (same : SamePreviewDomain (M := M) x r)
    (src : Sourced (M := M) r R calls x V (formedDone r) (p.advances x))
    (veto : VetoSourced (M := M) r R calls x V (formedDone r) (p.advances x)) :
    Constitutive r x p :=
  ⟨V, audit, fun _ _ hm hn => closure_partial r R calls x V ok src veto hm hn
    ⟨(same _).mp hm, (same _).mp hn⟩⟩

/-- 合并：Updated + 来源封闭（done 由模型形成）⟹ 原始目标；
    且该目标的推进部分在 B t 窗口与任何越过前沿的窗口上相同。 -/
theorem closed_on_formed {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    (up : Self.Updated R gs read x star)
    (ok : ¬ RootAuthority.Der R (fun _ => False)) (pg : Progressed R x)
    (audit : ATI.FourScore.Origin.Audit V)
    {q : Rat} (base : Prefix r (M.present x) q)
    (same : SamePreviewDomain (M := M) x r)
    (src : Sourced (M := M) r R calls x V (formedDone r) ((gs star).advances x))
    (veto : VetoSourced (M := M) r R calls x V (formedDone r) ((gs star).advances x)) :
    BoundEquivalenceGoal R r gs read x star :=
  (goal_iff_constitutive r R x V up ok pg audit base).mpr
    (closure_full_of_formed R r calls x V ok audit same src veto)

#print axioms window_invariant
#print axioms truncation_drops
#print axioms ratchet_window_order
#print axioms descent_window_invariant
#print axioms closure_full_of_formed
#print axioms closed_on_formed
end
end ATI.Reconstruction.HistoricalReversal.Process.WindowRatchet
