import T19OpenHistory

/-!
旧工程的精确接口。正向翻译将旧 P-SRC 的证书送入不需要终局的版本。
反向仅检验兼容性，在旧类型上允许调用原本的终局校准。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.OpenHistory.Legacy
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge JournalBoundary FinalBattle
open LocalDecision
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (r : PreviewRound S E B X A) (R : RootReadout S G I P E)
  (calls : S → G → G → Prop) (x : S) (V : ATI.FourScore.Reader)

/-- 在旧类型下再加上目标身份，确实得到特定阶段上的目标达成。
    此引理单独保留旧终局要求，不参与去终局的主证明。 -/
theorem old_terminal_target {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    {J : ContentReflection.Reflection S G} (h : TargetMatch (forget R) x gs read star J) :
    (gs star).purpose.target (read (R.stage R.finish)) :=
  (target_iff (forget R) x h _).mpr ((joint_iff (forget R) _).mp (factual_finish R))

/-- 旧类型的历史比较与过滤到当下的切口比较一致。 -/
theorem old_order (a b : S) (sa : Seen R x a) (sb : Seen R x b) :
    historicalBetter R a b ↔ richer (tape (forget R) x) a b := by
  rw [factual_advance,order_iff (tape (forget R) x) (a := a) (b := b) sa sb,
    cut_exact (forget R) x b sb,cut_exact (forget R) x a sa]
  change rootRemaining R a < rootRemaining R b ↔ rootAccumulated R b < rootAccumulated R a
  have h := Identity.balance R b a
  grind only

theorem convert_start (ok : ¬ RootAuthority.Der R (fun _ => False))
    (K : Prop → Prop) {p : G} (root : R.A.root x p) (o a b : S)
    (so : Seen R x o) (sa : Seen R x a) (sb : Seen R x b) (z w k t : Rat)
    (lp : RootAuthority.Der R (Identity.insert R o a z))
    (rp : RootAuthority.Der R (Identity.insert R o b w))
    (hk : 0 < k) (j : K (historicalBetter R a b)) :
    Certificate (tape (forget R) x) (justified (forget R)) (calls x) K p (k*z+t) (k*w+t) := by
  let W := forget R
  have gap : z - w = pastQ W a - pastQ W b :=
    pair_gap W ok (fun _ => rootAccumulated R (R.stage R.finish)) o a b z w lp rp
  let u := pastQ W a - pastQ W o
  let v := pastQ W b - pastQ W o
  let d := w - v
  have zu : z = u + d := by unfold d v u; grind only
  have wv : w = v + d := by unfold d; grind only
  have e1 : k*z+t = k*u+(k*d+t) := by rw [zu,Rat.mul_add]; grind only
  have e2 : k*w+t = k*v+(k*d+t) := by rw [wv,Rat.mul_add]; grind only
  have j' : K (richer (tape W x) a b) :=
    Eq.mp (congrArg K (propext (old_order R x a b sa sb))) j
  rw [e1,e2]
  exact .start root o a b so sa sb u v k (k*d+t)
    ((segment_exact W ok o a u).mpr rfl) ((segment_exact W ok o b v).mpr rfl) hk j'


theorem convert_yes (ok : ¬ RootAuthority.Der R (fun _ => False)) {p u v}
    (h : LicenseP r R calls x V p u v) :
    Certificate (tape (forget R) x) (justified (forget R)) (calls x) id p
      (aAmount r V u) (aAmount r V v) := by
  induction h with
  | start root o a b so sa sb z w k t lp rp hk j =>
    exact convert_start R calls x ok id root o a b so sa sb z w k t lp rp hk j
  | delegate op e _ ih => exact .delegate op e ih
  | left step _ ih => rw [astep_conserved r V step]; exact ih
  | right step _ ih => rw [astep_conserved r V step]; exact ih

theorem convert_no (ok : ¬ RootAuthority.Der R (fun _ => False)) {p u v}
    (h : RefusalP r R calls x V p u v) :
    Certificate (tape (forget R) x) (justified (forget R)) (calls x) Not p
      (aAmount r V u) (aAmount r V v) := by
  induction h with
  | start root o a b so sa sb z w k t lp rp hk j =>
    exact convert_start R calls x ok Not root o a b so sa sb z w k t lp rp hk j
  | delegate op e _ ih => exact .delegate op e ih
  | left step _ ih => rw [astep_conserved r V step]; exact ih
  | right step _ ih => rw [astep_conserved r V step]; exact ih

/-- 以下两个反向引理只用来检查新证书没有额外赋予旧接口任何判定。
    它们不在两条总定理的依赖链上。 -/
theorem restore_yes (ok : ¬ RootAuthority.Der R (fun _ => False)) {p u v}
    (h : Certificate (tape (forget R) x) (justified (forget R)) (calls x) id p u v) :
    LicenseP r R calls x V p (.num u) (.num v) := by
  induction h with
  | start root o a b so sa sb z w k t lp rp hk j =>
    exact .start root o a b so sa sb z w k t
      ((RootAuthority.segment R ok o a z).mpr ((segment_exact (forget R) ok o a z).mp lp))
      ((RootAuthority.segment R ok o b w).mpr ((segment_exact (forget R) ok o b w).mp rp))
      hk ((old_order R x a b sa sb).mpr j)
  | delegate op e _ ih => exact .delegate op e ih

theorem yes_iff (ok : ¬ RootAuthority.Der R (fun _ => False)) (p : G) (m n : A) :
    LicenseP r R calls x V p (.ask m) (.ask n) ↔
      Certificate (tape (forget R) x) (justified (forget R)) (calls x) id p
        (vRead r V resolved m) (vRead r V resolved n) :=
  ⟨fun h => convert_yes r R calls x V ok h,
   fun h => .left (.read m) (.right (.read n) (restore_yes r R calls x V ok h))⟩

theorem restore_no (ok : ¬ RootAuthority.Der R (fun _ => False)) {p u v}
    (h : Certificate (tape (forget R) x) (justified (forget R)) (calls x) Not p u v) :
    RefusalP r R calls x V p (.num u) (.num v) := by
  induction h with
  | start root o a b so sa sb z w k t lp rp hk j =>
    exact .start root o a b so sa sb z w k t
      ((RootAuthority.segment R ok o a z).mpr ((segment_exact (forget R) ok o a z).mp lp))
      ((RootAuthority.segment R ok o b w).mpr ((segment_exact (forget R) ok o b w).mp rp))
      hk (fun h => j ((old_order R x a b sa sb).mp h))
  | delegate op e _ ih => exact .delegate op e ih

theorem no_iff (ok : ¬ RootAuthority.Der R (fun _ => False)) (p : G) (m n : A) :
    RefusalP r R calls x V p (.ask m) (.ask n) ↔
      Certificate (tape (forget R) x) (justified (forget R)) (calls x) Not p
        (vRead r V resolved m) (vRead r V resolved n) :=
  ⟨fun h => convert_no r R calls x V ok h,
   fun h => .left (.read m) (.right (.read n) (restore_no r R calls x V ok h))⟩


open ATI.FourScore.Empirical in
/-- 与原 t19_final_fold 完全相同的入参与结论，重走不需要 R.completed 投影的证明。 -/
theorem t19_final_fold_via_open {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    {J : ContentReflection.Reflection S G} {birth : Nat} {c : A}
    (front : Nat → Nat) (t : Nat)
    (reflected : T19Review.ReflectionInput R x gs read star J)
    (h : T19Review.PStarRound r R star birth (WindowRatchet.ratchet front t))
    (base : T19Review.BaseRecords r R)
    (fb : WindowRatchet.FrontierBound r (M.present x) (front t))
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (same : SamePreviewDomain (M := M) x r)
    (src : SourceClosure.Sourced (M := M) r R calls x V (WindowRatchet.formedDone r) ((gs star).advances x))
    (veto : SourceClosure.VetoSourced (M := M) r R calls x V (WindowRatchet.formedDone r) ((gs star).advances x))
    (dom : Conforms (gs star) x) (sel : M.selected x c)
    {rule : (A → Rat) → A} (issued : GeneralChoice.Uses rule (vRead r V resolved) c) :
    let F := Origin.fullHat r (Origin.simulate r rule (vRead r V resolved)) V resolved
    BoundEquivalenceGoal R r gs read x star ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    (∀ m, M.present x m → forecastRemaining R r c ≤ forecastRemaining R r m) ∧
    F = prior r resolved c ∧
    (∀ m, M.present x m → 0 ≤ F - prior r resolved m) ∧
    (∀ L', front t ≤ r.start + L' → ∀ m n, M.present x m → M.present x n →
      ((descentV R r).better m n ↔ (descentV R (WindowRatchet.withLength r L')).better m n)) := by
  have target : TargetMatch (forget R) x gs read star J := ⟨reflected.content,reflected.own⟩
  have window : HistoryWindow (forget R) r star birth (WindowRatchet.ratchet front t) :=
    ⟨h.generated,h.active,h.endpoint,h.noEarlier,h.units⟩
  refine t19_final_open (forget R) x r calls V front t target window base fb ok
    fold units resp (fun m => (same m).mp) ?_ ?_ dom sel issued
  · intro m n hm hn hd adv
    obtain ⟨p,l⟩ := src m n hm hn hd adv
    exact ⟨p,convert_yes r R calls x V ok l⟩
  · intro m n hm hn hd bad
    obtain ⟨p,l⟩ := veto m n hm hn hd bad
    exact ⟨p,convert_no r R calls x V ok l⟩

#print axioms yes_iff
#print axioms no_iff
#print axioms t19_final_fold_via_open
end
end ATI.Reconstruction.HistoricalReversal.Process.OpenHistory.Legacy
