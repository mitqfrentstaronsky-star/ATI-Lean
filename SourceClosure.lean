import FinalBattle

/- 规范来源封闭：持有的严格推进与对严格推进的否决都必须有根推导。
   在已完成比较的范围 done 内，这两条加上一致性就决定推进关系；
   全范围时推出 Constitutive，不把它写进定义。 -/
namespace ATI.Reconstruction.HistoricalReversal.Process.SourceClosure
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge JournalBoundary FinalBattle
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (r : PreviewRound S E B X A) (R : RootReadout S G I P E)
  (calls : S → G → G → Prop) (x : S) (V : ATI.FourScore.Reader)

/-- 无来源不得推进：持有的每个严格推进都有某个根出发的过去许可推导。 -/
def Sourced (done : A → A → Prop) (D : A → A → Prop) : Prop :=
  ∀ m n, M.present x m → M.present x n → done m n → D m n →
    ∃ g, LicenseP r R calls x V g (.ask m) (.ask n)

/-- 无来源不得否决：不让 m 胜过 n 生效，必须有某个根出发的过去拒绝推导。 -/
def VetoSourced (done : A → A → Prop) (D : A → A → Prop) : Prop :=
  ∀ m n, M.present x m → M.present x n → done m n → ¬ D m n →
    ∃ g, RefusalP r R calls x V g (.ask m) (.ask n)

/-- 部分版本：在已完成的比较上，推进关系就是读数严格序。
    不用 Progressed、Audit、选择或日志，只用一致性。 -/
theorem closure_partial (ok : ¬ RootAuthority.Der R (fun _ => False))
    {done D : A → A → Prop}
    (src : Sourced (M := M) r R calls x V done D)
    (veto : VetoSourced (M := M) r R calls x V done D)
    {m n : A} (hm : M.present x m) (hn : M.present x n) (hd : done m n) :
    D m n ↔ vRead r V resolved n < vRead r V resolved m := by
  constructor
  · intro h
    obtain ⟨g, l⟩ := src m n hm hn hd h
    exact soundA r R calls x V ok (licenseP_sub r R calls x V l)
  · intro lt
    refine Classical.byContradiction fun h => ?_
    obtain ⟨g, l⟩ := veto m n hm hn hd h
    exact soundA_no r R calls x V ok (refusalP_sub r R calls x V l) lt

/-- 全范围：来源封闭 + Audit ⟹ Constitutive。 -/
theorem closure_constitutive (ok : ¬ RootAuthority.Der R (fun _ => False))
    (audit : ATI.FourScore.Origin.Audit V) {p : AdvancePurpose M}
    (src : Sourced (M := M) r R calls x V (fun _ _ => True) (p.advances x))
    (veto : VetoSourced (M := M) r R calls x V (fun _ _ => True) (p.advances x)) :
    Constitutive r x p :=
  ⟨V, audit, fun _ _ hm hn => closure_partial r R calls x V ok src veto hm hn trivial⟩

/-- 非空：在 Progressed 下，读数严格序本身满足两条来源要求（来源封闭可以被满足）。 -/
theorem closure_satisfiable (ok : ¬ RootAuthority.Der R (fun _ => False))
    {p : G} (root : R.A.root x p) (pg : Progressed R x) (done : A → A → Prop) :
    Sourced (M := M) r R calls x V done (fun m n => vRead r V resolved n < vRead r V resolved m) ∧
    VetoSourced (M := M) r R calls x V done (fun m n => vRead r V resolved n < vRead r V resolved m) :=
  ⟨fun m n _ _ _ lt => ⟨p, licenseP_complete r R calls x V ok root pg m n lt⟩,
   fun m n _ _ _ nlt => ⟨p, refusalP_complete r R calls x V ok root pg m n (Rat.not_lt.mp nlt)⟩⟩

/-- 原始目标：Updated（来源只有 star，且其内容是联合闭包）+ 来源封闭 ⟹ BoundEquivalenceGoal。 -/
theorem closure_goal {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    (up : Self.Updated R gs read x star)
    (ok : ¬ RootAuthority.Der R (fun _ => False)) (pg : Progressed R x)
    (audit : ATI.FourScore.Origin.Audit V)
    {q : Rat} (base : Prefix r (M.present x) q)
    (src : Sourced (M := M) r R calls x V (fun _ _ => True) ((gs star).advances x))
    (veto : VetoSourced (M := M) r R calls x V (fun _ _ => True) ((gs star).advances x)) :
    BoundEquivalenceGoal R r gs read x star :=
  (goal_iff_constitutive r R x V up ok pg audit base).mpr
    (closure_constitutive r R calls x V ok audit src veto)

/-! ## 边界：来源封闭不会任意泛化 -/

/-- (B1) 不强迫比较：未完成的比较上没有任何要求，空关系、任意关系都满足。 -/
theorem vacuous_outside {D : A → A → Prop} :
    Sourced (M := M) r R calls x V (fun _ _ => False) D ∧
    VetoSourced (M := M) r R calls x V (fun _ _ => False) D :=
  ⟨fun _ _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩

/-- (B2) 只看已完成的部分：两个关系在 done 上一致，则来源封闭对二者同真同假。 -/
theorem local_only {done D D' : A → A → Prop}
    (agree : ∀ m n, M.present x m → M.present x n → done m n → (D m n ↔ D' m n)) :
    (Sourced (M := M) r R calls x V done D ∧ VetoSourced (M := M) r R calls x V done D) ↔
    (Sourced (M := M) r R calls x V done D' ∧ VetoSourced (M := M) r R calls x V done D') := by
  constructor
  · rintro ⟨s, v⟩
    exact ⟨fun m n hm hn hd h => s m n hm hn hd ((agree m n hm hn hd).mpr h),
      fun m n hm hn hd h => v m n hm hn hd (fun h' => h ((agree m n hm hn hd).mp h'))⟩
  · rintro ⟨s, v⟩
    exact ⟨fun m n hm hn hd h => s m n hm hn hd ((agree m n hm hn hd).mp h),
      fun m n hm hn hd h => v m n hm hn hd (fun h' => h ((agree m n hm hn hd).mpr h'))⟩

/-- (B3) 范围越小要求越少：done 缩小，封闭仍成立（单调，不向外扩张）。 -/
theorem shrink {done done' D : A → A → Prop} (sub : ∀ m n, done' m n → done m n)
    (h : Sourced (M := M) r R calls x V done D ∧ VetoSourced (M := M) r R calls x V done D) :
    Sourced (M := M) r R calls x V done' D ∧ VetoSourced (M := M) r R calls x V done' D :=
  ⟨fun m n hm hn hd => h.1 m n hm hn (sub m n hd),
   fun m n hm hn hd => h.2 m n hm hn (sub m n hd)⟩

/-- (B4) 只在已比较的对手上排除劣势：选中 c，仅对与 c 完成比较的 m 得出 m 不高于 c。 -/
theorem partial_top (ok : ¬ RootAuthority.Der R (fun _ => False))
    {done : A → A → Prop} {p : AdvancePurpose M} {c : A}
    (src : Sourced (M := M) r R calls x V done (p.advances x))
    (veto : VetoSourced (M := M) r R calls x V done (p.advances x))
    (dom : Conforms p x) (sel : M.selected x c)
    {m : A} (hm : M.present x m) (hd : done m c) :
    vRead r V resolved m ≤ vRead r V resolved c := by
  have perm := dom c sel
  have no : ¬ p.advances x m c := fun h => perm.2.2 ⟨m, hm, h⟩
  have := mt (closure_partial r R calls x V ok src veto hm perm.1 hd).mpr no
  exact Rat.not_lt.mp this

/-- (B5) 不推出完整最大化：done 为空时，任意 Conforms 的选择都与封闭相容，
    即使存在读数更高的手段。最大化只来自比较覆盖。 -/
theorem no_max_without_coverage {p : AdvancePurpose M} :
    Sourced (M := M) r R calls x V (fun _ _ => False) (p.advances x) ∧
    VetoSourced (M := M) r R calls x V (fun _ _ => False) (p.advances x) :=
  vacuous_outside r R calls x V

#print axioms local_only
#print axioms partial_top

/-! ## 来源与生成：规范来源只由目的提供；生成本身不需要规范来源 -/

/-- 每个许可推导都从某个根目的出发（委托也只是传递）。 -/
theorem license_from_purpose {g : G} {u v : Self.Form A}
    (l : LicenseP r R calls x V g u v) : ∃ p, R.A.root x p := by
  induction l with
  | start root => exact ⟨_, root⟩
  | delegate _ _ _ ih => exact ih
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih

/-- 每个拒绝推导都从某个根目的出发。没有目的，就没有否决。 -/
theorem refusal_from_purpose {g : G} {u v : Self.Form A}
    (l : RefusalP r R calls x V g u v) : ∃ p, R.A.root x p := by
  induction l with
  | start root => exact ⟨_, root⟩
  | delegate _ _ _ ih => exact ih
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih

/-- 无根则无规范效力：没有任何根目的时，许可与拒绝都不存在。 -/
theorem no_purpose_no_norm (none : ∀ p, ¬ R.A.root x p) {g : G} {u v : Self.Form A} :
    ¬ LicenseP r R calls x V g u v ∧ ¬ RefusalP r R calls x V g u v :=
  ⟨fun l => let ⟨p, h⟩ := license_from_purpose r R calls x V l; none p h,
   fun l => let ⟨p, h⟩ := refusal_from_purpose r R calls x V l; none p h⟩

/-- 生成不需要来源：来源封闭对根是怎样产生的没有任何要求。
    任何根（无论由物理或生理过程诱发）都能成为来源，前提只有一致性与实际推进。 -/
theorem genesis_free (ok : ¬ RootAuthority.Der R (fun _ => False))
    {p : G} (root : R.A.root x p) (pg : Progressed R x) (done : A → A → Prop) :
    Sourced (M := M) r R calls x V done (fun m n => vRead r V resolved n < vRead r V resolved m) ∧
    VetoSourced (M := M) r R calls x V done (fun m n => vRead r V resolved n < vRead r V resolved m) :=
  closure_satisfiable r R calls x V ok root pg done

#print axioms no_purpose_no_norm
#print axioms genesis_free

#print axioms closure_partial
#print axioms closure_constitutive
#print axioms closure_satisfiable
#print axioms closure_goal
end
end ATI.Reconstruction.HistoricalReversal.Process.SourceClosure
