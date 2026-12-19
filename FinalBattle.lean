import JournalBoundary

/- 最后一步：D_lic ⟹ D_held 的规范来源。
   不加公理。把“目的按自身目标推进量比较”（D7）与“比较经由估计”（D23）
   和 O-FC 的三项误差检验（Audit）合写成一个构成性条件 Constitutive，
   然后证明：原始目标 BoundEquivalenceGoal ⟺ Constitutive (gs star)。
   拒绝让许可判断支配选择 ⟹ 推进关系不是任何经审计的自身目标读数
   ⟹ 与构成性目的不是同一推进关系。 -/
namespace ATI.Reconstruction.HistoricalReversal.Process.FinalBattle
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge JournalBoundary
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (r : PreviewRound S E B X A) (R : RootReadout S G I P E)
  (calls : S → G → G → Prop) (x : S) (V : ATI.FourScore.Reader)

/-- 构成性条件：目的在 x 的严格推进关系，是对其自身目标记录的某个读数的严格序，
    且该读数通过三项误差检验（sure / complements / masked）。
    读数 W 由目的自己给出，不要求等于 V，也不要求是期望。 -/
def Constitutive (p : AdvancePurpose M) : Prop :=
  ∃ W : ATI.FourScore.Reader, ATI.FourScore.Origin.Audit W ∧
    ∀ m n, M.present x m → M.present x n →
      (p.advances x m n ↔ vRead r W resolved n < vRead r W resolved m)

/-- 任意两个经审计的读数在同一记录上给出同一严格序（unique_value 的推论）。 -/
theorem audited_agree {W W' : ATI.FourScore.Reader}
    (h : ATI.FourScore.Origin.Audit W) (h' : ATI.FourScore.Origin.Audit W') (m n : A) :
    vRead r W resolved n < vRead r W resolved m ↔
      vRead r W' resolved n < vRead r W' resolved m := by
  rw [vRead_eq_prior r h, vRead_eq_prior r h, vRead_eq_prior r h', vRead_eq_prior r h']

/-- 许可判断就是经审计读数的严格序（仅过去切口，来自 generatedPast）。 -/
theorem licensed_iff_read {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    (up : Self.Updated R gs read x star)
    (ok : ¬ RootAuthority.Der R (fun _ => False)) (pg : Progressed R x)
    (audit : ATI.FourScore.Origin.Audit V)
    {q : Rat} (base : Prefix r (M.present x) q)
    {m n : A} (hm : M.present x m) (hn : M.present x n) :
    licensed r R calls x V star m n ↔ vRead r V resolved n < vRead r V resolved m := by
  have g := (generatedPast r R calls x V up ok pg audit base).2.2 m n hm hn
  refine g.trans ?_
  change forecastRemaining R r m < forecastRemaining R r n ↔ _
  rw [← physical_advance_iff R r m n, vRead_order r audit base hm hn]

/-- 主定理：原始目标 ⟺ 被持有的 P* 满足构成性条件。 -/
theorem goal_iff_constitutive {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    (up : Self.Updated R gs read x star)
    (ok : ¬ RootAuthority.Der R (fun _ => False)) (pg : Progressed R x)
    (audit : ATI.FourScore.Origin.Audit V)
    {q : Rat} (base : Prefix r (M.present x) q) :
    BoundEquivalenceGoal R r gs read x star ↔ Constitutive r x (gs star) := by
  rw [originalGoal_iff r R (fun _ _ _ => False) x V up ok pg audit base]
  constructor
  · intro h
    exact ⟨V, audit, fun m n hm hn =>
      (h m n hm hn).trans (licensed_iff_read r R (fun _ _ _ => False) x V up ok pg audit base hm hn)⟩
  · rintro ⟨W, hW, rep⟩ m n hm hn
    exact (rep m n hm hn).trans ((audited_agree r hW audit m n).trans
      (licensed_iff_read r R (fun _ _ _ => False) x V up ok pg audit base hm hn).symm)

/-- 拒绝：许可判断成立而持有目的不据此判 m 优于 n，则持有目的不满足构成性条件。 -/
theorem refusal_not_constitutive {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    (up : Self.Updated R gs read x star)
    (ok : ¬ RootAuthority.Der R (fun _ => False)) (pg : Progressed R x)
    (audit : ATI.FourScore.Origin.Audit V)
    {q : Rat} (base : Prefix r (M.present x) q)
    {m n : A} (hm : M.present x m) (hn : M.present x n)
    (lic : licensed r R calls x V star m n) (no : ¬ (gs star).advances x m n) :
    ¬ Constitutive r x (gs star) := fun c =>
  no ((((originalGoal_iff r R calls x V up ok pg audit base).mp
    ((goal_iff_constitutive r R x V up ok pg audit base).mpr c)) m n hm hn).mpr lic)

/-- 越权：持有目的判 m 优于 n 而没有许可判断，同样不满足构成性条件。 -/
theorem overreach_not_constitutive {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    (up : Self.Updated R gs read x star)
    (ok : ¬ RootAuthority.Der R (fun _ => False)) (pg : Progressed R x)
    (audit : ATI.FourScore.Origin.Audit V)
    {q : Rat} (base : Prefix r (M.present x) q)
    {m n : A} (hm : M.present x m) (hn : M.present x n)
    (adv : (gs star).advances x m n) (no : ¬ licensed r R calls x V star m n) :
    ¬ Constitutive r x (gs star) := fun c =>
  no ((((originalGoal_iff r R calls x V up ok pg audit base).mp
    ((goal_iff_constitutive r R x V up ok pg audit base).mpr c)) m n hm hn).mp adv)

/-- 身份：同一表征域上，两个构成性目的的推进关系相同（不依赖各自选的读数）。 -/
theorem constitutive_unique {p p' : AdvancePurpose M}
    (c : Constitutive r x p) (c' : Constitutive r x p')
    {m n : A} (hm : M.present x m) (hn : M.present x n) :
    p.advances x m n ↔ p'.advances x m n := by
  obtain ⟨W, hW, rep⟩ := c
  obtain ⟨W', hW', rep'⟩ := c'
  exact (rep m n hm hn).trans ((audited_agree r hW hW' m n).trans (rep' m n hm hn).symm)

/-- 拒绝者与任何构成性目的在某对手段上推进关系不同。 -/
theorem refusal_differs {p p' : AdvancePurpose M}
    (c' : Constitutive r x p') {m n : A} (hm : M.present x m) (hn : M.present x n)
    (yes : p'.advances x m n) (no : ¬ p.advances x m n) :
    ¬ Constitutive r x p := fun c =>
  no ((constitutive_unique r x c c' hm hn).mpr yes)

/-- 构成性目的必守 D7 选优：任何 Conforms 的选中项都是读数最大者。 -/
theorem constitutive_selects_top {p : AdvancePurpose M} {c : A}
    (con : Constitutive r x p) (dom : Conforms p x) (sel : M.selected x c) :
    GeneralChoice.Top (M.present x) (prior r resolved) c := by
  obtain ⟨W, hW, rep⟩ := con
  have perm := dom c sel
  refine ⟨perm.1, fun m hm => ?_⟩
  have h := mt (rep m c hm perm.1).mpr (fun h => perm.2.2 ⟨m, hm, h⟩)
  rw [vRead_eq_prior r hW, vRead_eq_prior r hW] at h
  exact Rat.not_lt.mp h

#print axioms goal_iff_constitutive
#print axioms refusal_not_constitutive
#print axioms overreach_not_constitutive
#print axioms constitutive_unique
#print axioms refusal_differs
#print axioms constitutive_selects_top
end
end ATI.Reconstruction.HistoricalReversal.Process.FinalBattle
