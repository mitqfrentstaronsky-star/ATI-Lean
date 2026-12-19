import FoldAudit
import FinalAssembly

/-!
# Fold 与 UnitChange 的直接推论
附加模块，不修改已有定理。放在 FoldAudit.lean 和 FinalAssembly.lean 同一目录。
两者的 olean 生成后，可执行以下两条命令。
    lake env lean -o .lake/build/lib/lean/FoldReduction.olean FoldReduction.lean
    lake env lean leanchecker FoldReduction

沿用原包的有理数、非负 Simple、同一轮和同一个 Reader。
这里证明的是逻辑依赖。O-FC 能否独立推出折回读数需要另行论证。
-/

namespace ATI.FourScore.Fold
open Origin Empirical
variable {V : Reader}

/-- UnitChange 允许 d = 0，所以它本身已经固定了确定读数。 -/
theorem diagonal_of_units (u : UnitChange V) (a : Rat) (ha : 0 ≤ a) :
    pair V a a = a := by
  have t := u a 0 ha Rat.le_refl
  rw [Rat.add_zero,Rat.zero_mul,Rat.add_zero] at t
  exact t

theorem atom_of_units (u : UnitChange V) (a : Rat) (ha : 0 ≤ a) :
    V.run (atom a) = a := by
  have e : half (atom a) (atom a) = atom a := by
    funext z
    unfold half
    grind
  have t := diagonal_of_units u a ha
  unfold pair at t
  rw [e] at t
  exact t

theorem sure_of_units (u : UnitChange V) (a : Rat) (ha : 0 ≤ a) :
    Balanced (fun _ : Unit => a - V.run (atom a)) := by
  rw [atom_of_units u a ha]
  exact ⟨⟨(),by grind only⟩,⟨(),by grind only⟩⟩

/-- 一张四格表 (0,1,1,2)，两种分组。这里不调用 Four、Audit 或 Direct。 -/
theorem coefficient_fixed (f : Fold V) (u : UnitChange V) :
    2 * pair V 0 1 = pair V (2 * pair V 0 1) 1 := by
  let k := pair V 0 1
  have s0 : Simple (atom 0) := .one _ Rat.le_refl
  have s1 : Simple (atom 1) := .one _ (by decide +kernel)
  have s2 : Simple (atom 2) := .one _ (by decide +kernel)
  have hk : 0 ≤ k := V.range _ (half_ok s0 s1)
  have e := congrArg V.run (regroup (atom 0) (atom 1) (atom 1) (atom 2))
  rw [f _ _ (half_ok s0 s1) (half_ok s1 s2),
      f _ _ (half_ok s0 s2) (half_ok s1 s1)] at e
  change pair V k (pair V 1 2) = pair V (pair V 0 2) (pair V 1 1) at e
  have a : pair V 1 2 = k+1 := by
    have t := u 1 1 (by decide +kernel) (by decide +kernel)
    rw [show (1:Rat)+1 = 2 by decide +kernel,Rat.one_mul] at t
    exact t.trans (show 1+k = k+1 by grind only)
  have b : pair V 0 2 = 2*k := by
    have t := u 0 2 Rat.le_refl (by decide +kernel)
    rw [Rat.zero_add,Rat.zero_add] at t
    exact t
  have c : pair V k (k+1) = k+k := by
    have t := u k 1 hk (by decide +kernel)
    rw [Rat.one_mul] at t
    exact t
  rw [a,c,b,diagonal_of_units u 1 (by decide +kernel)] at e
  exact (show 2*k = k+k by grind only).trans e

/-- 若 2k ≤ 1，则 (1-2k)k = 0。若 2k > 1，则 (2k-1)(k-1) = 0。 -/
theorem coefficient_cases (f : Fold V) (u : UnitChange V) :
    pair V 0 1 = 0 ∨ pair V 0 1 = 1/2 ∨ pair V 0 1 = 1 := by
  let k := pair V 0 1
  have hk : 0 ≤ k := V.range _ (half_ok (.one 0 Rat.le_refl) (.one 1 (by decide +kernel)))
  have fixed : 2*k = pair V (2*k) 1 := coefficient_fixed f u
  change k = 0 ∨ k = 1/2 ∨ k = 1
  rw [pair_formula (u := 2*k) (w := 1) u (by grind only) (by decide +kernel)] at fixed
  change 2*k = (if 2*k ≤ 1 then 2*k + (1-2*k)*k else 1+(2*k-1)*k) at fixed
  split at fixed
  · have z : (1-2*k)*k = 0 := by grind only
    rcases Rat.mul_eq_zero.mp z with t | t <;> grind
  · have z : (2*k-1)*(k-1) = 0 := by
      calc
        (2*k-1)*(k-1) = (2*k-1)*k - (2*k-1) := by grind
        _ = 0 := by grind only
    rcases Rat.mul_eq_zero.mp z with t | t <;> grind

theorem direct_of_two (f : Fold V) (u : UnitChange V) : Direct V := by
  have bounds (a b : Rat) (ha : 0 ≤ a) (le : a ≤ b) :
      a ≤ pair V a b ∧ pair V a b ≤ b := by
    have t := u a (b-a) ha (by grind only)
    rw [show a+(b-a)=b by grind only] at t
    rcases coefficient_cases f u with h | h | h <;> rw [h] at t <;> grind
  intro a b ha hb
  by_cases le : a ≤ b
  · have t := bounds a b ha le
    exact ⟨⟨true,by change a - pair V a b ≤ 0; grind only⟩,
      ⟨false,by change 0 ≤ b - pair V a b; grind only⟩⟩
  · have t := bounds b a hb (by grind only)
    rw [pair_comm V b a] at t
    exact ⟨⟨false,by change b - pair V a b ≤ 0; grind only⟩,
      ⟨true,by change 0 ≤ a - pair V a b; grind only⟩⟩

/-- 只保留原 Audit2 的 masked 字段，便于分别核对两个方向。 -/
def MaskedOnly (V : Reader) : Prop :=
  ∀ X Z a, Simple X → Simple Z → 0 ≤ a → V.run X ≠ a →
    Balanced (auditError V X Z a)

theorem masked_of_two (f : Fold V) (u : UnitChange V) : MaskedOnly V :=
  masked_of_fold (atom_of_units u) f (direct_of_two f u) u

theorem audit2_of_two (f : Fold V) (u : UnitChange V) : Audit2 V :=
  ⟨sure_of_units u,masked_of_two f u⟩

/-- 反向仅用原包的 tie2 与确定校准，不预设 Noncollapse。 -/
theorem fold_of_audit2 (a : Audit2 V) : Fold V := by
  intro X Y hx hy
  have x := V.range X hx
  have y := V.range Y hy
  unfold pair
  rw [tie2 a hx (.one _ x) hy (exact_atom a _ x).symm]
  rw [half_comm (atom (V.run X)) Y]
  rw [tie2 a hy (.one _ y) (.one _ x) (exact_atom a _ y).symm,
      half_comm (atom (V.run Y)) (atom (V.run X))]

theorem fold_iff_masked (u : UnitChange V) : Fold V ↔ MaskedOnly V :=
  ⟨fun f => masked_of_two f u,fun m => fold_of_audit2 ⟨sure_of_units u,m⟩⟩

theorem audit_of_three (f : Fold V) (u : UnitChange V) (ne : Noncollapse V) :
    Audit V := finite_audit (audit2_of_two f u) u ne

/-- 原包已有 reads_half 与 max_pair，此处补齐 Fold 和 Direct 的见证。 -/
theorem max_fold : Fold maxReader := by
  intro X Y hx hy
  rw [reads_half hx hy,max_pair (maxReader.range X hx) (maxReader.range Y hy)]

theorem max_separation :
    (∀ a : Rat, 0 ≤ a → Balanced (fun _ : Unit => a - maxReader.run (atom a))) ∧
    Fold maxReader ∧ Direct maxReader ∧ UnitChange maxReader ∧
    ¬ Noncollapse maxReader ∧ ¬ Audit maxReader :=
  ⟨max_passes.sure,max_fold,direct_of_two max_fold max_also_covariant.1,
    max_also_covariant.1,max_also_covariant.2,max_fails⟩

/-! ## Noncollapse 的可观察表述
存在一次只改内部混合概率、其余条件不变、两个权重均严格正的读数变化。
既不要求变化的方向，也不要求差值的大小。 -/
def ProbabilityMatters (V : Reader) : Prop :=
  ∃ (X Y : Profile) (p q : Rat), Simple X ∧ Simple Y ∧
    0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ V.run (mixP p X Y) ≠ V.run (mixP q X Y)

/-- 在端点读数下，每个内格都是相邻两格的最小值或最大值。
两个相邻内格互相约束，故必同值。 -/
private theorem adjacent (u : UnitChange V) (pole : pair V 0 1 = 0 ∨ pair V 0 1 = 1)
    {a b c d : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (left : b = pair V a c) (right : c = pair V b d) : b = c := by
  rw [pair_formula u ha hc] at left
  rw [pair_formula u hb hd] at right
  rcases pole with e | e <;> rw [e] at left right <;>
    split at left <;> split at right <;> grind

private theorem connected (g : Nat → Rat) (n : Nat)
    (edge : ∀ i, i+3 ≤ n → g (i+1) = g (i+2))
    (i j : Nat) (li : 0 < i) (hi : i < n) (lj : 0 < j) (hj : j < n) :
    g i = g j := by
  have path (k : Nat) (lo : 0 < k) (up : k < n) : g k = g 1 := by
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => rfl
      | succ k => exact (edge k (by omega)).symm.trans (ih (by omega) (by omega))
  exact (path i li hi).trans (path j lj hj).symm

/- 以下三个私有网格辅助引理取自包内 V3/T19OriginGrid.lean。
只复用有理数通分，不使用凸性或线性评分。 -/
private theorem nat_step (u : Rat) (n : Nat) :
    u*((n+1 : Nat) : Rat) = u*n+u := by
  rw [Rat.natCast_add]
  change u*((n : Rat)+1) = _
  rw [Rat.mul_add,Rat.mul_one]

private theorem walk {u : Rat} (hu : 0 ≤ u) {i j : Nat} (h : i ≤ j) :
    u*i ≤ u*j := by
  induction j with
  | zero =>
    have t : i = 0 := by omega
    rw [t] <;> exact Rat.le_refl
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e] <;> exact Rat.le_refl
    have t := ih (by omega)
    rw [nat_step]
    grind only

private theorem grid (p : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ (u : Rat) (n i : Nat), 0 ≤ u ∧ u*n = 1 ∧ u*i = p ∧ i ≤ n := by
  have nz : (p.den : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp p.den_nz
  have e := Rat.num_divInt_den p
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at e
  have prod : p*p.den = (p.num : Rat) :=
    (congrArg (fun v : Rat => v * p.den) e.symm).trans (Rat.div_mul_cancel nz)
  let u : Rat := 1 / p.den
  have unit : u * p.den = 1 := Rat.div_mul_cancel nz
  have nn (n : Nat) : (0 : Rat) ≤ n := by
    induction n with
    | zero => exact Rat.le_refl
    | succ n ih =>
      have k : ((n+1 : Nat) : Rat) = n+1 := by rw [Rat.natCast_add]; rfl
      rw [k]
      grind only
  have hu : 0 < u := by
    apply Classical.byContradiction
    intro h
    have bad := Rat.mul_nonneg (show 0 ≤ -u by grind only) (nn p.den)
    rw [Rat.neg_mul,unit] at bad
    grind only
  have part : u * p.num.toNat = p := by
    rw [← Rat.intCast_natCast p.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp), ← prod]
    calc
      u * (p * p.den) = (u * p.den) * p := by grind
      _ = p := by rw [unit,Rat.one_mul]
  refine ⟨u,p.den,p.num.toNat,by grind only,unit,part,?_⟩
  apply Classical.byContradiction
  intro no
  have t := walk (u := u) (by grind only) (show p.den+1 ≤ p.num.toNat by omega)
  rw [nat_step,unit,part] at t
  grind only

/-- 两种退化情形下，对固定 X、Y 的所有内部有理混合权重都给出同一读数。 -/
theorem interior_constant (f : Fold V) (u : UnitChange V)
    (pole : pair V 0 1 = 0 ∨ pair V 0 1 = 1)
    {X Y : Profile} (hx : Simple X) (hy : Simple Y) {p : Rat}
    (lo : 0 < p) (hi : p < 1) :
    V.run (mixP p X Y) = V.run (half X Y) := by
  obtain ⟨d,n,i,hd,dn,di,le⟩ := grid p (by grind only) (by grind only)
  have li : 0 < i := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e] at di
    change d*0 = p at di
    rw [Rat.mul_zero] at di
    grind only
  have lt : i < n := by
    have neq : i ≠ n := by
      intro e
      rw [e,dn] at di
      grind only
    omega
  let g := fun j : Nat => V.run (mixP (d*j) X Y)
  have good (j : Nat) (hj : j ≤ n) : Simple (mixP (d*j) X Y) := by
    have a := walk hd (Nat.zero_le j)
    change d*0 ≤ _ at a
    have b := walk hd hj
    rw [dn] at b
    exact .mix _ (by grind only) b hx hy
  have nn (j : Nat) (hj : j ≤ n) : 0 ≤ g j := V.range _ (good j hj)
  have mid (j : Nat) (hj : j+2 ≤ n) : g (j+1) = pair V (g j) (g (j+2)) := by
    have eq : half (mixP (d*j) X Y) (mixP (d*((j+2 : Nat) : Rat)) X Y) =
        mixP (d*((j+1 : Nat) : Rat)) X Y := by
      funext z
      simp only [half,mixP,nat_step d (j+1),nat_step d j]
      grind
    have t := f _ _ (good j (by omega)) (good (j+2) hj)
    rw [eq] at t
    exact t
  have edge (j : Nat) (hj : j+3 ≤ n) : g (j+1) = g (j+2) :=
    adjacent u pole (nn j (by omega)) (nn (j+1) (by omega)) (nn (j+2) (by omega))
      (nn (j+3) hj) (mid j (by omega)) (mid (j+1) (by omega))
  have same := connected g n edge i (n-i) li lt (by omega) (by omega)
  have rest : d*((n-i : Nat) : Rat) = 1-p := by
    have e : d*((i+(n-i) : Nat) : Rat) = d*(n:Rat) := by
      rw [show i+(n-i) = n by omega]
    rw [Rat.natCast_add,Rat.mul_add,di,dn] at e
    grind only
  unfold g at same
  rw [di,rest] at same
  have s : Simple (mixP p X Y) := .mix _ (by grind only) (by grind only) hx hy
  have t : Simple (mixP (1-p) X Y) := .mix _ (by grind only) (by grind only) hx hy
  have e : half (mixP p X Y) (mixP (1-p) X Y) = half X Y := by
    funext z
    simp only [half,mixP]
    grind
  have r := f _ _ s t
  rw [e,← same,diagonal_of_units u _ (V.range _ s)] at r
  exact r.symm

/-- 只从概率响应排除端点，不调用 Audit、Four、mix_value 或期望唯一性。 -/
theorem noncollapse_of_response (f : Fold V) (u : UnitChange V)
    (resp : ProbabilityMatters V) : Noncollapse V := by
  obtain ⟨X,Y,p,q,hx,hy,lp,hp,lq,hq,diff⟩ := resp
  have impossible (pole : pair V 0 1 = 0 ∨ pair V 0 1 = 1) : False :=
    diff ((interior_constant f u pole hx hy lp hp).trans
      (interior_constant f u pole hx hy lq hq).symm)
  exact ⟨fun z => impossible (.inl z),fun o => impossible (.inr o)⟩

/-- 反向单独核对。已获 Noncollapse 后取 1/4 与 3/4 做见证。
下游两个主结论只调用上方的正向定理。 -/
theorem probability_iff (f : Fold V) (u : UnitChange V) :
    ProbabilityMatters V ↔ Noncollapse V := by
  constructor
  · exact noncollapse_of_response f u
  · intro ne
    have four := direct_four (audit_of_three f u ne)
    have a : Simple (atom 0) := .one 0 Rat.le_refl
    have b : Simple (atom 1) := .one 1 (by decide +kernel)
    refine ⟨atom 0,atom 1,1/4,3/4,a,b,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,?_⟩
    rw [mix_value four a b (1/4) (by decide +kernel) (by decide +kernel),
        mix_value four a b (3/4) (by decide +kernel) (by decide +kernel),
        atom_of_units u 0 Rat.le_refl,atom_of_units u 1 (by decide +kernel)]
    decide +kernel

theorem expected_of_response (f : Fold V) (u : UnitChange V) (resp : ProbabilityMatters V)
    (xs : Entries) (good : Good xs) : V.run (profile xs) = weighted xs :=
  unique_value (direct_four (audit_of_three f u (noncollapse_of_response f u resp))) xs good

#print axioms coefficient_cases
#print axioms direct_of_two
#print axioms masked_of_two
#print axioms fold_iff_masked
#print axioms max_separation
#print axioms interior_constant
#print axioms noncollapse_of_response
#print axioms probability_iff
#print axioms expected_of_response
end ATI.FourScore.Fold

namespace ATI.Reconstruction.HistoricalReversal.Process.FinalAssembly
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge JournalBoundary FinalBattle SourceClosure
noncomputable section
variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (r : PreviewRound S E B X A) (R : RootReadout S G I P E)
  (calls : S → G → G → Prop) (x : S) (V : ATI.FourScore.Reader)

open ATI.FourScore.Empirical in
/-- 沿用 t19_final 的全部非估计前提与原结论，只替换估计条件。 -/
theorem t19_final_fold {gs : G → AdvancePurpose M} {read : S → O} {star : G}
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
    (src : Sourced (M := M) r R calls x V (WindowRatchet.formedDone r) ((gs star).advances x))
    (veto : VetoSourced (M := M) r R calls x V (WindowRatchet.formedDone r) ((gs star).advances x))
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
  have a2 := ATI.FourScore.Fold.audit2_of_two fold units
  have ne := ATI.FourScore.Fold.noncollapse_of_response fold units resp
  exact t19_final r R calls x V front t reflected h base fb ok a2 units ne
    same src veto dom sel issued

#print axioms t19_final_fold
end
end ATI.Reconstruction.HistoricalReversal.Process.FinalAssembly
