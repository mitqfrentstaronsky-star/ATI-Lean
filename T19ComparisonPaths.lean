import T19Replay

/-! 只研究选中项最优需要的比较。沿实际比较中“前者没有严格胜过后者”的边传递。
    不要求 advances 传递，不用 P-SRC(i)。最后给出对任意非负读数的精确边界。 -/
namespace ATI.Reconstruction.HistoricalReversal.Process.LocalDecision
noncomputable section
variable {S G E A : Type}

/-- 每条非平凡边都要求两个在场手段真的比较过，且前者未被判为严格推进。 -/
inductive Route (menu : A → Prop) (done rel : A → A → Prop) : A → A → Prop
  | stay (a : A) : Route menu done rel a a
  | step {m n c : A} : menu m → menu n → done m n → ¬ rel m n →
      Route menu done rel n c → Route menu done rel m c

variable (T : Tape S G E) (calls : G → G → Prop)
variable {menu : A → Prop} {done rel : A → A → Prop} {v : A → Rat} {c : A}

/-- 固定读数后，有活跃根和一处已见增长时，两条来源条件各自的精确含义。
    取 K = id，得到推进必有较大读数。取 K = Not，得到更大读数不能被否决。 -/
theorem sourcing_iff (root : ∃ p, T.root p) (move : Moving T) {K : Prop → Prop} :
    Sourced T (plain T) calls menu done rel v K ↔
      ∀ a b, menu a → menu b → done a b → K (rel a b) → K (v b < v a) := by
  constructor
  · intro h m n hm hn hd j
    obtain ⟨_,cert⟩ := h m n hm hn hd j
    exact sound T (plain T) calls (local_accurate T (fun _ => 0)) cert
  · intro h m n hm hn hd j
    obtain ⟨p,hp⟩ := root
    obtain ⟨i,_,si,_,_⟩ := (show Moving T from move)
    exact ⟨p,(certificate_shape T calls).mpr
      ⟨.start _ hp,⟨i,si⟩,fun _ => move,h m n hm hn hd j⟩⟩

theorem route_le (veto : Sourced T (plain T) calls menu done rel v Not)
    {a b} (h : Route menu done rel a b) : v a ≤ v b := by
  induction h with
  | stay => exact Rat.le_refl
  | step hm hn hd no _ ih =>
    obtain ⟨_,cert⟩ := veto _ _ hm hn hd no
    exact Rat.le_trans (Rat.not_lt.mp
      (sound T (plain T) calls (local_accurate T (fun _ => 0)) cert)) ih

/-- 这是固定日志、固定推进关系后对所有合规读数的刻画。它不要求给定某张表
    上的最优项一定有路径。反向使用 0/1 读数，显示日志本身无法提供的保证。 -/
theorem coverage_iff (hc : menu c) (root : ∃ p, T.root p) (move : Moving T) :
    (∀ a, menu a → Route menu done rel a c) ↔
    (∀ v : A → Rat, (∀ a, 0 ≤ v a) → Sourced T (plain T) calls menu done rel v Not →
      GeneralChoice.Top menu v c) := by
  constructor
  · intro cov v _ veto
    exact ⟨hc,fun a ha => route_le T calls veto (cov a ha)⟩
  · classical
    intro allScores a ha
    apply Classical.byContradiction
    intro absent
    let v : A → Rat := fun b => if Route menu done rel b c then 0 else 1
    have nn (b) : 0 ≤ v b := by unfold v; split <;> decide +kernel
    have edge (m n) (hm : menu m) (hn : menu n) (hd : done m n) (no : ¬ rel m n) :
        ¬ v n < v m := by
      by_cases hn' : Route menu done rel n c
      · have hm' := Route.step hm hn hd no hn'
        unfold v
        rw [ite_eq_left hn',ite_eq_left hm']
        decide +kernel
      · unfold v
        rw [ite_eq_right hn']
        split <;> decide +kernel
    have veto : Sourced T (plain T) calls menu done rel v Not :=
      (sourcing_iff T calls root move).mpr edge
    have bad := (allScores v nn veto).2 a ha
    unfold v at bad
    rw [ite_eq_right absent,ite_eq_left (Route.stay c)] at bad
    exact (by decide +kernel : ¬ (1 : Rat) ≤ 0) bad

#print axioms sourcing_iff
#print axioms route_le
#print axioms coverage_iff
end
end ATI.Reconstruction.HistoricalReversal.Process.LocalDecision

namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound
open ForwardDefinition AdvanceDefinition LocalDecision Coupling
open ATI.FourScore.Empirical
noncomputable section
variable {S G E A O : Type} {M : PurposeStructure.Model S A O}
variable {p : AdvancePurpose M} {x : S} {c : A} {V : ATI.FourScore.Reader}
variable (D : Data S G E) (pred : A → Law (Row E)) (ms : List A)
  (calls : G → G → Prop) (log : List (A × A))

/-- 在 D7 下每个挑战者都直接和选中项比较过，是有路径的充分条件。 -/
theorem direct_routes (dom : Conforms p x) (sel : M.selected x c)
    (covered : ∀ m, M.present x m → m ≠ c → tested log m c) :
    ∀ m, M.present x m → Route (M.present x) (tested log) (p.advances x) m c := by
  intro m hm
  by_cases eq : m = c
  · subst m; exact .stay c
  have perm := dom c sel
  exact .step hm perm.1 (covered m hm eq) (fun adv => perm.2.2 ⟨m,hm,adv⟩) (.stay c)

/-- 只需有实际比较路径，就能证明本轮及同表所有较远端点的最优性。 -/
theorem t19_paths (old : Nat) (menu : ∀ m, M.present x m ↔ m ∈ ms)
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (veto : supported D pred calls V (endpoint D pred ms old)
      (M.present x) log (p.advances x) Not)
    (sel : M.selected x c)
    (paths : ∀ m, M.present x m → Route (M.present x) (tested log) (p.advances x) m c) :
    ∀ H, first D pred ms ≤ H → GeneralChoice.Top (M.present x) (expected D pred H) c := by
  have hc := M.selected_present x c sel
  intro H lim
  refine ⟨hc,?_⟩
  intro m hm
  have le := route_le (observedTape D) calls veto (paths m hm)
  rw [score_faithful D pred fold units resp,score_faithful D pred fold units resp] at le
  exact Rat.not_lt.mp fun gt => (Rat.not_lt.mpr le)
    ((window_order D pred ms ((menu m).mp hm) ((menu c).mp hc) old H lim).mpr gt)

/-- 与原 D7 条件直接衔接。只用于证明最优，不推出任意两项的双向排序或发令校准。 -/
theorem t19_veto (old : Nat) (menu : ∀ m, M.present x m ↔ m ∈ ms)
    (fold : ATI.FourScore.Fold.Fold V) (units : UnitChange V)
    (resp : ATI.FourScore.Fold.ProbabilityMatters V)
    (veto : supported D pred calls V (endpoint D pred ms old)
      (M.present x) log (p.advances x) Not)
    (dom : Conforms p x) (sel : M.selected x c)
    (covered : ∀ m, M.present x m → m ≠ c → tested log m c) :
    ∀ H, first D pred ms ≤ H → GeneralChoice.Top (M.present x) (expected D pred H) c :=
  t19_paths D pred ms calls log old menu fold units resp veto sel (direct_routes log dom sel covered)

#print axioms direct_routes
#print axioms t19_paths
#print axioms t19_veto
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound
