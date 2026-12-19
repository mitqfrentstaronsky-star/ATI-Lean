import T19Revision
import V3.T19FourWitness

/-!
# 修正检验的确切强度
先证明弱检验恰好给出 Fold 与 UnitChange，再证明只需一次两侧都可能修正的信号。
最后用同一个贝叶斯信号模型下的最大读数器检验推论的边界。
-/
namespace ATI.FourScore.Revision
open Origin Empirical
variable {V : Reader}

/-- 反向证明。读数器通过弱检验的充要条件恰好是原来的前两条。 -/
theorem relative_of_two (f : Fold.Fold V) (u : UnitChange V) : Relative V := by
  intro X Y hx hy k z hk hz _
  have eq : pair V 0 z = z * pair V 0 1 := by
    simpa only [Rat.zero_add] using u 0 z Rat.le_refl (Rat.le_of_lt hz)
  rw [before,after,f X Y hx hy,Fold.pair_formula u (V.range X hx) (V.range Y hy),eq]
  unfold straddle
  rcases Fold.coefficient_cases f u with e|e|e <;> rw [e] <;>
    split <;> rcases hk with rfl|rfl <;> grind

theorem weak_iff : Sure V ∧ Relative V ↔ Fold.Fold V ∧ UnitChange V :=
  ⟨fun ⟨s,r⟩ => ⟨folded s r,units s r⟩,
   fun ⟨f,u⟩ => ⟨Fold.sure_of_units u,relative_of_two f u⟩⟩

/-- 只需一个信号。在同一个模型内，揭晓结果后，主体的读数有上修和下修的可能。
    X 和 Y 本身都可以有尚未揭晓的后续结果。 -/
def OneSignal (V : Reader) : Prop :=
  ∃ X Y, Simple X ∧ Simple Y ∧ opposite (changeAt V X Y false) (changeAt V X Y true)

theorem changes (V : Reader) (X Y : Profile) :
    changeAt V X Y false = V.run X - V.run (half X Y) ∧
    changeAt V X Y true = V.run Y - V.run (half X Y) := by
  unfold changeAt
  simp only [bayes (by decide +kernel : (0:Rat) < 1/2) (by decide +kernel)]
  exact ⟨rfl,rfl⟩

theorem one_of_four (h : Four V) : OneSignal V := by
  have a : Simple (atom 0) := .one 0 Rat.le_refl
  have b : Simple (atom 1) := .one 1 (by decide)
  refine ⟨atom 0,atom 1,a,b,?_⟩
  rw [(changes ..).1,(changes ..).2,average_half h a b,
      h.certain 0 Rat.le_refl,h.certain 1 (by decide)]
  unfold opposite
  decide +kernel

theorem response_iff_signal (f : Fold.Fold V) (u : UnitChange V) :
    Fold.ProbabilityMatters V ↔ OneSignal V := by
  constructor
  · intro resp
    exact one_of_four (direct_four (Fold.audit_of_three f u
      (Fold.noncollapse_of_response f u resp)))
  intro h
  obtain ⟨X,Y,hx,hy,t⟩ := h
  rw [(changes ..).1,(changes ..).2,f X Y hx hy,
      Fold.pair_formula u (V.range X hx) (V.range Y hy)] at t
  unfold opposite at t
  apply (Fold.probability_iff f u).mpr
  constructor <;> intro e <;> rw [e] at t <;> split at t <;> grind

/-- 有限信号上的读数检验提案。既不把 D24 的条件期望写进字段，
    也未声称概率更新单独就能给出这三项数值约束。 -/
structure SEProbAudit (V : Reader) : Prop where
  sure : Sure V
  relative : Relative V
  one : OneSignal V

theorem responds (h : SEProbAudit V) : Fold.ProbabilityMatters V :=
  (response_iff_signal (folded h.sure h.relative) (units h.sure h.relative)).mpr h.one

theorem exact_strength :
    SEProbAudit V ↔ Fold.Fold V ∧ UnitChange V ∧ Fold.ProbabilityMatters V := by
  constructor
  · intro h
    exact ⟨folded h.sure h.relative,units h.sure h.relative,responds h⟩
  · rintro ⟨f,u,p⟩
    exact ⟨Fold.sure_of_units u,relative_of_two f u,(response_iff_signal f u).mp p⟩

/-- 期望公式是结论。 -/
theorem expected (h : SEProbAudit V) (xs : Entries) (g : Good xs) :
    V.run (profile xs) = weighted xs := by
  obtain ⟨f,u,p⟩ := exact_strength.mp h
  exact Fold.expected_of_response f u p xs g

theorem four (h : SEProbAudit V) : Four V := by
  obtain ⟨f,u,p⟩ := exact_strength.mp h
  exact direct_four (Fold.audit_of_three f u (Fold.noncollapse_of_response f u p))

/-- 正向存在性不参与唯一性的证明。 -/
theorem compatible : SEProbAudit Witness.expected := by
  have f : Fold.Fold Witness.expected := fun _ _ hx hy => recurse Witness.satisfies hx hy
  have u : UnitChange Witness.expected := by
    intro a d ha hd
    rw [midpoint Witness.satisfies _ _ ha (by grind only),
      midpoint Witness.satisfies _ _ Rat.le_refl (by decide)]
    grind
  exact ⟨Fold.sure_of_units u,relative_of_two f u,one_of_four Witness.satisfies⟩

/-- 最大值读数器接受相同的概率表与后验。它通过弱检验，却不满足概率响应。
    不把这个反例说成满足已写入条件期望的完整版 D26。 -/
theorem weak_counterexample :
    Sure maxReader ∧ Relative maxReader ∧ Fold.Fold maxReader ∧ UnitChange maxReader ∧
    ¬OneSignal maxReader ∧ ¬Fold.ProbabilityMatters maxReader := by
  have f := Fold.max_fold
  have u := max_also_covariant.1
  have no : ¬Fold.ProbabilityMatters maxReader :=
    fun h => max_also_covariant.2 (Fold.noncollapse_of_response f u h)
  exact ⟨Fold.sure_of_units u,relative_of_two f u,f,u,
    fun h => no ((response_iff_signal f u).mpr h),no⟩

/-- 在 0 和 1 的等概率表上，两支的读数修正是 -1 和 0。 -/
theorem max_binary :
    (∀ b : Bool, 0 < prob (1/2) b ∧ prob (1/2) b < 1) ∧
    changeAt maxReader (atom 0) (atom 1) false = -1 ∧
    changeAt maxReader (atom 0) (atom 1) true = 0 := by
  refine ⟨open_support (by decide +kernel) (by decide +kernel),?_⟩
  have eq : maxReader.run (half (atom 0) (atom 1)) = 1 :=
    (max_pair Rat.le_refl (by decide : (0:Rat) ≤ 1)).trans (by decide)
  rw [(changes ..).1,(changes ..).2,eq,
    Fold.atom_of_units max_also_covariant.1 0 Rat.le_refl,
    Fold.atom_of_units max_also_covariant.1 1 (by decide)]
  decide +kernel

#print axioms weak_iff
#print axioms exact_strength
#print axioms expected
#print axioms compatible
#print axioms weak_counterexample
end ATI.FourScore.Revision
