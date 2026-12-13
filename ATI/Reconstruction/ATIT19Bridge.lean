import ATI.Reconstruction.T19Chain
import ATI.Reconstruction.FullAmountChain
import ATI.Reconstruction.ATICommonFullAmount
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

namespace ATI.Reconstruction.ATIT19Bridge

open FirstOrderPolicy FullAmountChain CommonFullAmount RespectsReality

variable {Means Ev : Type*} [Fintype Means] [DecidableEq Means]
variable (rep : Means → List (ℚ × List Ev))

/-- A common represented case assigns one branch index to each means. -/
abbrev Cases := (m : Means) → Fin (rep m).length

def weight (m : Means) (i : Fin (rep m).length) : ℚ := ((rep m).get i).1

/-- The product representation preserves each means' own branch distribution.
The quantity read by the model depends on only one coordinate at a time. -/
def world (inWindow : Ev → Prop) [DecidablePred inWindow] (w : Ev → ℚ)
    (feasible : Means → Prop) (choose : (Means → ℚ) → {m // feasible m}) :
    WorldModel Means (Cases rep) (List Ev) where
  D := {
    run := fun m ω => ((rep m).get (ω m)).2
    Mof := contentRule inWindow w
    feasible := feasible }
  p := fun ω => ∏ m, weight rep m (ω m)
  G := fun v => (choose v).1

theorem pick_feasible (inWindow : Ev → Prop) [DecidablePred inWindow] (w : Ev → ℚ)
    (feasible : Means → Prop) (choose : (Means → ℚ) → {m // feasible m})
    (v : Means → ℚ) :
    feasible ((world rep inWindow w feasible choose).G v) := (choose v).2

theorem marginal (m : Means) (X : Fin (rep m).length → ℚ)
    (normalized : ∀ a, ∑ i, weight rep a i = 1) :
    ∑ ω : Cases rep, (∏ a, weight rep a (ω a)) * X (ω m) =
      ∑ i, weight rep m i * X i := by
  let f : (a : Means) → Fin (rep a).length → ℚ :=
    Function.update (weight rep) m (fun i => weight rep m i * X i)
  calc
    _ = ∑ ω : Cases rep, ∏ a, f a (ω a) := by
      apply Finset.sum_congr rfl
      intro ω _
      let rest := ∏ a ∈ Finset.univ.erase m, weight rep a (ω a)
      have hrest : (∏ a ∈ Finset.univ.erase m, f a (ω a)) = rest := by
        apply Finset.prod_congr rfl
        intro a ha
        simp [f, Function.update_of_ne (Finset.mem_erase.mp ha).1]
      rw [← Finset.mul_prod_erase _ (fun a => weight rep a (ω a)) (Finset.mem_univ m),
        ← Finset.mul_prod_erase _ (fun a => f a (ω a)) (Finset.mem_univ m), hrest]
      simp [f]
      ring
    _ = ∏ a, ∑ i, f a i := (Fintype.prod_sum f).symm
    _ = _ := by
      rw [Finset.prod_eq_single_of_mem m (Finset.mem_univ m)]
      · simp [f]
      · intro a _ ha
        simpa [f, Function.update_of_ne ha] using normalized a

theorem coverage (V : PureQEvaluator) (B : OutcomeModel Means)
    (inWindow : Ev → Prop) [DecidablePred inWindow] (w : Ev → ℚ)
    (same : SameRule B rep (contentRule inWindow w))
    (feasible : Means → Prop) (choose : (Means → ℚ) → {m // feasible m}) (m : Means) :
    expectedQ (world rep inWindow w feasible choose) m = qhat V B m := by
  have normalized (a : Means) : ∑ i, weight rep a i = 1 := by
    have h := B.normalized a
    rw [same a] at h
    rw [List.map_map] at h
    conv at h =>
      lhs
      rw [← List.ofFn_get (rep a), List.map_ofFn, List.sum_ofFn]
    exact h
  change (∑ ω : Cases rep, (∏ a, weight rep a (ω a)) *
    contentRule inWindow w ((rep m).get (ω m)).2) = qhat V B m
  rw [marginal rep m (fun i => contentRule inWindow w ((rep m).get i).2) normalized,
    pstar_qhat_eq_expected_window_M V B rep inWindow w same m]
  conv_rhs => rw [← List.ofFn_get (rep m), List.map_ofFn, List.sum_ofFn]
  rfl

end ATI.Reconstruction.ATIT19Bridge
