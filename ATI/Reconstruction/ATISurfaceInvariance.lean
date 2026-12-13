import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Evaluation-surface invariance (abstract form)

Paper II, L-PCO (a') (ESI).

The evaluation objects are a type `Obj`; `d o` is the formed difference in
expected meaning between two represented means on object `o`. `S` contains
every object on which `d` is nonzero (the objects whose union is `R*`). A
window is the finite set of objects it contains. Two windows cut by surfaces
of different frames give the same difference as soon as both contain `S`.

Only the bookkeeping is formalized: the spacetime geometry (bounded regions,
the existence of a surface later than every point of `R*`) is not. -/

namespace ATI.Reconstruction.SurfaceInvariance

theorem diff_eq_support {Obj : Type*} (S W : Finset Obj) (d : Obj → ℝ)
    (hS : ∀ o, o ∉ S → d o = 0) (hW : S ⊆ W) :
    ∑ o ∈ W, d o = ∑ o ∈ S, d o :=
  (Finset.sum_subset hW (fun o _ ho => hS o ho)).symm

theorem diff_eq_of_support_subset {Obj : Type*} (S W₁ W₂ : Finset Obj)
    (d : Obj → ℝ) (hS : ∀ o, o ∉ S → d o = 0) (h₁ : S ⊆ W₁) (h₂ : S ⊆ W₂) :
    ∑ o ∈ W₁, d o = ∑ o ∈ W₂, d o := by
  rw [diff_eq_support S W₁ d hS h₁, diff_eq_support S W₂ d hS h₂]

end ATI.Reconstruction.SurfaceInvariance
