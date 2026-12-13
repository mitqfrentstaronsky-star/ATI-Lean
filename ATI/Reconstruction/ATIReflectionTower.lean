import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! # The reflection tower: physical top and sufficient top

Level 0 is computing; level k+1 evaluates the computing policy of level k.
Layers record which evaluation depends on which; they are not ranks of value.
Every level is a means under the same P*, and every level costs.

Three tops are kept apart:
* physical top: the levels actually opened in one decision are finitely many
  (`levels_finite`, from L-NIR);
* sufficient (normative) top: a least level k* such that allowing more levels
  cannot raise the best attainable value (`sufficient_le_r0`,
  `exists_least_sufficient`, `best_exists`);
* epistemic top: k* is fixed by the present knowledge K (it is defined from
  K alone), but finding it is itself a computation with a cost. This part is
  not formalized here.

The bound on the sufficient top uses a resource that every opened level
strictly decreases (`height_le`): a strictly decreasing sequence of natural
numbers starting at r₀ has at most r₀ steps, so no feasible policy uses more
than r₀ levels and allowing more adds no policy.

Periodic outcomes: if the states the tower can pass through in one decision
are finitely many, which is a premise stated as `[Finite σ]` and not derived
from the finiteness of each single state, the sequence of states is
eventually periodic (`eventually_periodic`) and a cycle is a fixed point of the
repeated step (`cycle_fixed`). A cycle is not thereby optimal: it is chosen
only if, evaluated as one policy, it is best. With an evaluation that does
not change along the way and a step that moves only to strictly better states,
the sequence stops at a fixed point (`fixed_of_strict`). -/

namespace ATI.Reconstruction.ReflectionTower

/-! ### Physical top -/

/-- The levels actually opened in one decision are finitely many: each opened
level is a computation containing its own event, and the decision rests on
finitely many events (L-NIR). -/
theorem levels_finite {Level Ev : Type*} (opened : Set Level) (ev : Level → Ev)
    (hinj : Set.InjOn ev opened) (events : Set Ev) (hfin : events.Finite)
    (hin : ∀ l ∈ opened, ev l ∈ events) : opened.Finite :=
  Set.Finite.of_finite_image (hfin.subset (by rintro _ ⟨l, hl, rfl⟩; exact hin l hl)) hinj

/-- A tower of height `h` along which a natural-number resource strictly
decreases has height at most the initial resource. -/
theorem height_le (r : ℕ → ℕ) (h : ℕ) (hdec : ∀ k < h, r (k + 1) < r k) : h ≤ r 0 := by
  have key : ∀ k ≤ h, r k + k ≤ r 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hdec k (by omega)
      have h2 := ih (by omega)
      omega
  have := key h le_rfl
  omega

/-- The depth bound used below, derived rather than assumed: if along every
feasible policy a natural-number resource starts at most at `r₀` and strictly
decreases at each level it opens, no feasible policy opens more than `r₀`
levels. -/
theorem depth_bound {Pol : Type*} (feasible : Set Pol) (depth : Pol → ℕ) (r₀ : ℕ)
    (trace : Pol → ℕ → ℕ) (hstart : ∀ π ∈ feasible, trace π 0 ≤ r₀)
    (hdec : ∀ π ∈ feasible, ∀ k < depth π, trace π (k + 1) < trace π k) :
    ∀ π ∈ feasible, depth π ≤ r₀ :=
  fun π hπ => (height_le (trace π) (depth π) (hdec π hπ)).trans (hstart π hπ)

/-! ### Sufficient top -/

section Sufficient

variable {Pol : Type*} (feasible : Set Pol) (depth : Pol → ℕ) (value : Pol → ℚ)

/-- Allowing levels up to `k` loses nothing: every feasible policy is matched
or beaten by a feasible policy using at most `k` levels. -/
def Sufficient (k : ℕ) : Prop :=
  ∀ π ∈ feasible, ∃ π' ∈ feasible, depth π' ≤ k ∧ value π ≤ value π'

/-- Allowing more levels never hurts: sufficiency is upward closed. -/
theorem sufficient_mono {k k' : ℕ} (hk : k ≤ k') (h : Sufficient feasible depth value k) :
    Sufficient feasible depth value k' := by
  intro π hπ
  obtain ⟨π', hπ', hd, hv⟩ := h π hπ
  exact ⟨π', hπ', hd.trans hk, hv⟩

/-- If no feasible policy uses more than `r₀` levels, `r₀` is sufficient. -/
theorem sufficient_le_r0 (r₀ : ℕ) (hbound : ∀ π ∈ feasible, depth π ≤ r₀) :
    Sufficient feasible depth value r₀ :=
  fun π hπ => ⟨π, hπ, hbound π hπ, le_rfl⟩

/-- The sufficient top: a least sufficient level exists and is at most `r₀`. -/
theorem exists_least_sufficient (r₀ : ℕ) (hbound : ∀ π ∈ feasible, depth π ≤ r₀) :
    ∃ k, k ≤ r₀ ∧ Sufficient feasible depth value k ∧
      ∀ j < k, ¬ Sufficient feasible depth value j := by
  classical
  have hex : ∃ k, Sufficient feasible depth value k :=
    ⟨r₀, sufficient_le_r0 feasible depth value r₀ hbound⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (sufficient_le_r0 feasible depth value r₀ hbound),
    Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩

/-- With finitely many feasible policies (P3, bounded depth), a best policy
exists, so the best value is attained, not only approached. -/
theorem best_exists (hfin : feasible.Finite) (hne : feasible.Nonempty) :
    ∃ π ∈ feasible, ∀ π' ∈ feasible, value π' ≤ value π := by
  obtain ⟨π, hπ, hmax⟩ := Set.exists_max_image feasible value hfin hne
  exact ⟨π, hπ, hmax⟩

end Sufficient

/-! ### Periodic outcomes -/

/-- With finitely many states, the sequence of states is eventually periodic. -/
theorem eventually_periodic {σ : Type*} [Finite σ] (step : σ → σ) (s : σ) :
    ∃ n p, 0 < p ∧ step^[n + p] s = step^[n] s := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => step^[k] s)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨i, j - i, Nat.sub_pos_of_lt hlt, by rw [Nat.add_sub_of_le hlt.le]; exact h.symm⟩
  · exact ⟨j, i - j, Nat.sub_pos_of_lt hlt, by rw [Nat.add_sub_of_le hlt.le]; exact h⟩

/-- A cycle of length `p` is a fixed point of the step repeated `p` times. -/
theorem cycle_fixed {σ : Type*} (step : σ → σ) (s : σ) (n p : ℕ)
    (h : step^[n + p] s = step^[n] s) : step^[p] (step^[n] s) = step^[n] s := by
  rw [← Function.iterate_add_apply, Nat.add_comm]
  exact h

/-- Under an evaluation that does not change along the way, a step that moves
only to strictly better states never lowers the value. -/
theorem value_iterate_mono {σ : Type*} (step : σ → σ) (V : σ → ℚ)
    (hstep : ∀ x, step x ≠ x → V x < V (step x)) (x : σ) : ∀ k, V x ≤ V (step^[k] x)
  | 0 => le_rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    by_cases hk : step (step^[k] x) = step^[k] x
    · rw [hk]; exact value_iterate_mono step V hstep x k
    · exact (value_iterate_mono step V hstep x k).trans (hstep _ hk).le

/-- With finitely many states and such a step, the sequence reaches a state
the step leaves unchanged: a fixed point, not a cycle. -/
theorem fixed_of_strict {σ : Type*} [Finite σ] (step : σ → σ) (V : σ → ℚ)
    (hstep : ∀ x, step x ≠ x → V x < V (step x)) (s : σ) :
    ∃ n, step (step^[n] s) = step^[n] s := by
  obtain ⟨n, p, hp, h⟩ := eventually_periodic step s
  refine ⟨n, ?_⟩
  by_contra hne
  have hfix := cycle_fixed step s n p h
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h1 : V (step^[n] s) < V (step (step^[n] s)) := hstep _ hne
  have h2 := value_iterate_mono step V hstep (step (step^[n] s)) q
  have h3 : step^[q] (step (step^[n] s)) = step^[n] s := by
    rw [← Function.iterate_succ_apply]
    exact hfix
  rw [h3] at h2
  exact lt_irrefl _ (h1.trans_le h2)

end ATI.Reconstruction.ReflectionTower
