import ATI.Reconstruction.ATIFullAmountSemantics

/-! # Full amount per branch, common by L-FIX, maximal by the joint system
(ATI, Paper II, D10a, L-FIX, L-JS)

Order of the argument.

0. (2026-12-14) Route from T19: P*'s evaluation is the expected unrealized
   amount, and A holding P* passes over no means with a smaller one (J1, D7).
   With one estimate (L-FIX (ii)) and saturation (J2) this gives J3 and the
   maximum (`jointSystem_of_j1_j2`, `solution_eq_max`); the per-branch
   definition below is then a property of the solution (`solution_branchFull`),
   not a premise. In the world model: `containsAll_of_picksMinUnrealized`,
   `world_estimate_eq_max_of_optimal`, `world_pick_max_of_optimal`.
1. Definition (D10a, per branch). On each represented branch `m` the full
   amount read on that branch, `Fm m`, covers the purpose quantity of that
   branch: `q m ≤ Fm m` (`BranchFull`). The full amount contains all the
   meaning along the purpose's direction; a purpose quantity above it would not
   be purpose quantity. The definition looks at one branch at a time and
   compares no branches. No maximum occurs in any definition of this file.
2. L-FIX (ii). The estimates used on the branches are one number `e`
   (`Common`); in the world model this is `expectedF_common`.
3. J3 follows from 1 and 2 (`j3_of_branch`).
4. With saturation J2 (`q c = e`, `c ∈ Γ`) the joint system holds
   (`jointSystem_of_branch`), and its estimate is the largest expected meaning
   (`solution_eq_max`): maximization is a theorem.

Without 2 the definition selects nothing: the indexed amounts `Fm = q`
cover every branch and saturate every means (`indexed_covers_and_saturates`),
and they are not one number as soon as two means differ
(`indexed_not_common`).

Further: every means attaining the maximum solves the system, so a solution
exists and the estimate is unique even when the optimal means is not
(`solves_of_max`, `exists_solution`, `estimate_unique`,
`means_not_unique_example`); a trial choice below another feasible means has
no solution (`below_max_excluded`); `t < e ⟺ ∃ m ∈ Γ, t < q m`
(`lt_estimate_iff`); `0 < e ⟺ ∃ m ∈ Γ, 0 < q m` (`estimate_pos_iff`); an
impossible purpose (all `q = 0`) makes every means a solution with `e = 0`
(`impossible_selects_nothing`), which L-POS excludes. -/

namespace ATI.Reconstruction.FullAmountFirst

section Abstract

variable {Means : Type*} (Γ : Finset Means) (q : Means → ℚ)

/-- D10a, per branch: the full amount read on branch `m` covers the purpose
quantity of that branch. -/
def BranchFull (Fm : Means → ℚ) : Prop := ∀ m ∈ Γ, q m ≤ Fm m

/-- L-FIX (ii): the full amount used on every branch is one number. -/
def Common (Fm : Means → ℚ) (e : ℚ) : Prop := ∀ m ∈ Γ, Fm m = e

/-- The joint system of L-FIX in the unknowns `c` and `e`. J1: no feasible
means has a strictly smaller expected unrealized amount than `c`. J2:
saturation. J3: no feasible means has a negative expected unrealized
amount. -/
structure JointSystem (c : Means) (e : ℚ) : Prop where
  mem : c ∈ Γ
  j1 : ∀ m ∈ Γ, e - q c ≤ e - q m
  j2 : q c = e
  j3 : ∀ m ∈ Γ, 0 ≤ e - q m

variable {Γ q}

/-- J3 from the per-branch definition and L-FIX (ii). -/
theorem j3_of_branch {Fm : Means → ℚ} {e : ℚ}
    (hb : BranchFull Γ q Fm) (hc : Common Γ Fm e) : ∀ m ∈ Γ, 0 ≤ e - q m := by
  intro m hm
  have h1 := hb m hm
  rw [hc m hm] at h1
  linarith

/-- Per-branch definition + L-FIX (ii) + saturation give the joint system. -/
theorem jointSystem_of_branch {Fm : Means → ℚ} {e : ℚ} {c : Means} (hcΓ : c ∈ Γ)
    (hb : BranchFull Γ q Fm) (hcom : Common Γ Fm e) (hsat : q c = e) :
    JointSystem Γ q c e where
  mem := hcΓ
  j1 := by
    intro m hm
    have := j3_of_branch hb hcom m hm
    rw [hsat, sub_self]
    exact this
  j2 := hsat
  j3 := j3_of_branch hb hcom

/-- From T19: J1 (optimality, D7) and J2 (saturation) with one estimate give
the joint system; J3 is a consequence. -/
theorem jointSystem_of_j1_j2 {c : Means} {e : ℚ} (hcΓ : c ∈ Γ)
    (hj1 : ∀ m ∈ Γ, e - q c ≤ e - q m) (hj2 : q c = e) : JointSystem Γ q c e where
  mem := hcΓ
  j1 := hj1
  j2 := hj2
  j3 := by
    intro m hm
    have := hj1 m hm
    rw [hj2, sub_self] at this
    exact this

/-- Without L-FIX (ii): against indexed amounts `Fm = q` every means has
unrealized amount 0, so J1 holds for every choice and selects nothing. -/
theorem indexed_j1_selects_nothing :
    ∀ c ∈ Γ, ∀ m ∈ Γ, q c - q c ≤ q m - q m := by
  intro c _ m _
  simp

/-- Main theorem: the estimate of any solution is the largest expected meaning
over the feasible means. -/
theorem solution_eq_max {c : Means} {e : ℚ} (h : JointSystem Γ q c e) :
    e = Γ.sup' ⟨c, h.mem⟩ q := by
  apply le_antisymm
  · calc e = q c := h.j2.symm
      _ ≤ Γ.sup' ⟨c, h.mem⟩ q := Finset.le_sup' q h.mem
  · exact Finset.sup'_le _ _ (fun m hm => sub_nonneg.mp (h.j3 m hm))

/-- Corollary: the chosen means has the largest expected meaning. -/
theorem solution_chosen_max {c : Means} {e : ℚ} (h : JointSystem Γ q c e) :
    ∀ m ∈ Γ, q m ≤ q c := by
  intro m hm
  rw [h.j2]
  exact sub_nonneg.mp (h.j3 m hm)

/-- The estimate of a solution satisfies the per-branch definition of the full
amount on every branch. -/
theorem solution_branchFull {c : Means} {e : ℚ} (h : JointSystem Γ q c e) :
    BranchFull Γ q (fun _ => e) :=
  fun m hm => sub_nonneg.mp (h.j3 m hm)

/-- The whole chain in one statement. -/
theorem estimate_eq_max_of_branch {Fm : Means → ℚ} {e : ℚ} {c : Means} (hcΓ : c ∈ Γ)
    (hb : BranchFull Γ q Fm) (hcom : Common Γ Fm e) (hsat : q c = e) :
    e = Γ.sup' ⟨c, hcΓ⟩ q ∧ ∀ m ∈ Γ, q m ≤ q c :=
  ⟨solution_eq_max (jointSystem_of_branch hcΓ hb hcom hsat),
   solution_chosen_max (jointSystem_of_branch hcΓ hb hcom hsat)⟩

/-- Without L-FIX (ii): the indexed amounts `Fm = q` satisfy the per-branch
definition and saturate every means, so they select nothing. -/
theorem indexed_covers_and_saturates :
    BranchFull Γ q q ∧ ∀ c ∈ Γ, q c = q c :=
  ⟨fun _ _ => le_refl _, fun _ _ => rfl⟩

/-- … and they are not one number once two feasible means differ. -/
theorem indexed_not_common {a b : Means} (ha : a ∈ Γ) (hb : b ∈ Γ) (hne : q a ≠ q b) :
    ∀ e, ¬ Common Γ q e := by
  intro e h
  exact hne ((h a ha).trans (h b hb).symm)

/-- Conversely, a means with the largest expected meaning, with `e = q c`,
solves the system, and the constant amount `q c` satisfies the per-branch
definition and L-FIX (ii). -/
theorem solves_of_max {c : Means} (hcΓ : c ∈ Γ) (hmax : ∀ m ∈ Γ, q m ≤ q c) :
    JointSystem Γ q c (q c) ∧ BranchFull Γ q (fun _ => q c) ∧
      Common Γ (fun _ => q c) (q c) := by
  have hb : BranchFull Γ q (fun _ => q c) := hmax
  have hcom : Common Γ (fun _ => q c) (q c) := fun _ _ => rfl
  exact ⟨jointSystem_of_branch hcΓ hb hcom rfl, hb, hcom⟩

/-- A solution exists. -/
theorem exists_solution (hΓ : Γ.Nonempty) : ∃ c e, JointSystem Γ q c e := by
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image Γ q hΓ
  exact ⟨c, q c, (solves_of_max hc hmax).1⟩

/-- The estimate is the same in every solution. -/
theorem estimate_unique {c c' : Means} {e e' : ℚ}
    (h : JointSystem Γ q c e) (h' : JointSystem Γ q c' e') : e = e' := by
  apply le_antisymm
  · rw [← h.j2]; exact sub_nonneg.mp (h'.j3 c h.mem)
  · rw [← h'.j2]; exact sub_nonneg.mp (h.j3 c' h'.mem)

/-- A trial choice below some feasible means solves the system with no
estimate. -/
theorem below_max_excluded {c m : Means} (hm : m ∈ Γ) (hlt : q c < q m) :
    ∀ e, ¬ JointSystem Γ q c e := by
  intro e h
  have := solution_chosen_max h m hm
  linarith

/-- Characterization of the estimate from below. -/
theorem lt_estimate_iff {c : Means} {e : ℚ} (h : JointSystem Γ q c e) (t : ℚ) :
    t < e ↔ ∃ m ∈ Γ, t < q m := by
  constructor
  · intro ht
    exact ⟨c, h.mem, by rw [h.j2]; exact ht⟩
  · rintro ⟨m, hm, ht⟩
    have := sub_nonneg.mp (h.j3 m hm)
    linarith

/-- L-POS (ii): the estimate is positive iff some feasible means has positive
expected meaning. -/
theorem estimate_pos_iff {c : Means} {e : ℚ} (h : JointSystem Γ q c e) :
    0 < e ↔ ∃ m ∈ Γ, 0 < q m :=
  lt_estimate_iff h 0

/-- An impossible purpose (every expected meaning 0): every feasible means
solves the system with `e = 0`, so it selects nothing. L-POS excludes it. -/
theorem impossible_selects_nothing (h0 : ∀ m ∈ Γ, q m = 0) :
    ∀ c ∈ Γ, JointSystem Γ q c 0 := by
  intro c hc
  have h := (solves_of_max (q := q) hc (fun m hm => by rw [h0 m hm, h0 c hc])).1
  rwa [h0 c hc] at h

theorem impossible_not_pos (h0 : ∀ m ∈ Γ, q m = 0) {c : Means} {e : ℚ}
    (h : JointSystem Γ q c e) : ¬ 0 < e := by
  rw [estimate_pos_iff h]
  rintro ⟨m, hm, hpos⟩
  rw [h0 m hm] at hpos
  exact lt_irrefl 0 hpos

/-! ### Unrealized amount over time on a branch, and why the solution is F -/

/-- The unrealized amount at time `t` on the branch of `m`: the full amount on
that branch minus the purpose quantity accumulated there up to `t`. -/
def unrealizedAt {T : Type*} (Fm : Means → ℚ) (Qt : Means → T → ℚ) (m : Means) (t : T) : ℚ :=
  Fm m - Qt m t

/-- Additivity: realized part plus unrealized part is the full amount. -/
theorem realized_add_unrealized {T : Type*} (Fm : Means → ℚ) (Qt : Means → T → ℚ)
    (m : Means) (t : T) : Qt m t + unrealizedAt Fm Qt m t = Fm m := by
  unfold unrealizedAt; ring

/-- T15: purpose quantity does not decrease, so the unrealized amount does not
increase. -/
theorem unrealized_antitone {T : Type*} [Preorder T] (Fm : Means → ℚ)
    (Qt : Means → T → ℚ) (m : Means) (hmono : Monotone (Qt m)) :
    Antitone (unrealizedAt Fm Qt m) := by
  intro a b hab
  unfold unrealizedAt
  linarith [hmono hab]

/-- The unrealized amount is never negative while the purpose quantity stays
within the branch's total `q m`, which the full amount covers. -/
theorem unrealized_nonneg {T : Type*} {Fm : Means → ℚ} {Qt : Means → T → ℚ}
    {m : Means} (hm : m ∈ Γ) (hb : BranchFull Γ q Fm) (hle : ∀ t, Qt m t ≤ q m) (t : T) :
    0 ≤ unrealizedAt Fm Qt m t := by
  unfold unrealizedAt
  linarith [hb m hm, hle t]

/-- At the end of the window the unrealized amount of the branch is
`Fm m − q m`; with L-FIX (ii) it is `e − q m`, the quantity of J1–J3. -/
theorem unrealized_end {T : Type*} {Fm : Means → ℚ} {Qt : Means → T → ℚ} {e : ℚ}
    {m : Means} (hm : m ∈ Γ) (hcom : Common Γ Fm e) {tEnd : T} (hend : Qt m tEnd = q m) :
    unrealizedAt Fm Qt m tEnd = e - q m := by
  unfold unrealizedAt
  rw [hcom m hm, hend]

/-- A number below some branch's purpose quantity does not cover that branch. -/
theorem below_not_covering {e : ℚ} {m : Means} (hm : m ∈ Γ) (hlt : e < q m) :
    ¬ BranchFull Γ q (fun _ => e) := by
  intro h
  have := h m hm
  linarith

/-- A number above every branch's purpose quantity is reached on no branch. -/
theorem above_all_not_attained {e : ℚ} (hgt : ∀ m ∈ Γ, q m < e) :
    ¬ ∃ c ∈ Γ, q c = e := by
  rintro ⟨c, hc, hq⟩
  have := hgt c hc
  linarith

/-- The clauses of the definition (covers every branch, one number, reached on
the chosen branch) single out one number, the largest purpose quantity. -/
theorem clauses_unique {e : ℚ} {c : Means} (hc : c ∈ Γ)
    (hcov : BranchFull Γ q (fun _ => e)) (hreach : q c = e) :
    e = Γ.sup' ⟨c, hc⟩ q :=
  solution_eq_max (jointSystem_of_branch hc hcov (fun _ _ => rfl) hreach)

end Abstract

section Example

/-- Two means with equal expected meaning: both solve the system with the same
estimate; the estimate is unique, the optimal means is not. -/
theorem means_not_unique_example :
    JointSystem (Finset.univ : Finset Bool) (fun _ => (1 : ℚ)) false 1 ∧
    JointSystem (Finset.univ : Finset Bool) (fun _ => (1 : ℚ)) true 1 ∧
    false ≠ true := by
  refine ⟨⟨by simp, by simp, rfl, by simp⟩, ⟨by simp, by simp, rfl, by simp⟩, by decide⟩

/-- The 6/9 example of Paper II. -/
def q69 : Bool → ℚ := fun b => if b then 9 else 6

theorem example_69 :
    JointSystem (Finset.univ : Finset Bool) q69 true 9 ∧
    (∀ e, ¬ JointSystem (Finset.univ : Finset Bool) q69 false e) ∧
    (∀ e, ¬ Common (Finset.univ : Finset Bool) q69 e) := by
  refine ⟨?_, ?_, ?_⟩
  · have := (solves_of_max (Γ := (Finset.univ : Finset Bool)) (q := q69) (c := true)
      (Finset.mem_univ _) (by intro m _; cases m <;> norm_num [q69])).1
    simpa [q69] using this
  · exact below_max_excluded (m := true) (Finset.mem_univ _) (by norm_num [q69])
  · exact indexed_not_common (Finset.mem_univ false) (Finset.mem_univ true)
      (by norm_num [q69])

end Example

section World

open EvalFixedPoint RespectsReality CommonFullAmount FullAmountSemantics

variable {Means : Type*} [Fintype Means] {Ω Path : Type*} [Fintype Ω]
variable (W : WorldModel Means Ω Path)

omit [Fintype Ω] in
open Classical in
/-- The feasible means of the world model. -/
noncomputable def feasibleSet : Finset Means :=
  Finset.univ.filter (fun m => W.D.feasible m)

omit [Fintype Ω] in
theorem mem_feasibleSet {m : Means} : m ∈ feasibleSet W ↔ W.D.feasible m := by
  classical
  simp [feasibleSet]

/-- The repository's `FullAmountContainsAll` is the per-branch definition. -/
theorem containsAll_iff_branchFull (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) :
    FullAmountContainsAll W V Fm ↔
      BranchFull (feasibleSet W) (expectedQ W) (expectedF W V Fm) := by
  constructor
  · intro h m hm
    exact h m ((mem_feasibleSet W).mp hm)
  · intro h m hm
    exact h m ((mem_feasibleSet W).mpr hm)

/-- L-FIX (ii) in the world model: the estimates are one number. -/
theorem world_common (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) :
    Common (feasibleSet W) (expectedF W V Fm) (expectedF W V Fm (W.G (V Fm))) :=
  fun m _ => expectedF_common W V Fm m

/-- In the world model the chosen means and the estimate solve the joint
system, from the per-branch definition, L-FIX (ii) and saturation. -/
theorem world_jointSystem (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (hpick : W.D.feasible (W.G (V Fm))) (h : FullAmountContainsAll W V Fm) :
    JointSystem (feasibleSet W) (expectedQ W) (W.G (V Fm))
      (expectedF W V Fm (W.G (V Fm))) :=
  jointSystem_of_branch ((mem_feasibleSet W).mpr hpick)
    ((containsAll_iff_branchFull W V Fm).mp h) (world_common W V Fm)
    (expectedQ_pick W V Fm)

/-- The estimate used at every means is the largest expected M over the
feasible means. -/
theorem world_estimate_eq_max (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (hpick : W.D.feasible (W.G (V Fm))) (h : FullAmountContainsAll W V Fm) (m : Means) :
    expectedF W V Fm m =
      (feasibleSet W).sup' ⟨_, (mem_feasibleSet W).mpr hpick⟩ (expectedQ W) := by
  rw [expectedF_common W V Fm m]
  exact solution_eq_max (world_jointSystem W V Fm hpick h)

/-- L-POS (ii) in the world model: E(F) > 0 iff some feasible means has
positive expected M. -/
theorem world_repPossible_iff (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (hpick : W.D.feasible (W.G (V Fm))) (h : FullAmountContainsAll W V Fm) :
    RepPossible W V Fm ↔ ∃ m, W.D.feasible m ∧ 0 < expectedQ W m := by
  unfold RepPossible
  rw [estimate_pos_iff (world_jointSystem W V Fm hpick h)]
  constructor
  · rintro ⟨m, hm, hp⟩; exact ⟨m, (mem_feasibleSet W).mp hm, hp⟩
  · rintro ⟨m, hm, hp⟩; exact ⟨m, (mem_feasibleSet W).mpr hm, hp⟩

/-- Optimality in the world model (D7 for A holding P*): the chosen means has
the smallest expected unrealized amount among the feasible means. -/
def PicksMinUnrealized (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) : Prop :=
  ∀ m, W.D.feasible m →
    unrealized (expectedQ W) (expectedF W V Fm) (W.G (V Fm)) ≤
      unrealized (expectedQ W) (expectedF W V Fm) m

/-- With optimality, the bound `FullAmountContainsAll` (and so the D10
remainder condition) is no longer an assumption: it follows. -/
theorem containsAll_of_picksMinUnrealized (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (hopt : PicksMinUnrealized W V Fm) : FullAmountContainsAll W V Fm := by
  intro m hm
  have h := hopt m hm
  unfold unrealized at h
  have e1 := expectedQ_pick W V Fm
  have e2 := expectedF_common W V Fm m
  linarith

/-- With optimality, the estimate used at every means is the largest expected
M over the feasible means. -/
theorem world_estimate_eq_max_of_optimal (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (hpick : W.D.feasible (W.G (V Fm))) (hopt : PicksMinUnrealized W V Fm) (m : Means) :
    expectedF W V Fm m =
      (feasibleSet W).sup' ⟨_, (mem_feasibleSet W).mpr hpick⟩ (expectedQ W) :=
  world_estimate_eq_max W V Fm hpick (containsAll_of_picksMinUnrealized W V Fm hopt) m

/-- … and the chosen means has the largest expected M. -/
theorem world_pick_max_of_optimal (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (hopt : PicksMinUnrealized W V Fm) :
    ∀ m, W.D.feasible m → expectedQ W m ≤ expectedQ W (W.G (V Fm)) :=
  pick_max_of_full_amount W V Fm (containsAll_of_picksMinUnrealized W V Fm hopt)

end World

end ATI.Reconstruction.FullAmountFirst
