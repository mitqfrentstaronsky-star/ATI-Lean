import ATI.Reconstruction.ATIRatchetWindow

/-! # Several P* holders: telling, stalling, identification, deference

All statements are about agents that hold P*. Each result names its premises;
none of them is an axiom.

* Telling versus suppression (`tell_ge_suppress`, `no_gain_from_suppression`).
  `V` is the evaluation that i and j share once j has adopted i's information:
  same prior, same information, same window, connected S. These conditions are
  not supplied by ATI (different agents may have different priors, D26); they
  are the premise `hc` below, read as "after adoption j picks a maximal means
  of the shared evaluation".
* Stalling of one-step expansion (`myopic_stall`, `stall_but_plan_pays`). If
  the first step of expansion changes no choice, a rule that looks one step
  ahead never expands, while a represented plan of `K` steps can pay. The
  stall is a limit of what is represented (O3), not of P*.
* Identification of windows from behaviour (`indistinguishable`). Windows that
  produce the same choices on the observed situations cannot be told apart by
  any rule that reads only those choices.
* Deference moves the decision frontier (`defer_frontier`). If i adopts, on
  the stretch past its own frontier, predictions whose frontier is `bj`, its
  frontier becomes `bj`. The adopted predictions are j's predictions with i's
  extra evidence taken into account; that they keep frontier `bj` is the
  premise `hq`. Learning only the number `bj` changes no prediction and so
  moves no frontier.

Invariance of the ranking under a longer window when the means do not differ
beyond the current window is `RatchetWindow.rank_agrees_if_equal_tail`. -/

namespace ATI.Reconstruction.PStarSocial

section Tell

variable {Act : Type*}

/-- Telling is not worse than suppression when communication costs at most the
cost of suppression plus the meaning it destroys. `a` is j's current choice,
`c` its choice after adopting i's information, `x` its choice after being
suppressed, `L` the meaning destroyed by suppression, `cs` and `cc` the costs
of suppressing and of telling, all measured in M on the shared window. -/
theorem tell_ge_suppress (V : Act → ℚ) (a c x : Act) (L cs cc : ℚ)
    (hc : ∀ y, V y ≤ V c) (hcost : cc ≤ cs + L) :
    (V x - L - V a) - cs ≤ (V c - V a) - cc := by
  have hx := hc x
  linarith

/-- With a shared evaluation and j already at a maximal means, suppression has
no positive value. -/
theorem no_gain_from_suppression (V : Act → ℚ) (c x : Act) (L cs : ℚ)
    (hc : ∀ y, V y ≤ V c) (hL : 0 ≤ L) (hcs : 0 ≤ cs) :
    (V x - L - V c) - cs ≤ 0 := by
  have hx := hc x
  linarith

end Tell

section Stall

/-- Expansion by one step of length `d` whenever the gain of that step, `g b`,
exceeds its cost `c`. -/
def myopic (g : ℕ → ℚ) (c : ℚ) (d b0 : ℕ) : ℕ → ℕ
  | 0 => b0
  | n + 1 =>
    if c < g (myopic g c d b0 n) then myopic g c d b0 n + d else myopic g c d b0 n

/-- If the first step does not pay, one-step expansion never starts. -/
theorem myopic_stall (g : ℕ → ℚ) (c : ℚ) (d b0 : ℕ) (h : g b0 ≤ c) :
    ∀ n, myopic g c d b0 n = b0
  | 0 => rfl
  | n + 1 => by
    have ih := myopic_stall g c d b0 h n
    simp only [myopic, ih]
    rw [if_neg (not_lt.mpr h)]

/-- The first step changes no choice (gain `0`) while a plan of `K` steps,
represented as one means, gains `G > K c`: one-step expansion stalls, the plan
pays. -/
theorem stall_but_plan_pays (g : ℕ → ℚ) (c G : ℚ) (d b0 K : ℕ)
    (h0 : g b0 = 0) (hc : 0 < c) (hG : (K : ℚ) * c < G) :
    (∀ n, myopic g c d b0 n = b0) ∧ 0 < G - K * c := by
  refine ⟨myopic_stall g c d b0 (by rw [h0]; exact le_of_lt hc), ?_⟩
  linarith

end Stall

section Ident

variable {W S α β : Type*}

/-- The choices of an agent with window `w`, read on the observed situations. -/
def observed (ch : W → S → α) (obs : Set S) (w : W) : obs → α :=
  fun s => ch w s.1

/-- Windows with the same choices on the observed situations are not told
apart by any rule reading those choices. -/
theorem indistinguishable (ch : W → S → α) (obs : Set S) (w₁ w₂ : W)
    (h : ∀ s ∈ obs, ch w₁ s = ch w₂ s) (f : (obs → α) → β) :
    f (observed ch obs w₁) = f (observed ch obs w₂) := by
  congr 1
  funext s
  exact h s.1 s.2

end Ident

section Defer

variable {Means : Type*}

/-- At time `t` the predictions differ between some two means. -/
def Differs (pred : Means → ℕ → ℚ) (t : ℕ) : Prop :=
  ∃ m m', pred m t ≠ pred m' t

/-- `b` is the decision frontier of `pred`: the predictions differ at `b` and
at no later time. -/
def IsFrontier (pred : Means → ℕ → ℚ) (b : ℕ) : Prop :=
  Differs pred b ∧ ∀ t, b < t → ¬ Differs pred t

/-- i keeps its own predictions up to its frontier `bi` and adopts `q` after it. -/
def defer (own q : Means → ℕ → ℚ) (bi : ℕ) : Means → ℕ → ℚ :=
  fun m t => if t ≤ bi then own m t else q m t

/-- Adopting predictions with frontier `bj > bi` moves i's frontier to `bj`. -/
theorem defer_frontier (own q : Means → ℕ → ℚ) (bi bj : ℕ) (hlt : bi < bj)
    (hq : IsFrontier q bj) : IsFrontier (defer own q bi) bj := by
  constructor
  · obtain ⟨m, m', h⟩ := hq.1
    have hn : ¬ bj ≤ bi := by omega
    exact ⟨m, m', by simpa [defer, hn] using h⟩
  · intro t ht hd
    obtain ⟨m, m', h⟩ := hd
    have hn : ¬ t ≤ bi := by omega
    exact hq.2 t ht ⟨m, m', by simpa [defer, hn] using h⟩

end Defer

end ATI.Reconstruction.PStarSocial
