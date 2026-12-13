import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Lattice
import ATI.Reconstruction.ATIFiniteFrontier

/-! # τ_R is finite (positive proof)

The window of P* is produced by acts of evaluation. A push is a means chosen
under P* (T-OF (c)); it forms an evaluation of a definite window, by stepwise
computation or by a law in one step, and it can run while A acts. Announcing
a number forms no evaluation and moves no frontier (L-PCO (b)). A
second-order evaluation, whether to stop now or push further, has the
present choice as its object and is completed now, even when it uses a law
about the trend of all further pushes.

Part A. An evaluation evaluates a realization, and a realization is completed
at a time label (D7). P* counts every interaction on A's forward cone
(Cor 1.4.2), so its realization on a stretch is completed at the last event
of the cone in that stretch. On a stretch in which the cone's events never
stop there is no last event and the realization is never completed
(`not_completes_of_cofinal`); a stretch whose realization is completed has
its events bounded by a time label (`completes_bounded`). Hence every
evaluation object has a finite end. An infinite end occurs only as a trend in
a model, never as a value an evaluation reaches.

Part B. At each decision the frontier is H* of that decision's records
(`FiniteFrontier`); the holding of P* ends, and its decisions are finitely
many events. τ_R, the ratchet at the last holding time, is the largest of
finitely many finite frontiers (`frontier_le_tauR`, `objects_within_tauR`,
`tauR_eq_ratchet`); the ratchet never moves back (`ratchet_mono`).

Part C. At each decision the represented options are finitely many (each is a
formed record), so a best one exists, and choosing it at every decision is an
optimal strategy (`optimal_strategy_exists`). It stops where pushing no
longer gains (a fixed point of the frontier update, `update_stop`) or keeps
pushing where every push gains. Either way the frontier reached over the
holding is finite (`frontier_finite_regardless`): this uses neither a cost of
pushing nor the existence of a fixed point. -/

namespace ATI.Reconstruction.RatchetFinite

open ATI.Reconstruction.FiniteFrontier

/-! ### Part A: completion of a realization on a stretch -/

/-- The realization of P* on a stretch `J` of times is completed when the
cone's events in `J` (the set `Ev`) are finitely many: it is completed at the
last of them. -/
def Completes (J Ev : Set ℕ) : Prop := (J ∩ Ev).Finite

/-- A completed realization has its events bounded by a time label. -/
theorem completes_bounded {J Ev : Set ℕ} (h : Completes J Ev) :
    ∃ e, ∀ k ∈ J ∩ Ev, k ≤ e := by
  obtain ⟨e, he⟩ := Set.Finite.bddAbove (show (J ∩ Ev).Finite from h)
  exact ⟨e, fun k hk => he hk⟩

/-- On a stretch where the cone's events never stop, the realization is never
completed. -/
theorem not_completes_of_cofinal {J Ev : Set ℕ}
    (hcof : ∀ n, ∃ k ∈ J ∩ Ev, n ≤ k) : ¬ Completes J Ev := by
  intro h
  obtain ⟨e, he⟩ := completes_bounded h
  obtain ⟨k, hk, hle⟩ := hcof (e + 1)
  have := he k hk
  omega

/-! ### Part B: the frontier at each decision and τ_R -/

/-- The holding of P*: its decision events, finitely many, and at each the
records, the formed differences, the object ends and the decision time. -/
structure Holding (Dec Block Rec Ev Means : Type*) where
  /-- Decision events while A holds P*. -/
  decisions : Set Dec
  /-- The holding ends and its events are discrete, so its decisions are
  finitely many. -/
  decisions_finite : decisions.Finite
  /-- The evaluation records at each decision. -/
  records : Dec → Records Block Rec Ev
  /-- The formed differences at each decision. -/
  diff : Dec → Means → Means → Block → ℚ
  /-- The end of each evaluation object (a time label, by Part A). -/
  endT : Block → ℕ
  /-- The time of each decision. -/
  time : Dec → ℕ

variable {Dec Block Rec Ev Means : Type*}

/-- The frontier b at a decision: H* of its records. -/
noncomputable def frontier (H : Holding Dec Block Rec Ev Means) (d : Dec) : ℕ :=
  Hstar (H.records d) (H.diff d) H.endT (H.time d)

/-- The ratchet B at time `t`: the largest frontier of the decisions up to `t`. -/
noncomputable def ratchet (H : Holding Dec Block Rec Ev Means) (t : ℕ) : ℕ :=
  (H.decisions_finite.toFinset.filter (fun d => H.time d ≤ t)).sup (frontier H)

/-- τ_R: the largest frontier over the holding. -/
noncomputable def tauR (H : Holding Dec Block Rec Ev Means) : ℕ :=
  H.decisions_finite.toFinset.sup (frontier H)

theorem frontier_le_tauR (H : Holding Dec Block Rec Ev Means) {d : Dec}
    (hd : d ∈ H.decisions) : frontier H d ≤ tauR H :=
  Finset.le_sup ((Set.Finite.mem_toFinset _).2 hd)

/-- Every object carrying a formed difference at any decision of the holding
ends by τ_R. -/
theorem objects_within_tauR (H : Holding Dec Block Rec Ev Means) {d : Dec}
    (hd : d ∈ H.decisions) {b : Block} (hb : b ∈ support (H.records d) (H.diff d)) :
    H.endT b ≤ tauR H :=
  (end_le_Hstar (H.records d) (H.diff d) H.endT (H.time d) hb).trans (frontier_le_tauR H hd)

/-- The ratchet never moves back. -/
theorem ratchet_mono (H : Holding Dec Block Rec Ev Means) {t t' : ℕ} (h : t ≤ t') :
    ratchet H t ≤ ratchet H t' := by
  apply Finset.sup_mono
  intro d hd
  simp only [Finset.mem_filter] at hd ⊢
  exact ⟨hd.1, hd.2.trans h⟩

theorem ratchet_le_tauR (H : Holding Dec Block Rec Ev Means) (t : ℕ) :
    ratchet H t ≤ tauR H :=
  Finset.sup_mono (Finset.filter_subset _ _)

/-- At the last holding time the ratchet is τ_R. -/
theorem tauR_eq_ratchet (H : Holding Dec Block Rec Ev Means) {tl : ℕ}
    (htl : ∀ d ∈ H.decisions, H.time d ≤ tl) : ratchet H tl = tauR H := by
  unfold ratchet tauR
  rw [Finset.filter_true_of_mem]
  intro d hd
  exact htl d ((Set.Finite.mem_toFinset _).1 hd)

/-- τ_R is the frontier of some decision of a nonempty holding. -/
theorem tauR_attained (H : Holding Dec Block Rec Ev Means) (hne : H.decisions.Nonempty) :
    ∃ d ∈ H.decisions, frontier H d = tauR H := by
  obtain ⟨d, hd, heq⟩ := Finset.exists_mem_eq_sup H.decisions_finite.toFinset
    ((Set.Finite.toFinset_nonempty _).2 hne) (frontier H)
  exact ⟨d, (Set.Finite.mem_toFinset _).1 hd, heq.symm⟩

/-! ### Part C: optimal strategy, fixed point or continued pushing -/

/-- An option at a decision: stop pushing (and act on the present
evaluation), or push the frontier to `h`, possibly while acting. By Part A a
push target is a time label. -/
inductive Step
  | stop
  | push (h : ℕ)

/-- The frontier a step reaches from the current frontier. -/
def update (cur : ℕ) : Step → ℕ
  | Step.stop => cur
  | Step.push h => max cur h

/-- Stopping leaves the frontier unchanged: a fixed point of the update. -/
theorem update_stop (cur : ℕ) : update cur Step.stop = cur := rfl

/-- The target of a step (zero for stopping). -/
def target : Step → ℕ
  | Step.stop => 0
  | Step.push h => h

/-- At each decision the represented options are finitely many and at least
one is represented, so a best option exists at every decision; choosing it
at every decision is an optimal strategy. -/
theorem optimal_strategy_exists (opts : Dec → Set Step) (hfin : ∀ d, (opts d).Finite)
    (hne : ∀ d, (opts d).Nonempty) (V : Dec → Step → ℚ) :
    ∃ σ : Dec → Step, ∀ d, σ d ∈ opts d ∧ ∀ o ∈ opts d, V d o ≤ V d (σ d) := by
  choose σ hσ using fun d => Set.exists_max_image (opts d) (V d) (hfin d) (hne d)
  exact ⟨σ, fun d => hσ d⟩

/-- Whatever the strategy, whether it stops somewhere or pushes at every
decision, the targets it reaches over a holding with finitely many decisions
are bounded by one natural number. -/
theorem frontier_finite_regardless (decisions : Set Dec) (hfin : decisions.Finite)
    (σ : Dec → Step) : ∃ N, ∀ d ∈ decisions, target (σ d) ≤ N :=
  ⟨hfin.toFinset.sup (fun d => target (σ d)),
    fun d hd => Finset.le_sup (f := fun d => target (σ d)) ((Set.Finite.mem_toFinset _).2 hd)⟩

end ATI.Reconstruction.RatchetFinite
