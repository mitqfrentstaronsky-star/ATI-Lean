import ATI.Reconstruction.ATICommonFullAmount

/-! # The full amount as all meaning in P*'s direction (ATI, Paper II, L-FIX (iii), L-POS)

Definition (full amount): F is all the meaning produced along the direction of
the purpose's realization. For P*, every represented branch is directed
(coverage, `expectedQ`), so the full amount used while evaluating `m` contains
all the directed meaning under `m` (`FullAmountContainsAll`).

With this definition the D10 remainder condition (`D10Remainder`, J3) is no
longer a premise of `pick_max`: it follows (`d10Remainder_of_containsAll`),
and the two are equivalent (`containsAll_iff_d10Remainder`).

Positivity (2026-12-13, L-POS). E(F) − E(Q | m) = 0 by itself does not make
the chosen means faithful in any sense that matters: for an impossible
purpose E(F) = E(Q | m) = 0 under every means, so every means satisfies
saturation, the remainder condition and maximality, and nothing is ranked
(`impossible_every_means_faithful`). The main theorem therefore carries
L-POS (ii), E(F) > 0 (`RepPossible`), and concludes E(Q | c) > 0 as well
(`pick_max_of_full_amount_pos`). -/

namespace ATI.Reconstruction.FullAmountSemantics

open EvalFixedPoint RespectsReality CommonFullAmount

variable {Means : Type*} [Fintype Means] {Ω Path : Type*} [Fintype Ω]
variable (W : WorldModel Means Ω Path)

/-- The full amount contains all the directed meaning of every feasible branch. -/
def FullAmountContainsAll (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) : Prop :=
  ∀ m, W.D.feasible m → expectedQ W m ≤ expectedF W V Fm m

/-- L-POS (ii): A represents P* as possible, E(F) > 0 (read at the chosen
means; by `expectedF_common` the reading point does not matter). -/
def RepPossible (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) : Prop :=
  0 < expectedF W V Fm (W.G (V Fm))

/-- J3 from the definition of the full amount. -/
theorem d10Remainder_of_containsAll (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (h : FullAmountContainsAll W V Fm) : D10Remainder W V Fm := by
  intro m hm
  show 0 ≤ expectedF W V Fm m - expectedQ W m
  exact sub_nonneg.mpr (h m hm)

/-- The definition and J3 say the same thing. -/
theorem containsAll_iff_d10Remainder (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) :
    FullAmountContainsAll W V Fm ↔ D10Remainder W V Fm := by
  constructor
  · exact d10Remainder_of_containsAll W V Fm
  · intro h m hm
    have h' : 0 ≤ expectedF W V Fm m - expectedQ W m := h m hm
    exact sub_nonneg.mp h'

/-- The chosen means has the largest expected M, from the definition of the
full amount, L-FIX (ii) (`expectedF_common`) and saturation (`expectedQ_pick`).
No positivity is used, and for an impossible purpose this says nothing
(`impossible_every_means_faithful`); use `pick_max_of_full_amount_pos`. -/
theorem pick_max_of_full_amount (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (h : FullAmountContainsAll W V Fm) :
    ∀ m, W.D.feasible m → expectedQ W m ≤ expectedQ W (W.G (V Fm)) :=
  pick_max W V Fm (d10Remainder_of_containsAll W V Fm h)

/-- Under saturation, E(F) > 0 ⟺ E(Q | c) > 0. -/
theorem repPossible_iff (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) :
    RepPossible W V Fm ↔ 0 < expectedQ W (W.G (V Fm)) := by
  unfold RepPossible
  rw [expectedQ_pick W V Fm]

/-- Main theorem with positivity: for P* represented as possible, the chosen
means has the largest expected M, that maximum is positive, and the one
estimate E(F) is positive at every means compared. -/
theorem pick_max_of_full_amount_pos (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (h : FullAmountContainsAll W V Fm) (hpos : RepPossible W V Fm) :
    (∀ m, W.D.feasible m → expectedQ W m ≤ expectedQ W (W.G (V Fm)))
      ∧ 0 < expectedQ W (W.G (V Fm))
      ∧ ∀ m, 0 < expectedF W V Fm m := by
  refine ⟨pick_max_of_full_amount W V Fm h, (repPossible_iff W V Fm).mp hpos, ?_⟩
  intro m
  rw [expectedF_common W V Fm m]
  exact hpos

/-- The degenerate case: if E(F) = 0 and E(Q | m) = 0 for every means (an
impossible purpose), every means is faithful, E(F) − E(Q | m) = 0, and J3
holds, so these conditions select nothing. -/
theorem impossible_every_means_faithful (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (hQ : ∀ m, expectedQ W m = 0) (hF : ∀ m, expectedF W V Fm m = 0) :
    D10Remainder W V Fm ∧ (∀ m, Faithful W V Fm m)
      ∧ (∀ m, unrealized (expectedQ W) (expectedF W V Fm) m = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m _
    show 0 ≤ expectedF W V Fm m - expectedQ W m
    simp [hF m, hQ m]
  · intro m
    show expectedQ W m = expectedF W V Fm m
    rw [hF m, hQ m]
  · intro m
    show expectedF W V Fm m - expectedQ W m = 0
    rw [hF m, hQ m, sub_zero]

/-- … and it is excluded by L-POS (ii). -/
theorem impossible_not_repPossible (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (hF : ∀ m, expectedF W V Fm m = 0) : ¬ RepPossible W V Fm := by
  unfold RepPossible
  rw [hF]
  exact lt_irrefl 0

end ATI.Reconstruction.FullAmountSemantics
