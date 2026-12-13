import ATI.Reconstruction.PStarSocial

/-! # Influence carries the decision frontier (several P* holders)

The decision frontier of a system is taken over the means it represents (L-PCO):
the farthest time at which its predictions still differ among those means.
Here i's means can change which action j takes. i's prediction under a means
`m` records i's own part and the predicted consequences of the action `e m`
that j then takes, using predictions `pj` for j's actions; `pj` is what i
holds after adopting j's predictions (`PStarSocial.defer_frontier`).

* `frontier_ge_of_influence`: if two of i's means lead j to actions whose
  predicted consequences differ at `bj`, i's frontier is at least `bj`.
  Considering whether to suppress j is such a pair of means as soon as
  suppression would change what j does.
* `frontiers_equal`: in a group where every frontier is at least every other,
  all frontiers are equal, hence equal to the largest. With adopted predictions
  and represented influence, the frontiers of P* holders that can change one
  another's actions coincide with the farthest one, not with an average.

Predictions differing in the two parts are recorded as a pair, so a difference
in j's part is a difference of i's prediction; no cancellation is assumed. -/

namespace ATI.Reconstruction.PStarInfluence

/-- At time `t` the predictions differ between some two means. -/
def Differs {Means V : Type*} (pred : Means → ℕ → V) (t : ℕ) : Prop :=
  ∃ m m', pred m t ≠ pred m' t

/-- `b` is the decision frontier: the predictions differ at `b` and at no later
time. -/
def IsFrontier {Means V : Type*} (pred : Means → ℕ → V) (b : ℕ) : Prop :=
  Differs pred b ∧ ∀ t, b < t → ¬ Differs pred t

variable {Mi Aj V W : Type*}

/-- i's prediction under its means `m`: its own part, and the predicted
consequences of the action `e m` that j takes under `m`. -/
def joint (own : Mi → ℕ → W) (pj : Aj → ℕ → V) (e : Mi → Aj) :
    Mi → ℕ → W × V :=
  fun m t => (own m t, pj (e m) t)

/-- Influence reaching `bj` puts i's frontier at least at `bj`. -/
theorem frontier_ge_of_influence (own : Mi → ℕ → W) (pj : Aj → ℕ → V)
    (e : Mi → Aj) (bi bj : ℕ) (hi : IsFrontier (joint own pj e) bi)
    (hinf : ∃ m m', pj (e m) bj ≠ pj (e m') bj) : bj ≤ bi := by
  by_contra h
  have hlt : bi < bj := by omega
  obtain ⟨m, m', hne⟩ := hinf
  exact hi.2 bj hlt ⟨m, m', fun heq => hne (congrArg Prod.snd heq)⟩

/-- If every frontier in the group is at least every other, all are equal. -/
theorem frontiers_equal {ι : Type*} (b : ι → ℕ) (h : ∀ i j, b j ≤ b i) :
    ∀ i j, b i = b j :=
  fun i j => le_antisymm (h j i) (h i j)

end ATI.Reconstruction.PStarInfluence
