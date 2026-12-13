import ATI.Reconstruction.ATIPStarEndpoint

/-! Finite stopping certificates for meta-reflection in a fixed evaluation window.
Values are for complete strategies, including subsequent action and computation costs. -/
namespace ATI.Reconstruction.MetaReflectionStopping

variable {Strategy State : Type*}

/-- A strict bound excludes every represented continuation against the same
available immediate action, including continuations that compute a certificate. -/
theorem continuation_strictly_worse
    (value : Strategy → ℚ) (act : Strategy) (continues : Strategy → Prop)
    (gain loss : ℚ)
    (bound : ∀ p, continues p → value p - value act ≤ gain - loss)
    (strict : gain < loss) :
    ∀ p, continues p → value p < value act := by
  intro p hp
  linarith [bound p hp]

/-- At equality a continuation is at most as good as immediate action. -/
theorem continuation_no_better
    (value : Strategy → ℚ) (act : Strategy) (continues : Strategy → Prop)
    (gain loss : ℚ)
    (bound : ∀ p, continues p → value p - value act ≤ gain - loss)
    (weak : gain ≤ loss) :
    ∀ p, continues p → value p ≤ value act := by
  intro p hp
  linarith [bound p hp]

/-- A uniform vanishing gain bound and a uniform eventual positive loss bound
give a common depth after which every continuation is strictly worse. -/
theorem uniform_finite_stopping
    (reachable : ℕ → State → Prop) (value : State → Strategy → ℚ)
    (act : State → Strategy) (continues : State → Strategy → Prop)
    (gain loss : ℕ → State → ℚ)
    (bound : ∀ n s, reachable n s → ∀ p, continues s p →
      value s p - value s (act s) ≤ gain n s - loss n s)
    (gain_vanishes : ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ s,
      reachable n s → gain n s < ε)
    (loss_positive : ∃ ε : ℚ, 0 < ε ∧ ∃ N, ∀ n ≥ N, ∀ s,
      reachable n s → ε ≤ loss n s) :
    ∃ N, ∀ n ≥ N, ∀ s, reachable n s → ∀ p, continues s p →
      value s p < value s (act s) := by
  obtain ⟨ε, hε, L, hL⟩ := loss_positive
  obtain ⟨G, hG⟩ := gain_vanishes ε hε
  refine ⟨max G L, ?_⟩
  intro n hn s hs
  exact continuation_strictly_worse (value s) (act s) (continues s)
    (gain n s) (loss n s) (bound n s hs)
    ((hG n ((le_max_left G L).trans hn) s hs).trans_le
      (hL n ((le_max_right G L).trans hn) s hs))

/-- A fixed-depth plan that is no worse than acting now fits within the
gross-gain budget when every step incurs at least the stated cost. -/
theorem depth_bound_of_noninferior
    (cost : ℕ → ℚ) (floor gain net : ℚ) (n : ℕ)
    (step_cost : ∀ k < n, floor ≤ cost k)
    (net_bound : net ≤ gain - ∑ k ∈ Finset.range n, cost k)
    (noninferior : 0 ≤ net) :
    (n : ℚ) * floor ≤ gain := by
  apply PStarEndpointProof.cost_steps_bounded cost floor gain n step_cost
  linarith

/-- A bounded value profile can strictly improve at every finite depth. -/
theorem bounded_profile_without_optimal_depth :
    ∃ v : ℕ → ℚ, (∀ n, v n ≤ 1) ∧ ∀ n, v n < v (n + 1) := by
  refine ⟨fun n => 1 - (1 / 2 : ℚ) ^ n, ?_, ?_⟩
  · intro n
    have h : 0 ≤ (1 / 2 : ℚ) ^ n := pow_nonneg (by norm_num) _
    linarith
  · intro n
    have h : 0 < (1 / 2 : ℚ) ^ n := pow_pos (by norm_num) _
    change 1 - (1 / 2 : ℚ) ^ n < 1 - (1 / 2 : ℚ) ^ (n + 1)
    rw [pow_succ]
    linarith

/-- A check on bounds already available to the agent. The work of obtaining
and validating the bounds belongs to the strategy that supplies them. -/
def separatedBounds (upper lower : ℚ) : Bool :=
  decide (upper < lower)

/-- One upper bound on the entire represented continuation class and one
lower bound on immediate action suffice for a strict stopping margin. -/
theorem margin_of_separated_bounds
    (value : Strategy → ℚ) (act : Strategy) (continues : Strategy → Prop)
    (upper lower : ℚ)
    (upper_valid : ∀ p, continues p → value p ≤ upper)
    (lower_valid : lower ≤ value act)
    (passes : separatedBounds upper lower = true) :
    ∀ p, continues p → value p - value act ≤ -(lower - upper) ∧
      value p < value act := by
  have separated : upper < lower := by
    simpa [separatedBounds] using passes
  intro p hp
  have hpUpper := upper_valid p hp
  constructor <;> linarith

/-- The value of acquiring a certificate includes its complete downstream
payoff, with the acquisition cost subtracted once. A strict bound on any
possible improvement over acting now rules out the acquisition. -/
theorem acquisition_strictly_worse
    (actValue downstreamValue cost gainUpper : ℚ)
    (gain_valid : downstreamValue - actValue ≤ gainUpper)
    (too_costly : gainUpper < cost) :
    downstreamValue - cost < actValue := by
  linarith

/-- Extra precision loses when its downstream gain cannot cover its extra
cost. Equal downstream values are the special case of zero downstream gain. -/
theorem refinement_strictly_worse
    (coarseValue refinedValue coarseCost refinedCost gainUpper : ℚ)
    (gain_valid : refinedValue - coarseValue ≤ gainUpper)
    (too_costly : gainUpper < refinedCost - coarseCost) :
    refinedValue - refinedCost < coarseValue - coarseCost := by
  exact acquisition_strictly_worse (coarseValue - coarseCost) refinedValue refinedCost
    (gainUpper + coarseCost) (by linarith) (by linarith)

end ATI.Reconstruction.MetaReflectionStopping
