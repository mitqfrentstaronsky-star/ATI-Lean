import Mathlib.Data.Set.Finite.Lemmas
import ATI.Reconstruction.ATIEbitForm

/-! # Finite decisions and a best policy over a holding

Paper II, T-OF (existence without the cost premise) and L-PCO.

* `decisions_finite_of_bounded`: the decision events of a holding are
  finite. Each decision is an interaction with at least one Ebit unit, and
  over a holding that ends A's M increases by a finite amount `B`, so every
  finite set of decisions has Ebit at most `B` (Paper I, Lemma A.2b). This
  supplies the finiteness of `RatchetFinite.Holding.decisions`.
* `best_policy_exists`: a policy assigns to each information state an
  option available there. Over a holding that ends the information states
  are finitely many (finitely many decisions, finitely many options at each,
  finitely many possible returns of each computation, Paper I, Lemma
  A.2a(i)), and each has finitely many options, at least one of them (acting
  now). Then the policies are finitely many and one of them has the largest
  value, whatever the value of a policy is (for instance its expected
  meaning). This is optimality over whole policies, not only at each
  decision (`RatchetFinite.optimal_strategy_exists`). -/

namespace ATI.Reconstruction.PolicyFinite

theorem decisions_finite_of_bounded {ι : Type*} (S : Set ι) (N : ι → ℕ) (B : ℝ)
    (hN : ∀ e ∈ S, 1 ≤ N e)
    (hB : ∀ F : Finset ι, (↑F : Set ι) ⊆ S → EbitForm.ebit F N ≤ B) :
    S.Finite :=
  by
    by_contra infinite
    obtain ⟨n : ℕ, hn⟩ := exists_nat_gt B
    obtain ⟨F, hsub, hcard⟩ := Set.Infinite.exists_subset_card_eq infinite n
    have lower := EbitForm.ebit_ge_card F N (fun e he => hN e (hsub he))
    rw [hcard] at lower
    exact (not_le_of_gt hn) (lower.trans (hB F hsub))

theorem best_policy_exists {Info : Type*} [Finite Info] (Opt : Info → Type*)
    [∀ i, Finite (Opt i)] [∀ i, Nonempty (Opt i)]
    (V : ((i : Info) → Opt i) → ℝ) :
    ∃ π : (i : Info) → Opt i, ∀ π' : (i : Info) → Opt i, V π' ≤ V π :=
  Finite.exists_max V

end ATI.Reconstruction.PolicyFinite
