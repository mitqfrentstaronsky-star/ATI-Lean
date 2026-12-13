import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparing two histories event by event

Paper I, Proposition A.5(i); used in Paper II, L-ND(i).

`Em` and `En` are the effective events of two histories, `mag` the Ebit of
each event. `φ` pairs every event of the first history with an event of the
second that has the same participants, the same transition at the same
coupling and the same relevant provenance; such paired events have equal
Ebit, since the Ebit of an event is fixed by its coupling and provenance
(Paper I, Lemma A.2a), whatever formula realizes it. Then the difference of
the totals is the Ebit of the unpaired events of the second history, and,
since every event carries at least one unit, it is at least their number.

* `pairing_diff`: difference of totals = sum over the unpaired events.
* `pairing_lower_bound`: difference of totals ≥ number of unpaired events.
* `pairing_strict`: one unpaired event already makes the second total larger.

Neither result uses the value of any single event beyond the unit lower
bound, so they do not depend on how the result coordinate is expressed. -/

namespace ATI.Reconstruction.EventPairing

variable {α : Type*} [DecidableEq α]

theorem pairing_diff (Em En : Finset α) (mag : α → ℝ) (φ : α → α)
    (hmaps : ∀ e ∈ Em, φ e ∈ En)
    (hinj : Set.InjOn φ Em)
    (hmag : ∀ e ∈ Em, mag (φ e) = mag e) :
    (∑ e ∈ En, mag e) - ∑ e ∈ Em, mag e = ∑ e ∈ En \ Em.image φ, mag e := by
  have hsub : Em.image φ ⊆ En := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨e, he, rfl⟩ := hx
    exact hmaps e he
  have himg : ∑ e ∈ Em.image φ, mag e = ∑ e ∈ Em, mag e := by
    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    exact Finset.sum_congr rfl (fun e he => hmag e he)
  have hsplit : ∑ e ∈ En \ Em.image φ, mag e + ∑ e ∈ Em.image φ, mag e
      = ∑ e ∈ En, mag e := Finset.sum_sdiff hsub
  rw [← hsplit, himg]
  ring

theorem pairing_lower_bound (Em En : Finset α) (mag : α → ℝ) (φ : α → α)
    (hmaps : ∀ e ∈ Em, φ e ∈ En)
    (hinj : Set.InjOn φ Em)
    (hmag : ∀ e ∈ Em, mag (φ e) = mag e)
    (hge : ∀ e ∈ En, 1 ≤ mag e) :
    ((En \ Em.image φ).card : ℝ) ≤ (∑ e ∈ En, mag e) - ∑ e ∈ Em, mag e := by
  rw [pairing_diff Em En mag φ hmaps hinj hmag]
  calc ((En \ Em.image φ).card : ℝ) = ∑ e ∈ En \ Em.image φ, (1 : ℝ) := by simp
    _ ≤ ∑ e ∈ En \ Em.image φ, mag e :=
        Finset.sum_le_sum (fun e he => hge e (Finset.mem_sdiff.mp he).1)

theorem pairing_strict (Em En : Finset α) (mag : α → ℝ) (φ : α → α)
    (hmaps : ∀ e ∈ Em, φ e ∈ En)
    (hinj : Set.InjOn φ Em)
    (hmag : ∀ e ∈ Em, mag (φ e) = mag e)
    (hge : ∀ e ∈ En, 1 ≤ mag e)
    {u : α} (hu : u ∈ En) (hunp : u ∉ Em.image φ) :
    ∑ e ∈ Em, mag e < ∑ e ∈ En, mag e := by
  have hb := pairing_lower_bound Em En mag φ hmaps hinj hmag hge
  have hcard0 : 0 < (En \ Em.image φ).card :=
    Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, hunp⟩⟩
  have hcard : 1 ≤ (En \ Em.image φ).card := by omega
  have hcard' : (1 : ℝ) ≤ ((En \ Em.image φ).card : ℝ) := by exact_mod_cast hcard
  linarith

end ATI.Reconstruction.EventPairing
