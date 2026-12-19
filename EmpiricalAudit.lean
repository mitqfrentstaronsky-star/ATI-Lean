import V3.T19OriginAudit

namespace ATI.FourScore.Empirical
open Origin

structure Audit2 (V : Reader) : Prop where
  sure : ∀ a : Rat, 0 ≤ a → Balanced (fun _ : Unit => a - V.run (atom a))
  masked : ∀ X Z a, Simple X → Simple Z → 0 ≤ a → V.run X ≠ a →
    Balanced (auditError V X Z a)

/-- A stream of actual binary observations, restricted to occurrences of
    the same forecast. No identification of trials across actions. -/
def freq (s : Nat → Bool) (n : Nat) : Rat :=
  (((List.range (n+1)).filter s).length : Rat) / ((n+1 : Nat) : Rat)

def small (e : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → -ε < e n ∧ e n < ε

/-- Frequency balance expressed in any fixed unit u. This is a condition
    on observations alone. It mentions neither forecasts nor scores. -/
def fair (s : Nat → Bool) : Prop := ∀ u : Rat, small (fun n => (freq s n - 1/2)*u)

def residual (s : Nat → Bool) (a b w : Rat) (n : Nat) : Rat :=
  freq s n * (a-w) + (1-freq s n) * (b-w)

/-- An explicit empirical premise. A single finite history does not supply it. -/
def Calibration (V : Reader) : Prop :=
  ∀ a b : Rat, 0 ≤ a → 0 ≤ b →
    ∃ s : Nat → Bool, fair s ∧ small (residual s a b (pair V a b))

theorem sample_bound (s : Nat → Bool) (a b w ε δ : Rat) (n : Nat)
    (f : -δ < (freq s n - 1/2)*(a-b) ∧ (freq s n - 1/2)*(a-b) < δ)
    (e : -ε < residual s a b w n ∧ residual s a b w n < ε) :
    (a+b)/2 - (ε+δ) < w ∧ w < (a+b)/2 + (ε+δ) := by
  unfold residual at e
  grind

theorem stable_midpoint {s : Nat → Bool} {a b w : Rat}
    (freqOK : fair s) (errOK : small (residual s a b w)) : w = (a+b)/2 := by
  have bound (ε : Rat) (he : 0 < ε) :
      (a+b)/2 - (ε+ε) < w ∧ w < (a+b)/2 + (ε+ε) := by
    obtain ⟨i,fi⟩ := freqOK (a-b) ε he
    obtain ⟨j,ej⟩ := errOK ε he
    exact sample_bound s a b w ε ε (i+j) (fi _ (by omega)) (ej _ (by omega))
  by_cases h : w < (a+b)/2
  · have k := bound (((a+b)/2-w)/2) (by grind)
    grind
  by_cases h' : (a+b)/2 < w
  · have k := bound ((w-(a+b)/2)/2) (by grind)
    grind
  grind

theorem recover_audit {V : Reader} (h : Audit2 V) (c : Calibration V) : Audit V where
  sure := h.sure
  masked := h.masked
  complements a b ha hb := by
    obtain ⟨_,f,e⟩ := c a b ha hb
    have mid := stable_midpoint f e
    have z (s : Bool) : complementError V a b s = 0 := by
      unfold complementError
      rw [pair_comm V b a,mid]
      grind
    exact ⟨⟨false, by rw [z]; exact Rat.le_refl⟩, ⟨true, by rw [z]; exact Rat.le_refl⟩⟩

#print axioms sample_bound
#print axioms stable_midpoint
#print axioms recover_audit
end ATI.FourScore.Empirical
